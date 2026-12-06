import Goldbach.SieveRange4MeanCertAuxGrid
import Goldbach.SieveRange4MeanCertAuxBox

/-! Stage 4, module C: the stage-3 midpoint rule on a whole cube, with signed floors and
absolute-weight ceilings (frozen interface `sr4_cube_quadrature`), and the unclipped box identity
`sr4_clip_full`.  A cube is a table box with `Σ(b+1) ≤ 572` or a triple with `Σ b = 570`; in both
cases `Σ b + k ≤ 573`, so every leaf `s = 1 - Σ u` of the cube lies in the residual range
`[428/1001, 1]`. -/

namespace Goldbach.SieveRange4MeanCert

open Set

noncomputable section

lemma boxes_bounds {k lo budget : ℕ} {b : List ℕ} (hb : b ∈ sr4Boxes k lo budget) :
    b.length = k ∧ (∀ v ∈ b, lo ≤ v) ∧ b.sum ≤ budget := by
  induction k generalizing lo budget b with
  | zero =>
    have h : b = [] := by simpa only [sr4Boxes, List.mem_singleton] using hb
    subst b
    simp
  | succ k ih =>
    rw [sr4Boxes, List.mem_flatMap] at hb
    obtain ⟨v, hv, hb⟩ := hb
    rw [List.mem_range'_1] at hv
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hb
    have hv' : v ≤ budget := by
      have hb' := Nat.div_le_self budget (k+1)
      omega
    obtain ⟨hLen, hLow, hBudget⟩ := ih htail
    refine ⟨by simp [hLen], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv.1
      · exact hv.1.trans (hLow w hw)
    · simp only [List.sum_cons]
      omega

/-- Every table box has one to three cells, each `≥ 143`, with cell sum `≤ 571`. -/
lemma marked_box_bounds {b : List ℕ} (hb : b ∈ sr4MarkBoxes) :
    1 ≤ b.length ∧ b.length ≤ 3 ∧ (∀ v ∈ b, 143 ≤ v) ∧ b.sum ≤ 571 := by
  obtain ⟨k, hk, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨hLen, hLow, hBudget⟩ := boxes_bounds hb
  have hk' : 1 ≤ k ∧ k ≤ 3 := by simp at hk; omega
  exact ⟨hLen.symm ▸ hk'.1, hLen.symm ▸ hk'.2, hLow, hBudget⟩

def boxIndex (b : List ℕ) : ℕ := (2002 - 2*b.sum - b.length)*8

lemma midpoint_grid {b : List ℕ} (hb : b.sum + b.length ≤ 573) :
    gridPoint (boxIndex b) = 1 - centerSum b := by
  rw [gridPoint, boxIndex, centerSum_eq, Nat.cast_mul, Nat.cast_sub (by omega : b.length ≤ 2002-2*b.sum),
    Nat.cast_sub (by omega : 2*b.sum ≤ 2002)]
  push_cast
  ring

lemma midWeight_eq (b : List ℕ) :
    midWeight b = (2:ℝ)^b.length / ((b.map fun v => (2*v+1 : ℕ)).prod : ℝ) := by
  induction b with
  | nil => norm_num [midWeight]
  | cons v b ih =>
    simp only [midWeight, ih, div_mul_div_comm, List.map_cons, List.prod_cons, List.length_cons,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, pow_succ']

lemma sym_pos (b : List ℕ) : 0 < sr3Sym b := by
  unfold sr3Sym
  split
  · split_ifs <;> decide
  · split_ifs <;> decide
  · decide

def boxBudget (b : List ℕ) : ℝ := (sr4ErrorTerm b : ℝ)/10^8

private lemma ceiling_le (n d : ℕ) (hd : 0 < d) : (n : ℝ)/(d : ℝ) ≤ ((n+d-1)/d : ℕ) := by
  have h := Nat.lt_mul_div_succ (n+d-1) hd
  rw [Nat.mul_add, Nat.mul_one] at h
  have hn : n ≤ d*((n+d-1)/d) := by omega
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).2
  rw [mul_comm]
  exact_mod_cast hn

lemma boxBudget_bound {b : List ℕ} (hb : ∀ v ∈ b, 143 ≤ v) :
    |sr4BoxCoeff b| * (b.length : ℝ)/(b.prod : ℝ) ≤ boxBudget b := by
  let n := 10^8*b.length*(sr4Num b).natAbs
  let d := 10000*sr3Sym b*b.prod
  have hD : 0 < d := mul_pos (mul_pos (by decide) (sym_pos b)) (box_prod_pos hb)
  have hp : (0 : ℝ) < b.prod := Nat.cast_pos.mpr (box_prod_pos hb)
  have hs : (0 : ℝ) < sr3Sym b := Nat.cast_pos.mpr (sym_pos b)
  have hEq : ((n : ℝ)/(d : ℝ))/10^8 = |sr4BoxCoeff b| * (b.length : ℝ)/(b.prod : ℝ) := by
    simp only [n, d, sr4BoxCoeff, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs,
      abs_div, abs_of_nonneg (by positivity : 0 ≤ (10000 : ℝ)*(sr3Sym b : ℝ))]
    field_simp [hp.ne', hs.ne']
  rw [← hEq]
  exact div_le_div_of_nonneg_right (ceiling_le n d hD) (by norm_num)

private lemma floor_le (n d : ℤ) (hd : 0 < d) : ((n/d : ℤ) : ℝ) ≤ (n : ℝ)/(d : ℝ) := by
  have h := Int.ediv_mul_le n hd.ne'
  exact (le_div_iff₀ (Int.cast_pos.mpr hd)).2 (by exact_mod_cast h)

lemma scaled_midTerm_le (z : ℕ → ℕ) {b : List ℕ} (hb : b.sum+b.length ≤ 573) :
    (sr4MidTerm z b : ℝ)/10^12 ≤ sr4BoxCoeff b*(gridApprox z (boxIndex b)*midWeight b) := by
  let i := boxIndex b
  let w := (b.map fun v => 2*v+1).prod
  let n := sr4Num b * (2:ℤ)^b.length * 16016 * (z i : ℤ)
  let d := 10000*i*sr3Sym b*w
  have hi : 0 < i := by dsimp [i, boxIndex]; omega
  have hw : 0 < w := by
    apply List.prod_pos
    intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    omega
  have hd : 0 < d := mul_pos (mul_pos (mul_pos (by decide) hi) (sym_pos b)) hw
  have hEq : ((n : ℝ)/(d : ℝ))/10^12 = sr4BoxCoeff b*(gridApprox z i*midWeight b) := by
    have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr hi
    have hs' : (0 : ℝ) < sr3Sym b := Nat.cast_pos.mpr (sym_pos b)
    have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    rw [midWeight_eq]
    change ((n : ℝ)/(d : ℝ))/10^12 = sr4BoxCoeff b*(gridApprox z i * ((2:ℝ)^b.length / (w : ℝ)))
    simp only [n, d, sr4BoxCoeff, gridApprox, gridPoint, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    field_simp [hi'.ne', hs'.ne', hw'.ne']
  rw [← hEq]
  exact div_le_div_of_nonneg_right (floor_le n (d : ℤ) (by exact_mod_cast hd)) (by norm_num)

/-- A cube box is a table box with `Σ b + k ≤ 573`. -/
lemma cube_box_budget {b : List ℕ} (hc : sr4CubeBox b = true) (_hb : b.sum ≤ 571) :
    b.sum + b.length ≤ 573 := by
  simp only [sr4CubeBox, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
  omega

lemma cube_box_lower (h : sr3_delay) {z : ℕ → ℕ} (hz : sr4GridOK z) {b : List ℕ}
    (hb : b ∈ sr4MarkBoxes) (hc : sr4CubeBox b = true) :
    (sr4MidTerm z b : ℝ)/10^12 - (boxRemainder + 4/10^6)*boxBudget b ≤
      sr4BoxCoeff b * sr4IntBox sr4F b 1 := by
  obtain ⟨hLen1, hLen3, hLow, hSum⟩ := marked_box_bounds hb
  have hBudget := cube_box_budget hc hSum
  have hp : (0 : ℝ) < b.prod := Nat.cast_pos.mpr (box_prod_pos hLow)
  have hR : 0 ≤ boxRemainder := by norm_num [boxRemainder]
  have hP := midWeight_bounds hLow
  have hW := boxBudget_bound hLow
  have hEnd : (1 : ℝ) ∈ Icc (residualLo+upperSum b) 1 := by
    have hCast : (b.sum : ℝ)+(b.length : ℝ) ≤ 573 := by exact_mod_cast hBudget
    refine ⟨?_, le_rfl⟩
    rw [upperSum_eq]
    change (428 : ℝ)/1001 + ((b.sum : ℝ)+(b.length : ℝ))/1001 ≤ 1
    linarith only [hCast]
  have hGeo := box_midpoint_error h b hLow hEnd
  have hGrid := grid_approx_error h hz (i := boxIndex b) (by dsimp [boxIndex]; omega)
    (by dsimp [boxIndex]; omega)
  rw [midpoint_grid hBudget] at hGrid
  let A := sr4BoxCoeff b
  let P := midWeight b
  let f := sr4F (1-centerSum b)
  let G := gridApprox z (boxIndex b)
  have hGA : |A * sr4IntBox sr4F b 1 - A*(f*P)| ≤ boxRemainder*boxBudget b := by
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ |A| * (boxRemainder*(b.length : ℝ)/(b.prod : ℝ)) :=
        mul_le_mul_of_nonneg_left hGeo (abs_nonneg _)
      _ = boxRemainder*(|A| * (b.length : ℝ)/(b.prod : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW hR
  have hAP : |A| * P ≤ boxBudget b := by
    calc
      _ ≤ |A| * (1/(b.prod : ℝ)) := mul_le_mul_of_nonneg_left hP.2 (abs_nonneg _)
      _ = |A|/(b.prod : ℝ) := by ring
      _ ≤ |A| * (b.length : ℝ)/(b.prod : ℝ) := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.mpr hLen1)) hp.le
      _ ≤ _ := hW
  have hGD : |A*(f*P) - A*(G*P)| ≤ (4/10^6)*boxBudget b := by
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hP.1]
    calc
      _ ≤ |A| * ((4/10^6)*P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGrid hP.1) (abs_nonneg _)
      _ = (4/10^6)*(|A| * P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAP (by norm_num)
  have hfloor : (sr4MidTerm z b : ℝ)/10^12 ≤ A*(G*P) := scaled_midTerm_le z hBudget
  change (sr4MidTerm z b : ℝ)/10^12 - (boxRemainder + 4/10^6)*boxBudget b ≤ A * sr4IntBox sr4F b 1
  linarith only [(abs_le.mp hGA).1, (abs_le.mp hGD).1, hfloor]

/-- Clipping changes nothing while every leaf is `≥ 3/7`. -/
lemma intBox_clip_eq {bs : List ℕ} {s : ℝ} (hs : 3/7 + upperSum bs ≤ s) :
    sr4IntBox sr4Clip bs s = sr4IntBox sr4F bs s := by
  induction bs generalizing s with
  | nil =>
    have h : (3/7 : ℝ) ≤ s := by simpa [upperSum] using hs
    simp [sr4IntBox, sr4Clip, h]
  | cons v bs ih =>
    simp only [sr4IntBox]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hle : cellLeft v ≤ cellRight v := by
      unfold cellLeft cellRight
      have : (0 : ℝ) ≤ 1 := zero_le_one
      linarith only [div_le_div_of_nonneg_right (show (v : ℝ) ≤ v + 1 by linarith) (show (0 : ℝ) ≤ 1001 by norm_num)]
    have hu' : u ∈ Icc (cellLeft v) (cellRight v) := by rw [← uIcc_of_le hle]; exact hu
    have hs' : 3/7 + upperSum bs ≤ s - u := by
      have : upperSum (v :: bs) = cellRight v + upperSum bs := rfl
      linarith only [hs, hu'.2, this]
    exact congrArg (· / u) (ih hs')

end

end Goldbach.SieveRange4MeanCert

namespace Goldbach

open SieveRange4MeanCert

/-- Stage-3 midpoint inequality on a whole cube (the residual range is `s ≥ 428/1001`). -/
theorem sr4_cube_quadrature_of : sr4_cube_quadrature := by
  intro h f hf b hb hc
  exact cube_box_lower h hf hb hc

/-- On a full box every leaf has `s ≥ 3/7`, so clipping changes nothing. -/
theorem sr4_clip_full_of : sr4_clip_full := by
  intro b hb hfull
  refine intBox_clip_eq ?_
  have hCast : (b.sum : ℝ)+(b.length : ℝ) ≤ 572 := by exact_mod_cast hfull
  rw [upperSum_eq]
  linarith only [hCast]

end Goldbach
