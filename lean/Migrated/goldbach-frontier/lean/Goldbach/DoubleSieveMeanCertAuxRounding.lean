import Goldbach.DoubleSieveMeanCertAuxGrid
import Goldbach.DoubleSieveMeanCertAuxBox

/-! Double sieve, module C: the midpoint rule on a whole cube, with signed floors and
absolute-weight ceilings (the form of `dsMidTerm` and `dsErrorTerm`), for an arbitrary table, and
the unclipped box identity.  A cube is a table box with `Σ(b+1) ≤ 170` or a triple with `Σ b = 168`;
in both cases `Σ b + k ≤ 171`, so every leaf `s = 1 - Σ u` of the cube lies in `[129/300, 1]`, inside
the residual range `[127/300, 1]`.  Parameterized copy of `SieveRange4MeanCertAuxRounding`
(`1001 → 300`, `143 → 40`, `572/573 → 170/171`, node `(600 - 2Σb - k)·32`; the table value
`sr4Num b` is `dsNum τ b` for an arbitrary table `τ`). -/

namespace Goldbach.DoubleSieveMeanCert

open Set

noncomputable section

lemma boxes_bounds {k lo smin smax : ℕ} {b : List ℕ} (hb : b ∈ dsBoxesBetween k lo smin smax) :
    b.length = k ∧ (∀ v ∈ b, lo ≤ v) ∧ b.sum ≤ smax := by
  induction k generalizing lo smin smax b with
  | zero =>
    have h : b = [] := by
      simp only [dsBoxesBetween] at hb
      split_ifs at hb
      · simpa only [List.mem_singleton] using hb
      · simp at hb
    subst b
    simp
  | succ k ih =>
    rw [dsBoxesBetween, List.mem_flatMap] at hb
    obtain ⟨v, hv, hb⟩ := hb
    rw [List.mem_range'_1] at hv
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hb
    have hv' : v ≤ smax := by
      have hb' := Nat.div_le_self smax (k+1)
      omega
    obtain ⟨hLen, hLow, hBudget⟩ := ih htail
    refine ⟨by simp [hLen], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv.1
      · exact hv.1.trans (hLow w hw)
    · simp only [List.sum_cons]
      omega

/-- Every table box has one to three cells, each `≥ 40`, with cell sum `≤ 169`. -/
lemma marked_box_bounds {b : List ℕ} (hb : b ∈ dsMarkBoxes) :
    1 ≤ b.length ∧ b.length ≤ 3 ∧ (∀ v ∈ b, 40 ≤ v) ∧ b.sum ≤ 169 := by
  obtain ⟨k, hk, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨hLen, hLow, hBudget⟩ := boxes_bounds hb
  have hk' : 1 ≤ k ∧ k ≤ 3 := by simp at hk; omega
  exact ⟨hLen.symm ▸ hk'.1, hLen.symm ▸ hk'.2, hLow, hBudget⟩

def boxIndex (b : List ℕ) : ℕ := (600 - 2*b.sum - b.length)*32

lemma midpoint_grid {b : List ℕ} (hb : b.sum + b.length ≤ 171) :
    gridPoint (boxIndex b) = 1 - centerSum b := by
  rw [gridPoint, boxIndex, centerSum_eq, Nat.cast_mul, Nat.cast_sub (by omega : b.length ≤ 600-2*b.sum),
    Nat.cast_sub (by omega : 2*b.sum ≤ 600)]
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

def boxBudget (τ : DSTable) (b : List ℕ) : ℝ := (dsErrorTerm τ b : ℝ)/10^8

private lemma ceiling_le (n d : ℕ) (hd : 0 < d) : (n : ℝ)/(d : ℝ) ≤ ((n+d-1)/d : ℕ) := by
  have h := Nat.lt_mul_div_succ (n+d-1) hd
  rw [Nat.mul_add, Nat.mul_one] at h
  have hn : n ≤ d*((n+d-1)/d) := by omega
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).2
  rw [mul_comm]
  exact_mod_cast hn

lemma boxBudget_bound (τ : DSTable) {b : List ℕ} (hb : ∀ v ∈ b, 40 ≤ v) :
    |dsBoxCoeff τ b| * (b.length : ℝ)/(b.prod : ℝ) ≤ boxBudget τ b := by
  let n := 10^8*b.length*(dsNum τ b).natAbs
  let d := 10000*sr3Sym b*b.prod
  have hD : 0 < d := mul_pos (mul_pos (by decide) (sym_pos b)) (box_prod_pos hb)
  have hp : (0 : ℝ) < b.prod := Nat.cast_pos.mpr (box_prod_pos hb)
  have hs : (0 : ℝ) < sr3Sym b := Nat.cast_pos.mpr (sym_pos b)
  have hEq : ((n : ℝ)/(d : ℝ))/10^8 = |dsBoxCoeff τ b| * (b.length : ℝ)/(b.prod : ℝ) := by
    simp only [n, d, dsBoxCoeff, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs,
      abs_div, abs_of_nonneg (by positivity : 0 ≤ (10000 : ℝ)*(sr3Sym b : ℝ))]
    field_simp [hp.ne', hs.ne']
  rw [← hEq]
  exact div_le_div_of_nonneg_right (ceiling_le n d hD) (by norm_num)

private lemma floor_le (n d : ℤ) (hd : 0 < d) : ((n/d : ℤ) : ℝ) ≤ (n : ℝ)/(d : ℝ) := by
  have h := Int.ediv_mul_le n hd.ne'
  exact (le_div_iff₀ (Int.cast_pos.mpr hd)).2 (by exact_mod_cast h)

lemma scaled_midTerm_le (τ : DSTable) (z : ℕ → ℕ) {b : List ℕ} (hb : b.sum+b.length ≤ 171) :
    (dsMidTerm τ z b : ℝ)/10^12 ≤ dsBoxCoeff τ b*(gridApprox z (boxIndex b)*midWeight b) := by
  let i := boxIndex b
  let w := (b.map fun v => 2*v+1).prod
  let n := dsNum τ b * (2:ℤ)^b.length * 19200 * (z i : ℤ)
  let d := 10000*i*sr3Sym b*w
  have hi : 0 < i := by dsimp [i, boxIndex]; omega
  have hw : 0 < w := by
    apply List.prod_pos
    intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    omega
  have hd : 0 < d := mul_pos (mul_pos (mul_pos (by decide) hi) (sym_pos b)) hw
  have hEq : ((n : ℝ)/(d : ℝ))/10^12 = dsBoxCoeff τ b*(gridApprox z i*midWeight b) := by
    have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr hi
    have hs' : (0 : ℝ) < sr3Sym b := Nat.cast_pos.mpr (sym_pos b)
    have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    rw [midWeight_eq]
    change ((n : ℝ)/(d : ℝ))/10^12 = dsBoxCoeff τ b*(gridApprox z i * ((2:ℝ)^b.length / (w : ℝ)))
    simp only [n, d, dsBoxCoeff, gridApprox, gridPoint, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    field_simp [hi'.ne', hs'.ne', hw'.ne']
  rw [← hEq]
  exact div_le_div_of_nonneg_right (floor_le n (d : ℤ) (by exact_mod_cast hd)) (by norm_num)

/-- A cube box is a table box with `Σ b + k ≤ 171`. -/
lemma cube_box_budget {b : List ℕ} (hc : dsCubeBox b = true) :
    b.sum + b.length ≤ 171 := by
  simp only [dsCubeBox, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  unfold dsU at hc
  omega

lemma cube_box_lower (h : ds_delay) (τ : DSTable) {z : ℕ → ℕ} (hz : dsGridOK z) {b : List ℕ}
    (hb : b ∈ dsMarkBoxes) (hc : dsCubeBox b = true) :
    (dsMidTerm τ z b : ℝ)/10^12 - (dsBoxRemainder + dsGridErr)*boxBudget τ b ≤
      dsBoxCoeff τ b * dsIntBox dsF b 1 := by
  obtain ⟨hLen1, hLen3, hLow, hSum⟩ := marked_box_bounds hb
  have hBudget := cube_box_budget hc
  have hp : (0 : ℝ) < b.prod := Nat.cast_pos.mpr (box_prod_pos hLow)
  have hR : 0 ≤ dsBoxRemainder := by norm_num [dsBoxRemainder]
  have hP := midWeight_bounds hLow
  have hW := boxBudget_bound τ hLow
  have hEnd : (1 : ℝ) ∈ Icc (residualLo+upperSum b) 1 := by
    have hCast : (b.sum : ℝ)+(b.length : ℝ) ≤ 171 := by exact_mod_cast hBudget
    refine ⟨?_, le_rfl⟩
    rw [upperSum_eq]
    change (127 : ℝ)/300 + ((b.sum : ℝ)+(b.length : ℝ))/300 ≤ 1
    linarith only [hCast]
  have hGeo := box_midpoint_error h b hLow hEnd
  have hGrid := grid_approx_error h hz (i := boxIndex b) (by dsimp [boxIndex]; omega)
    (by dsimp [boxIndex]; omega)
  rw [midpoint_grid hBudget] at hGrid
  let A := dsBoxCoeff τ b
  let P := midWeight b
  let f := dsF (1-centerSum b)
  let G := gridApprox z (boxIndex b)
  have hGA : |A * dsIntBox dsF b 1 - A*(f*P)| ≤ dsBoxRemainder*boxBudget τ b := by
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ |A| * (dsBoxRemainder*(b.length : ℝ)/(b.prod : ℝ)) :=
        mul_le_mul_of_nonneg_left hGeo (abs_nonneg _)
      _ = dsBoxRemainder*(|A| * (b.length : ℝ)/(b.prod : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW hR
  have hAP : |A| * P ≤ boxBudget τ b := by
    calc
      _ ≤ |A| * (1/(b.prod : ℝ)) := mul_le_mul_of_nonneg_left hP.2 (abs_nonneg _)
      _ = |A|/(b.prod : ℝ) := by ring
      _ ≤ |A| * (b.length : ℝ)/(b.prod : ℝ) := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.mpr hLen1)) hp.le
      _ ≤ _ := hW
  have hGD : |A*(f*P) - A*(G*P)| ≤ dsGridErr*boxBudget τ b := by
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hP.1]
    calc
      _ ≤ |A| * (dsGridErr*P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGrid hP.1) (abs_nonneg _)
      _ = dsGridErr*(|A| * P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAP (by norm_num [dsGridErr])
  have hfloor : (dsMidTerm τ z b : ℝ)/10^12 ≤ A*(G*P) := scaled_midTerm_le τ z hBudget
  change (dsMidTerm τ z b : ℝ)/10^12 - (dsBoxRemainder + dsGridErr)*boxBudget τ b ≤
    A * dsIntBox dsF b 1
  linarith only [(abs_le.mp hGA).1, (abs_le.mp hGD).1, hfloor]

/-- Clipping changes nothing while every leaf is `≥ 13/30`. -/
lemma intBox_clip_eq {bs : List ℕ} {s : ℝ} (hs : 13/30 + upperSum bs ≤ s) :
    dsIntBox dsClip bs s = dsIntBox dsF bs s := by
  induction bs generalizing s with
  | nil =>
    have h : (13/30 : ℝ) ≤ s := by simpa [upperSum] using hs
    simp [dsIntBox, dsClip, h]
  | cons v bs ih =>
    simp only [dsIntBox]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hle : cellLeft v ≤ cellRight v := by
      unfold cellLeft cellRight
      have : (0 : ℝ) ≤ 1 := zero_le_one
      linarith only [div_le_div_of_nonneg_right (show (v : ℝ) ≤ v + 1 by linarith) (show (0 : ℝ) ≤ 300 by norm_num)]
    have hu' : u ∈ Icc (cellLeft v) (cellRight v) := by rw [← uIcc_of_le hle]; exact hu
    have hs' : 13/30 + upperSum bs ≤ s - u := by
      have : upperSum (v :: bs) = cellRight v + upperSum bs := rfl
      linarith only [hs, hu'.2, this]
    exact congrArg (· / u) (ih hs')

/-- On a full box every leaf has `s ≥ 13/30`, so clipping changes nothing. -/
lemma clip_full {b : List ℕ} (hfull : b.sum + b.length ≤ 170) :
    dsIntBox dsClip b 1 = dsIntBox dsF b 1 := by
  refine intBox_clip_eq ?_
  have hCast : (b.sum : ℝ)+(b.length : ℝ) ≤ 170 := by exact_mod_cast hfull
  rw [upperSum_eq]
  linarith only [hCast]

end

end Goldbach.DoubleSieveMeanCert
