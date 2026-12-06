import Goldbach.SieveRange3MeanCertAuxGrid
import Goldbach.SieveRange3MeanCertAuxBox

namespace Goldbach.SieveRange3MeanCert

open Set

noncomputable section

private lemma boxes_bounds {k lo budget : ℕ} {b : List ℕ} (hb : b ∈ sr3Boxes k lo budget) :
    b.length = k ∧ (∀ v ∈ b, lo ≤ v) ∧ b.sum + b.length ≤ budget := by
  induction k generalizing lo budget b with
  | zero =>
    have h : b = [] := by simpa only [sr3Boxes, List.mem_singleton] using hb
    subst b
    simp
  | succ k ih =>
    rw [sr3Boxes, List.mem_flatMap] at hb
    obtain ⟨v, hv, hb⟩ := hb
    rw [List.mem_range'_1] at hv
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hb
    have hv' : v+1 ≤ budget := by
      have hb' := Nat.div_le_self budget (k+1)
      omega
    obtain ⟨hLen, hLow, hBudget⟩ := ih htail
    refine ⟨by simp [hLen], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv.1
      · exact hv.1.trans (hLow w hw)
    · simp only [List.sum_cons, List.length_cons]
      omega

private lemma marked_box_bounds {b : List ℕ} (hb : b ∈ sr3MarkBoxes) :
    1 ≤ b.length ∧ (∀ v ∈ b, 138 ≤ v) ∧ b.sum + b.length ≤ 549 := by
  obtain ⟨k, hk, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨hLen, hLow, hBudget⟩ := boxes_bounds hb
  have hk' : 1 ≤ k := by simp at hk; omega
  exact ⟨hLen.symm ▸ hk', hLow, hBudget⟩

private def boxIndex (b : List ℕ) : ℕ := (1920 - 2*b.sum - b.length)*8

private lemma midpoint_grid {b : List ℕ} (hb : b.sum + b.length ≤ 549) :
    gridPoint (boxIndex b) = 1 - centerSum b := by
  rw [gridPoint, boxIndex, centerSum_eq, Nat.cast_mul, Nat.cast_sub (by omega : b.length ≤ 1920-2*b.sum),
    Nat.cast_sub (by omega : 2*b.sum ≤ 1920)]
  push_cast
  ring

private lemma midWeight_eq (b : List ℕ) :
    midWeight b = (2:ℝ)^b.length / ((b.map fun v => (2*v+1 : ℕ)).prod : ℝ) := by
  induction b with
  | nil => norm_num [midWeight]
  | cons v b ih =>
    simp only [midWeight, ih, div_mul_div_comm, List.map_cons, List.prod_cons, List.length_cons,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, pow_succ']

private lemma sym_pos (b : List ℕ) : 0 < sr3Sym b := by
  unfold sr3Sym
  split
  · split_ifs <;> decide
  · split_ifs <;> decide
  · decide

def boxCoeff (b : List ℕ) : ℝ := (sr3Num b : ℝ)/(10000*(sr3Sym b : ℝ))

def boxBudget (b : List ℕ) : ℝ := (sr3ErrorTerm b : ℝ)/10^8

private lemma ceiling_le (n d : ℕ) (hd : 0 < d) : (n : ℝ)/(d : ℝ) ≤ ((n+d-1)/d : ℕ) := by
  have h := Nat.lt_mul_div_succ (n+d-1) hd
  rw [Nat.mul_add, Nat.mul_one] at h
  have hn : n ≤ d*((n+d-1)/d) := by omega
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).2
  rw [mul_comm]
  exact_mod_cast hn

private lemma boxBudget_bound {b : List ℕ} (hb : ∀ v ∈ b, 138 ≤ v) :
    |boxCoeff b| * (b.length : ℝ)/(b.prod : ℝ) ≤ boxBudget b := by
  let n := 10^8*b.length*(sr3Num b).natAbs
  let d := 10000*sr3Sym b*b.prod
  have hD : 0 < d := mul_pos (mul_pos (by decide) (sym_pos b)) (box_prod_pos hb)
  have hp : (0 : ℝ) < b.prod := Nat.cast_pos.mpr (box_prod_pos hb)
  have hs : (0 : ℝ) < sr3Sym b := Nat.cast_pos.mpr (sym_pos b)
  have hEq : ((n : ℝ)/(d : ℝ))/10^8 = |boxCoeff b| * (b.length : ℝ)/(b.prod : ℝ) := by
    simp only [n, d, boxCoeff, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs, abs_div,
      abs_of_nonneg (by positivity : 0 ≤ (10000 : ℝ)*(sr3Sym b : ℝ))]
    field_simp [hp.ne', hs.ne']
  rw [← hEq]
  exact div_le_div_of_nonneg_right (ceiling_le n d hD) (by norm_num)

private lemma floor_le (n d : ℤ) (hd : 0 < d) : ((n/d : ℤ) : ℝ) ≤ (n : ℝ)/(d : ℝ) := by
  have h := Int.ediv_mul_le n hd.ne'
  exact (le_div_iff₀ (Int.cast_pos.mpr hd)).2 (by exact_mod_cast h)

private lemma scaled_midTerm_le (z : ℕ → ℕ) {b : List ℕ} (hb : b.sum+b.length ≤ 549) :
    (sr3MidTerm z b : ℝ)/10^12 ≤ boxCoeff b*(gridApprox z (boxIndex b)*midWeight b) := by
  let i := boxIndex b
  let w := (b.map fun v => 2*v+1).prod
  let n := sr3Num b * (2:ℤ)^b.length * 15360 * (z i : ℤ)
  let d := 10000*i*sr3Sym b*w
  have hi : 0 < i := by dsimp [i, boxIndex]; omega
  have hw : 0 < w := by
    apply List.prod_pos
    intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    omega
  have hd : 0 < d := mul_pos (mul_pos (mul_pos (by decide) hi) (sym_pos b)) hw
  have hEq : ((n : ℝ)/(d : ℝ))/10^12 = boxCoeff b*(gridApprox z i*midWeight b) := by
    have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr hi
    have hs' : (0 : ℝ) < sr3Sym b := Nat.cast_pos.mpr (sym_pos b)
    have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    rw [midWeight_eq]
    change ((n : ℝ)/(d : ℝ))/10^12 = boxCoeff b*(gridApprox z i * ((2:ℝ)^b.length / (w : ℝ)))
    simp only [n, d, boxCoeff, gridApprox, gridPoint, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    field_simp [hi'.ne', hs'.ne', hw'.ne']
  rw [← hEq]
  exact div_le_div_of_nonneg_right (floor_le n (d : ℤ) (by exact_mod_cast hd)) (by norm_num)

lemma marked_box_lower (h : sr3_delay) {z : ℕ → ℕ} (hz : sr3GridOK z) {b : List ℕ} (hb : b ∈ sr3MarkBoxes) :
    (sr3MidTerm z b : ℝ)/10^12 - (boxRemainder + 2/10^6)*boxBudget b ≤ boxCoeff b * sr3IntBox sr3F b 1 := by
  obtain ⟨hLen, hLow, hBudget⟩ := marked_box_bounds hb
  have hp : (0 : ℝ) < b.prod := Nat.cast_pos.mpr (box_prod_pos hLow)
  have hR : 0 ≤ boxRemainder := by norm_num [boxRemainder]
  have hP := midWeight_bounds hLow
  have hW := boxBudget_bound hLow
  have hEnd : (1 : ℝ) ∈ Icc (residualLo+upperSum b) 1 := by
    have hCast : (b.sum : ℝ)+(b.length : ℝ) ≤ 549 := by exact_mod_cast hBudget
    refine ⟨?_, le_rfl⟩
    rw [upperSum_eq]
    change (411 : ℝ)/960 + ((b.sum : ℝ)+(b.length : ℝ))/960 ≤ 1
    linarith only [hCast]
  have hGeo := box_midpoint_error h b hLow hEnd
  have hGrid := grid_approx_error h hz (i := boxIndex b) (by dsimp [boxIndex]; omega) (by dsimp [boxIndex]; omega)
  rw [midpoint_grid hBudget] at hGrid
  let A := boxCoeff b
  let P := midWeight b
  let f := sr3F (1-centerSum b)
  let G := gridApprox z (boxIndex b)
  have hGA : |A * sr3IntBox sr3F b 1 - A*(f*P)| ≤ boxRemainder*boxBudget b := by
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ |A| * (boxRemainder*(b.length : ℝ)/(b.prod : ℝ)) := mul_le_mul_of_nonneg_left hGeo (abs_nonneg _)
      _ = boxRemainder*(|A| * (b.length : ℝ)/(b.prod : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW hR
  have hAP : |A| * P ≤ boxBudget b := by
    calc
      _ ≤ |A| * (1/(b.prod : ℝ)) := mul_le_mul_of_nonneg_left hP.2 (abs_nonneg _)
      _ = |A|/(b.prod : ℝ) := by ring
      _ ≤ |A| * (b.length : ℝ)/(b.prod : ℝ) := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.mpr hLen)) hp.le
      _ ≤ _ := hW
  have hGD : |A*(f*P) - A*(G*P)| ≤ (2/10^6)*boxBudget b := by
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hP.1]
    calc
      _ ≤ |A| * ((2/10^6)*P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGrid hP.1) (abs_nonneg _)
      _ = (2/10^6)*(|A| * P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAP (by norm_num)
  have hfloor : (sr3MidTerm z b : ℝ)/10^12 ≤ A*(G*P) := scaled_midTerm_le z hBudget
  change (sr3MidTerm z b : ℝ)/10^12 - (boxRemainder + 2/10^6)*boxBudget b ≤ A * sr3IntBox sr3F b 1
  linarith only [(abs_le.mp hGA).1, (abs_le.mp hGD).1, hfloor]

end

end Goldbach.SieveRange3MeanCert
