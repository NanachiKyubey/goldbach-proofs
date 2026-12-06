import Goldbach.SieveRange4MeanCertAuxSums
import Goldbach.SieveRange4MeanCertAuxSimplex
import Goldbach.SieveRange3Rough

/-! # SR4 mean certificate: assembly

Combines the kernel-checked integer sums (`sr4_midpoint_certificate_of`) with the analytic
enclosures (grid error, cube midpoint rule, full-box clipping, clipped-simplex enclosure). -/

namespace Goldbach

open SieveRange4MeanCert

/-- Summing a per-box lower bound split into a cube part and a simplex part. -/
private lemma sum_split_lower {α : Type*} (xs : List α) (p q : α → Bool) {h₁ h₂ g : α → ℝ}
    (h : ∀ b ∈ xs, (if p b then h₁ b else 0) + (if q b then h₂ b else 0) ≤ g b) :
    ((xs.filter p).map h₁).sum + ((xs.filter q).map h₂).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs at ha ⊢ <;> (try simp only [List.map_cons, List.sum_cons]) <;> linarith only [ha, ht]

private lemma sum_map_sub' {α : Type*} (xs : List α) (u v : α → ℝ) :
    (xs.map fun b => u b - v b).sum = (xs.map u).sum - (xs.map v).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sr4_mean_certificate_of : sr4_mean_certificate := by
  have hDelay : sr3_delay := sr3_delay_of
  obtain ⟨f, hf, hMid, hErr, hSimp⟩ := sr4_midpoint_certificate_of
  -- the base term `sr4F 1`
  have hBase : (f 16016 : ℝ)/10^12 - 4/10^6 ≤ sr4F 1 := by
    have h := sr4_grid_error_of hDelay f hf 16016 (Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
    have h1 : ((16016 : ℕ) : ℝ)/16016 = 1 := by norm_num
    have h2 : 16016 * (f 16016 : ℝ) / (10^12 * ((16016 : ℕ) : ℝ)) = (f 16016 : ℝ)/10^12 := by
      push_cast; field_simp
    rw [h1, h2] at h
    linarith only [(abs_le.mp h).1]
  -- per-box lower bound
  set R : ℝ := sr4BoxRemainder + 4/10^6 with hR
  have hBox : ∀ b ∈ sr4MarkBoxes,
      (if sr4CubeBox b then (sr4MidTerm f b : ℝ)/10^12 - R*((sr4ErrorTerm b : ℝ)/10^8) else 0) +
      (if sr4SimplexBox b then (sr4SimplexTerm f b : ℝ)/10^12 else 0) ≤
        sr4BoxCoeff b * sr4IntBox sr4Clip b 1 := by
    intro b hb
    obtain ⟨hk1, hk3, -, hsum⟩ := marked_box_bounds hb
    by_cases hfull : b.sum + b.length ≤ 572
    · have hc : sr4CubeBox b = true := by simp [sr4CubeBox, hfull]
      have hs : sr4SimplexBox b = false := by simp [sr4SimplexBox]; omega
      have hq := sr4_cube_quadrature_of hDelay f hf b hb hc
      rw [← hR] at hq
      rw [sr4_clip_full_of b hb hfull, hc, hs]
      simpa using hq
    · have hs : sr4SimplexBox b = true := by simp [sr4SimplexBox]; omega
      have hq := sr4_simplex_quadrature_of hDelay f hf b hb hs
      rw [hs]
      by_cases h571 : b.sum = 571
      · have hc : sr4CubeBox b = false := by simp [sr4CubeBox]; omega
        rw [hc]
        simp only [sr4ClipPart, h571, if_true, one_mul] at hq
        simpa using hq
      · have h3 : b.length = 3 ∧ b.sum = 570 := by omega
        have hc : sr4CubeBox b = true := by simp [sr4CubeBox, h3.1, h3.2]
        have hcq := sr4_cube_quadrature_of hDelay f hf b hb hc
        rw [← hR] at hcq
        rw [hc]
        simp only [sr4ClipPart, h571, if_false] at hq
        simp only [if_true]
        have : sr4BoxCoeff b * (-1 * (sr4IntBox sr4F b 1 - sr4IntBox sr4Clip b 1)) =
            sr4BoxCoeff b * sr4IntBox sr4Clip b 1 - sr4BoxCoeff b * sr4IntBox sr4F b 1 := by ring
        rw [this] at hq
        linarith only [hq, hcq]
  have hSum := sum_split_lower sr4MarkBoxes sr4CubeBox sr4SimplexBox hBox
  set C := sr4MarkBoxes.filter sr4CubeBox
  set S := sr4MarkBoxes.filter sr4SimplexBox
  have hSplit : (C.map fun b => (sr4MidTerm f b : ℝ)/10^12 - R*((sr4ErrorTerm b : ℝ)/10^8)).sum =
      ((C.map (sr4MidTerm f)).sum : ℝ)/10^12 - R*(((C.map sr4ErrorTerm).sum : ℝ)/10^8) := by
    rw [sum_map_sub']
    simp only [Int.cast_list_sum, Nat.cast_list_sum, List.map_map, Function.comp_def,
      div_eq_mul_inv, List.sum_map_mul_right, List.sum_map_mul_left]
  have hSimpSum : (S.map fun b => (sr4SimplexTerm f b : ℝ)/10^12).sum =
      ((S.map (sr4SimplexTerm f)).sum : ℝ)/10^12 := by
    simp only [Int.cast_list_sum, List.map_map, Function.comp_def, div_eq_mul_inv,
      List.sum_map_mul_right]
  rw [hSplit, hSimpSum] at hSum
  have hMid' : (-3481486783 : ℝ) ≤ (f 16016 : ℝ) + ((C.map (sr4MidTerm f)).sum : ℝ) := by
    exact_mod_cast hMid
  have hErr' : ((C.map sr4ErrorTerm).sum : ℝ) ≤ 188982155 := by exact_mod_cast hErr
  have hSimp' : (4595016158 : ℝ) ≤ ((S.map (sr4SimplexTerm f)).sum : ℝ) := by exact_mod_cast hSimp
  have hRpos : 0 ≤ R := by rw [hR]; norm_num [sr4BoxRemainder]
  have hScaleErr := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hErr' (by norm_num : (0 : ℝ) ≤ 10^8)) hRpos
  have hRval : R = 1100 / (24 * 1001^2) + 4/10^6 := by rw [hR, sr4BoxRemainder]
  change (1:ℝ)/1250 ≤ sr4F 1 + (sr4MarkBoxes.map fun b => sr4BoxCoeff b * sr4IntBox sr4Clip b 1).sum
  have hNum : (1:ℝ)/1250 ≤ -3481486783/10^12 - 4/10^6 - R*(188982155/10^8) + 4595016158/10^12 := by
    rw [hRval]; norm_num
  linarith only [hBase, hSum, hMid', hScaleErr, hSimp', hNum]

end Goldbach
