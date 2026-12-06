import Goldbach.DoubleSieve5PiecesFreezing
import Mathlib.Analysis.PSeries

/-! The full-grid cost of deleting a repeated prime at or above the rough cutoff. -/

namespace Goldbach
open Finset DS5Plan
open scoped Classical
noncomputable section

namespace DS5Pieces

theorem squareful_card_le {X : ℕ} (hX : 3 ≤ X) (t : ℝ) :
    (((Icc 1 (Y X)).filter (squareful X t)).card : ℝ) ≤ 4 * x X ^ (1 - t) := by
  have hx := SieveRangePieces.one_lt_x hX
  have hx0 := zero_lt_one.trans hx
  let Z := ⌈x X ^ t⌉₊
  have hZ : 1 ≤ Z := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    have hceil : x X ^ t ≤ (Z : ℝ) := Nat.le_ceil _
    simp [hz, (Real.rpow_pos_of_pos hx0 t).not_ge] at hceil
  let D := Ioo (Z - 1) (Y X + 1)
  let F := fun d : ℕ => (Icc 1 (Y X)).filter (fun n => d ^ 2 ∣ n)
  have hsub : (Icc 1 (Y X)).filter (squareful X t) ⊆ D.biUnion F := by
    intro n hn
    obtain ⟨hnI, d, hd, hdt, hdvd⟩ := mem_filter.mp hn
    have hdz : Z ≤ d := Nat.ceil_le.mpr hdt
    have hdY := (Nat.le_of_dvd (mem_Icc.mp hnI).1 (Nat.dvd_of_mem_primeFactors hd)).trans (mem_Icc.mp hnI).2
    refine mem_biUnion.mpr ⟨d, mem_Ioo.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨hnI, hdvd⟩⟩
  have hF (d : ℕ) (hd : d ∈ D) : ((F d).card : ℝ) ≤ (Y X : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
    have hd0 := (Nat.zero_le _).trans_lt (mem_Ioo.mp hd).1
    have heq : F d = ((range (Y X + 1)).filter fun n => n ≠ 0 ∧ d ^ 2 ∣ n) := by
      ext n
      simp only [F, mem_filter, mem_Icc, mem_range]
      omega
    rw [heq, Nat.card_multiples']
    have hd' : 0 < (d : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hd0) _
    rw [← div_eq_mul_inv, le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self (Y X) (d ^ 2)
  have hsum : (∑ d ∈ D, ((d : ℝ) ^ 2)⁻¹) ≤ 2 / (x X ^ t) := by
    refine (sum_Ioo_inv_sq_le (α := ℝ) (Z - 1) (Y X + 1)).trans ?_
    have he : Z - 1 + 1 = Z := by omega
    have he' : ((Z - 1 : ℕ) : ℝ) + 1 = (Z : ℝ) := by exact_mod_cast he
    rw [he']
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hx0 t) (Nat.le_ceil _)
  calc
    _ ≤ ∑ d ∈ D, ((F d).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ d ∈ D, (Y X : ℝ) * ((d : ℝ) ^ 2)⁻¹ := sum_le_sum hF
    _ = (Y X : ℝ) * ∑ d ∈ D, ((d : ℝ) ^ 2)⁻¹ := (mul_sum ..).symm
    _ ≤ (Y X : ℝ) * (2 / x X ^ t) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = _ := by
      have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
      rw [hY, Real.rpow_sub hx0, Real.rpow_one]
      ring

end DS5Pieces

theorem ds5_squareful_deletion : DS5Plan.squarefulDeletion := by
  intro W t ε K _ _ _ hK hbound
  refine ⟨4 * K ^ 2, by positivity, 3, le_rfl, ?_⟩
  intro X hX
  let S := (Icc 1 (Y X)).filter (squareful X t)
  let W' : DSWeight := fun X n => if squareful X t n then W X n else 0
  have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x hX)
  have hS : S ⊆ Icc 1 (Y X) := filter_subset _ _
  have hzero (n : ℕ) (hn : n ∈ Icc 1 (Y X)) (ho : n ∉ S) : W' X n = 0 := by
    have hn' : ¬ squareful X t n := fun hp => ho (mem_filter.mpr ⟨hn, hp⟩)
    exact if_neg hn'
  have hb (n : ℕ) (hn : n ∈ S) : |W' X n| ≤ K * x X ^ (ε / 2) := by
    have hs := (mem_filter.mp hn).2
    simpa only [W', if_pos hs] using hbound X n hX (hS hn)
  calc
    _ ≤ (S.card : ℝ) * (K * x X ^ (ε / 2)) ^ 2 :=
      DS5Pieces.gridMean_of_coefficient_support X W' S hS hzero hb
    _ ≤ (4 * x X ^ (1 - t)) * (K * x X ^ (ε / 2)) ^ 2 :=
      mul_le_mul_of_nonneg_right (DS5Pieces.squareful_card_le hX t) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le, mul_mul_mul_comm, ← Real.rpow_add hx]
      congr 2
      push_cast
      ring

end
end Goldbach
