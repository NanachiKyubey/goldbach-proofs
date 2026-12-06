import Goldbach.LinnikConstantsAuxSampleCore
import Goldbach.LinnikConstantsAuxOrderMoments0
import Goldbach.LinnikConstantsAuxOrderMoments1
import Goldbach.LinnikConstantsAuxOrderMoments2
import Goldbach.LinnikConstantsAuxOrderMoments3

/-! Combining the certified order tiles into the two frozen moment bounds. -/

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

private lemma moments_eq (i : ℕ) (hi : i < 64) :
    (orderTile checkedOrderBlocks i).moments (256 * i + 1) =
      checkedOrderMoments[i]?.getD (0, 0) := by
  by_cases h₀ : i < 16
  · exact orderMoments0 i (Nat.zero_le _) h₀
  by_cases h₁ : i < 32
  · exact orderMoments1 i (by omega) h₁
  by_cases h₂ : i < 48
  · exact orderMoments2 i (by omega) h₂
  exact orderMoments3 i (by omega) hi

set_option maxRecDepth 8192 in
private theorem moment_totals :
    (∑ i ∈ range 64, (checkedOrderMoments[i]?.getD (0, 0)).1) = 31726406582170 ∧
    (∑ i ∈ range 64, (checkedOrderMoments[i]?.getD (0, 0)).2) = 259964609693760739 := by
  decide +kernel

private lemma sum_order_tiles (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 16384, f k) =
      ∑ i ∈ range 64, ∑ j ∈ range 256, f (256 * i + 1 + j) := by
  have h (m n : ℕ) :
      (∑ k ∈ range (m * n), f (k + 1)) =
        ∑ i ∈ range n, ∑ j ∈ range m, f (m * i + 1 + j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, ih,
        sum_range_succ (fun i => ∑ j ∈ range m, f (m * i + 1 + j)) n]
      have he : (∑ j ∈ range m, f (m * n + j + 1)) =
          ∑ j ∈ range m, f (m * n + 1 + j) :=
        sum_congr rfl fun j _ => by rw [Nat.add_right_comm]
      rw [he]
  have hI (n : ℕ) : (∑ k ∈ Icc 1 n, f k) = ∑ j ∈ range n, f (j + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [Nat.add_comm 1]
  rw [hI, ← show (256 : ℕ) * 64 = 16384 by decide]
  exact h 256 64

theorem order_sample : lk_order_sample := by
  unfold lk_order_sample
  dsimp only
  rw [show (10 : ℝ)^9 = productGrid by norm_num [productGrid],
    show (2 : ℕ)^17 = 131072 by decide, show (2 : ℕ)^14 = 16384 by decide]
  constructor
  · rw [sum_order_tiles, mul_sum]
    calc
      _ ≤ ∑ i ∈ range 64, ((checkedOrderMoments[i]?.getD (0, 0)).1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [← moments_eq i (mem_range.mp hi), Finset.mul_sum]
        simp only [OrderGrid.moments_get, Nat.cast_sum]
        exact sum_le_sum fun j hj => order_tile_upper checkedOrderBlocks_eq (mem_range.mp hi) (mem_range.mp hj)
      _ = _ := by rw [← Nat.cast_sum, moment_totals.1]; norm_num
  · rw [sum_order_tiles, mul_sum]
    calc
      _ ≤ ∑ i ∈ range 64, ((checkedOrderMoments[i]?.getD (0, 0)).2 : ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [← moments_eq i (mem_range.mp hi), Finset.mul_sum]
        simp only [OrderGrid.moments_get, Nat.cast_sum, Nat.cast_mul]
        apply sum_le_sum
        intro j hj
        let k := 256 * i + 1 + j
        change (productGrid : ℝ) * ((k : ℝ) * orderSample 131072 k) ≤
          (k : ℝ) * ((orderTile checkedOrderBlocks i).get j : ℝ)
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (order_tile_upper checkedOrderBlocks_eq (mem_range.mp hi) (mem_range.mp hj)) (Nat.cast_nonneg _)
      _ = _ := by rw [← Nat.cast_sum, moment_totals.2]; norm_num

end
end Goldbach.Linnik
