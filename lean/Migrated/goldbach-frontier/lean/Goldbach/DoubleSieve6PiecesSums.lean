import Goldbach.DoubleSieve6PiecesEstimates
import Goldbach.DoubleSieve5PiecesRectangles

/-! Reindex a positive product as its two factors, preserving the exact
integer support and exponential phase. -/

namespace Goldbach.DS6.Pieces

open Finset
open scoped Classical

noncomputable section

theorem sum_factor_pairs {R : Type*} [AddCommMonoid R] (Y : ℕ) (F : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 Y, ∑ d ∈ n.divisors, F d (n / d)) =
      ∑ k ∈ Icc 1 Y, ∑ j ∈ Icc 1 Y, if k * j ≤ Y then F k j else 0 := by
  let S := Icc 1 Y
  have hIoc : Ioc 0 Y = S := by ext i; simp [S, Nat.succ_le_iff]
  calc
    _ = ∑ n ∈ S, ∑ t ∈ S ×ˢ S, if t.1 * t.2 = n then F t.1 t.2 else 0 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hnY⟩ := mem_Icc.mp hn
      rw [← Nat.sum_divisorsAntidiagonal F,
        Nat.divisorsAntidiagonal_eq_prod_filter_of_le (by omega) hnY, hIoc, sum_filter]
    _ = ∑ t ∈ S ×ˢ S, if t.1 * t.2 ≤ Y then F t.1 t.2 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      have hp := Nat.mul_pos (mem_Icc.mp (mem_product.mp ht).1).1
        (mem_Icc.mp (mem_product.mp ht).2).1
      rw [sum_ite_eq]
      simp [S, show 1 ≤ t.1 * t.2 from hp]
    _ = _ := sum_product _ _ _

theorem fourier_factor_pairs (F : ℕ → ℕ → ℝ) (X : ℕ) (α : ℝ) :
    dsWhat (fun _ n => ∑ d ∈ n.divisors, F d (n / d)) X α =
      ∑ k ∈ Icc 1 (Y X), ∑ j ∈ Icc 1 (Y X), if k * j ≤ Y X then
        (F k j : ℂ) * e ((k : ℝ) * j * α) else 0 := by
  unfold dsWhat dsWC expSum
  simp only [Complex.ofReal_sum, sum_mul]
  rw [← sum_factor_pairs]
  refine sum_congr rfl fun n _ => sum_congr rfl fun k hk => ?_
  have he : (k : ℝ) * ((n / k : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
  rw [he]

theorem polynomial_eq_of_intervals {ι : Type*} (pieces : ℕ → ℕ → Finset ι)
    (data : ℕ → ℕ → ι → DS5Pieces.TypeIInterval) (F : ℕ → ℕ → ℝ) (X : ℕ)
    (hF : ∀ k ∈ Icc 1 (Y X), ∀ j ∈ Icc 1 (Y X), k * j ≤ Y X →
      (F k j : ℂ) = ∑ i ∈ pieces X k,
        if (data X k i).lo < j ∧ j ≤ (data X k i).hi then (data X k i).weight else 0)
    (α : ℝ) :
    dsWhat (fun _ n => ∑ d ∈ n.divisors, F d (n / d)) X α =
      DS5Pieces.typeIPolynomial pieces data X α := by
  rw [fourier_factor_pairs]
  unfold DS5Pieces.typeIPolynomial
  refine sum_congr rfl fun k hk => ?_
  have hk0 := (mem_Icc.mp hk).1
  calc
    _ = ∑ j ∈ Icc 1 (Y X), ∑ i ∈ pieces X k,
        if k * j ≤ Y X ∧ (data X k i).lo < j ∧ j ≤ (data X k i).hi then
          (data X k i).weight * e ((k : ℝ) * j * α) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      by_cases h : k * j ≤ Y X
      · rw [if_pos h, hF k hk j hj h, sum_mul]
        simp only [h, true_and, ite_mul, zero_mul]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext j
      have hbound : k * j ≤ Y X ↔ j ≤ Y X / k := by
        rw [mul_comm, Nat.le_div_iff_mul_le hk0]
      have hdiv : Y X / k ≤ Y X := Nat.div_le_self _ _
      simp only [mem_filter, mem_Icc, mem_Ioc, le_min_iff, hbound]
      omega

theorem dyadic_pair_sum (X : ℕ) (F : ℕ → ℕ → ℂ) (B : Finset (ℕ × ℕ))
    (hB : B ⊆ srSides X ×ˢ srSides X)
    (hsupport : ∀ k j, F k j ≠ 0 → k ∈ Icc 1 (Y X) ∧ j ∈ Icc 1 (Y X))
    (hBzero : ∀ b ∈ srSides X ×ˢ srSides X, b ∉ B →
      ∀ k ∈ J_N b.1, ∀ j ∈ J_N b.2, F k j = 0) :
    (∑ k ∈ Icc 1 (Y X), ∑ j ∈ Icc 1 (Y X), F k j) =
      ∑ b ∈ B, ∑ k ∈ J_N b.1, ∑ j ∈ J_N b.2, F k j := by
  rw [SieveRangePieces.sum_dyadic X (fun k => ∑ j ∈ Icc 1 (Y X), F k j)
    (fun k hk => sum_eq_zero fun j _ => not_not.mp (fun h => hk (hsupport k j h).1))]
  calc
    _ = ∑ M ∈ srSides X, ∑ k ∈ J_N M, ∑ N ∈ srSides X, ∑ j ∈ J_N N, F k j := by
      refine sum_congr rfl fun M _ => sum_congr rfl fun k _ => ?_
      exact SieveRangePieces.sum_dyadic X (F k) (fun j hj => not_not.mp fun h => hj (hsupport k j h).2)
    _ = ∑ b ∈ srSides X ×ˢ srSides X, ∑ k ∈ J_N b.1, ∑ j ∈ J_N b.2, F k j := by
      rw [sum_product]
      exact sum_congr rfl fun M _ => sum_comm
    _ = _ := by
      symm
      exact sum_subset hB fun b hb hnot =>
        sum_eq_zero fun k hk => sum_eq_zero fun j hj => hBzero b hb hnot k hk j hj

end

end Goldbach.DS6.Pieces
