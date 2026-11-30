import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- child 1 zh: 存在统一正常数 C，使每个布尔实矩阵可由至多 2^(C*rank(M)^(49999/100000)) 个单色矩形覆盖。
-- child 1 en: There is a uniform C > 0 such that every Boolean real matrix admits a monochromatic cover with at most 2^(C*rank(M)^(49999/100000)) rectangles.
-- child 2 zh: 用 k 个乘积集合覆盖整个有限矩阵时，其中一个集合的面积至少为总面积除以 k。
-- child 2 en: If k Cartesian rectangles cover a finite matrix, one has area at least the total area divided by k.

theorem Conjectures.Cuts.Cut670494d00cba3f2515ffb040
    (hCover : ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        (∀ i j, M i j = 0 ∨ M i j = 1) →
        ∃ k : ℕ, 0 < k ∧
          ∃ (A : Fin k → Finset (Fin m)) (B : Fin k → Finset (Fin n)) (v : Fin k → ℝ),
            (∀ s, v s = 0 ∨ v s = 1) ∧
            (∀ s, ∀ i ∈ A s, ∀ j ∈ B s, M i j = v s) ∧
            (∀ i j, ∃ s, i ∈ A s ∧ j ∈ B s) ∧
            (k : ℝ) ≤ Real.rpow 2 (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (hHeavy : ∀ m n k : ℕ, 0 < k →
      ∀ (A : Fin k → Finset (Fin m)) (B : Fin k → Finset (Fin n)),
        (∀ i j, ∃ s, i ∈ A s ∧ j ∈ B s) →
        ∃ s : Fin k, m * n ≤ k * ((A s).card * (B s).card)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 + (1 : ℕ) → (2 : ℕ) * Nat.card { x13 : Fin x3 × Fin x4 // x10 x13.1 x13.2 = (1 : ℝ) } ≤ x3 * x4 → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (x16 = (0 : ℝ) ∨ x16 = (1 : ℝ)) ∧ (4 : ℕ) * (x2 + (3 : ℕ)) * Nat.card { x17 : Fin x3 × Fin x4 // x17 ∈ x14.product x15 ∧ x10 x17.1 x17.2 ≠ x16 } ≤ x14.card * x15.card ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  classical
  obtain ⟨C, hC, hCov⟩ := hCover
  refine ⟨2 * C, by positivity, ?_⟩
  intro R m n hR hm hn hmR hnR M hBool hRank hDensity
  obtain ⟨k, hk, A, B, v, hv, hMono, hAll, hkBound⟩ := hCov m n M hBool
  obtain ⟨s, hArea⟩ := hHeavy m n k hk A B hAll
  have hRankR : (M.rank : ℝ) ≤ 2 * (R : ℝ) := by
    exact_mod_cast (show M.rank ≤ 2 * R by omega)
  have hPow : (M.rank : ℝ).rpow (49999 / 100000 : ℝ) ≤
      2 * (R : ℝ).rpow (49999 / 100000 : ℝ) := by
    calc
      _ ≤ (2 * (R : ℝ)).rpow (49999 / 100000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hRankR (by norm_num)
      _ = (2 : ℝ).rpow (49999 / 100000 : ℝ) *
          (R : ℝ).rpow (49999 / 100000 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (R : ℝ).rpow (49999 / 100000 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
        have h := Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (49999 / 100000 : ℝ) ≤ 1)
        simpa using h
  have hkFinal : (k : ℝ) ≤ Real.rpow 2
      ((2 * C) * (R : ℝ).rpow (49999 / 100000 : ℝ)) := by
    apply hkBound.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hPow hC.le]
  refine ⟨A s, B s, v s, hv s, ?_, ?_⟩
  · have hempty : IsEmpty {ij : Fin m × Fin n // ij ∈ (A s).product (B s) ∧ M ij.1 ij.2 ≠ v s} := by
      refine ⟨?_⟩
      rintro ⟨ij, hij, hne⟩
      exact hne (hMono s ij.1 (Finset.mem_product.mp hij).1 ij.2 (Finset.mem_product.mp hij).2)
    have hzero : Nat.card {ij : Fin m × Fin n // ij ∈ (A s).product (B s) ∧ M ij.1 ij.2 ≠ v s} = 0 :=
      @Nat.card_of_isEmpty _ hempty
    rw [hzero]
    simp
  · have hAreaR : (m : ℝ) * (n : ℝ) ≤
        (k : ℝ) * ((A s).card : ℝ) * ((B s).card : ℝ) := by
      exact_mod_cast (show m * n ≤ k * (A s).card * (B s).card by simpa [Nat.mul_assoc] using hArea)
    calc
      (m : ℝ) * (n : ℝ) ≤ (k : ℝ) * ((A s).card : ℝ) * ((B s).card : ℝ) := hAreaR
      _ = (k : ℝ) * (((A s).card : ℝ) * ((B s).card : ℝ)) := by ring
      _ ≤ Real.rpow 2 ((2 * C) * (R : ℝ).rpow (49999 / 100000 : ℝ)) *
          (((A s).card : ℝ) * ((B s).card : ℝ)) :=
        mul_le_mul_of_nonneg_right hkFinal (by positivity)
      _ = _ := by ring
