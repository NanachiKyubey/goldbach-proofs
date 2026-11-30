import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 孪生素数对计数在二倍区间上有一致下界：对每个正常数 K，存在阈值 N，
-- 使得所有 X 至少为 N 时，K 乘以 X 除以对数的平方不超过该二倍区间内的孪生对数目。
-- child 1 en: The twin-pair count in the dyadic interval has a uniform lower bound: for every
-- positive constant K there is a threshold N such that every X at least N satisfies K times X
-- over squared log at most the number of twin pairs in that dyadic interval.
-- child 2 zh: 权重 X 除以对数的平方在 X 至少为 2 时严格为正（对数严格递增且 log 2 为正）。
-- child 2 en: The weight X over squared log is strictly positive once X is at least 2, because the
-- logarithm is strictly increasing and the log of 2 is positive.

theorem Conjectures.Cuts.Cut5a46c8d9f8b6f737a11f35b5
    (h₁ : ∀ (K : ℝ), 0 < K → ∃ (N : ℕ), ∀ (X : ℕ), N ≤ X →
      K * ↑X / Real.log ↑X ^ (2 : ℕ) ≤
        ↑{x4 ∈ Finset.Ioc X ((2 : ℕ) * X) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card)
    (h₂ : ∀ (X : ℕ), 2 ≤ X → 0 < ↑X / Real.log ↑X ^ (2 : ℕ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧
      x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤
        ↑{x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro x2
  obtain ⟨N, hN⟩ := h₁ (1 : ℝ) (by norm_num)
  set X := max (max x2 N + 1) 2 with hXdef
  refine ⟨X, ?_, ?_⟩
  · omega
  · have hN' : N ≤ X := by omega
    have h1X := hN _ hN'
    have hX2 : 2 ≤ X := by omega
    have hfX := h₂ _ hX2
    calc
      (1 / 2 : ℝ) * ↑X / Real.log ↑X ^ (2 : ℕ)
          = (1 / 2 : ℝ) * (↑X / Real.log ↑X ^ (2 : ℕ)) := by ring
      _ ≤ 1 * (↑X / Real.log ↑X ^ (2 : ℕ)) := by
        have hle := mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) (le_of_lt hfX)
        linarith
      _ = 1 * ↑X / Real.log ↑X ^ (2 : ℕ) := by ring
      _ ≤ ↑{x4 ∈ Finset.Ioc X ((2 : ℕ) * X) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card := h1X
