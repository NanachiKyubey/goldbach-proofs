import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 对每个 c>0，二倍区间内的孪生素数对计数最终至少为 c·X/(log X)^2。
-- child 1 en: For every c>0, the dyadic twin-pair count is eventually at least c*X/(log X)^2.
-- child 2 zh: 当 X≥3 时 log X 为正。
-- child 2 en: For X>=3, log X is positive.

theorem Conjectures.Cuts.Cutb9355e5a194987ddf471d961
    (h₁ : ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * (↑X / (Real.log ↑X) ^ (2 : ℕ)) ≤
        ↑{x5 ∈ Finset.Ioc X ((2 : ℕ) * X) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card)
    (h₂ : ∀ X : ℕ, 3 ≤ X → 0 < Real.log ↑X) :
    (∃ (x1 : ℕ) (x2 : ℝ), (1 : ℝ) ≤ x2 ∧ ∀ (x3 : ℕ), x1 ≤ x3 →
      x2 * (↑x3 / Real.log ↑x3 ^ (2 : ℕ)) ≤
        ↑{x5 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  obtain ⟨N, hS⟩ := h₁ 1 (by norm_num)
  refine ⟨N, 1, by norm_num, ?_⟩
  intro X hX
  exact hS X hX
