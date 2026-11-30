import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 对每个 c>0，严格短窗内的孪生素数对计数最终至少为 c·X/(log X)^2。
-- child 1 en: For every c>0, the twin-pair count in the strict short window is eventually at least c*X/(log X)^2.
-- child 2 zh: 对任意截点 B 和下界 N，可取到同时超过两者的 X。
-- child 2 en: For any cutoff B and lower bound N, one can pick X exceeding both.

theorem Conjectures.Cuts.Cutd58147cfeeaa8a6a75b6db63
    (h₁ : ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * ↑X / (Real.log ↑X) ^ (2 : ℕ) ≤
        ↑{x4 ∈ Finset.range ((2 : ℕ) * X + (1 : ℕ)) |
          X < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * X ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card)
    (h₂ : ∀ (B : ℕ) (N : ℕ), ∃ X : ℕ, B < X ∧ N ≤ X) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧
      x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤
        ↑{x4 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) |
          x3 < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * x3 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  obtain ⟨N, hS⟩ := h₁ 1 (by norm_num)
  refine ⟨1, by norm_num, ?_⟩
  intro B
  obtain ⟨X, hB, hNX⟩ := h₂ B N
  exact ⟨X, hB, hS X hNX⟩
