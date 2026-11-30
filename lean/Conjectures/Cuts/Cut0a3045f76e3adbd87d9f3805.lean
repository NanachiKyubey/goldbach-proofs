import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 严格短窗内孪生素数对的对数权质量最终至少为 c·X。
-- child 1 en: The log-weighted twin-pair mass in the strict short window is eventually at least c*X.
-- child 2 zh: 对任意截点 B 和下界 N，可取到同时超过两者的 X。
-- child 2 en: For any cutoff B and lower bound N, one can pick X exceeding both.

theorem Conjectures.Cuts.Cut0a3045f76e3adbd87d9f3805
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * ↑X ≤ ∑ x4 ∈ Finset.range ((2 : ℕ) * X + (1 : ℕ)),
        if X < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * X ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))
        then Real.log ↑x4 * Real.log ↑(x4 + (2 : ℕ)) else (0 : ℝ))
    (h₂ : ∀ (B : ℕ) (N : ℕ), ∃ X : ℕ, B < X ∧ N ≤ X) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧
      x1 * ↑x3 ≤ ∑ x4 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)),
        if x3 < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * x3 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))
        then Real.log ↑x4 * Real.log ↑(x4 + (2 : ℕ)) else (0 : ℝ)) := by
  obtain ⟨c, hc, N, hS⟩ := h₁
  refine ⟨c, hc, ?_⟩
  intro B
  obtain ⟨X, hB, hNX⟩ := h₂ B N
  exact ⟨X, hB, hS X hNX⟩
