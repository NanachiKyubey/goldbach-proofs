import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 6 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 6, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 6 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 6, the remaining conditions hold.

theorem Conjectures.Cuts.Cut0b465b4b70a3132beba4f319
    (h₁ : ∀ (x1 : ℕ), x1 ≤ (6 : ℕ) → Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → (0 : ℕ) < x6 → x5.Coprime x6 → (x5 * x6 * (x5 + x6)).primeFactors.prod id < x5 + x6 → Real.log ((16 : ℝ) * (↑x5 ^ (2 : ℕ) + ↑x5 * ↑x6 + ↑x6 ^ (2 : ℕ))) / (2 : ℝ) ≤ ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x5 * x6 * (x5 + x6)).primeFactors.prod id) + x4)
    (h₂ : ∀ (x1 : ℕ), (6 : ℕ) < x1 → Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → (0 : ℕ) < x6 → x5.Coprime x6 → (x5 * x6 * (x5 + x6)).primeFactors.prod id < x5 + x6 → Real.log ((16 : ℝ) * (↑x5 ^ (2 : ℕ) + ↑x5 * ↑x6 + ↑x6 ^ (2 : ℕ))) / (2 : ℝ) ≤ ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x5 * x6 * (x5 + x6)).primeFactors.prod id) + x4) :
    (∀ (x1 : ℕ), Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → (0 : ℕ) < x6 → x5.Coprime x6 → (x5 * x6 * (x5 + x6)).primeFactors.prod id < x5 + x6 → Real.log ((16 : ℝ) * (↑x5 ^ (2 : ℕ) + ↑x5 * ↑x6 + ↑x6 ^ (2 : ℕ))) / (2 : ℝ) ≤ ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x5 * x6 * (x5 + x6)).primeFactors.prod id) + x4) := by
  intro x1
  by_cases hB : x1 ≤ (6 : ℕ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by omega)
