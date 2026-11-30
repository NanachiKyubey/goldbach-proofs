import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 1 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 1, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 1 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 1, the remaining conditions hold.

theorem Conjectures.Cuts.Cut050671dc2edf4e5c6a78837c
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (1 : ℝ) → (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → (↑{x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}.card : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / ((↑x10 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, ((↑x10 : ℝ) - (1 : ℝ)) / ((↑x10 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ))
    (h₂ : ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → (↑{x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}.card : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / ((↑x10 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, ((↑x10 : ℝ) - (1 : ℝ)) / ((↑x10 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → (↑{x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}.card : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / ((↑x10 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * (↑x4 : ℝ) * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, ((↑x10 : ℝ) - (1 : ℝ)) / ((↑x10 : ℝ) - (2 : ℝ))) / Real.log (↑x4 : ℝ) ^ (2 : ℕ)) := by
  intro x1
  by_cases hB : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)
