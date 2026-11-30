import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Defs

-- Replace both sample premises with independent closed propositions.
-- Optional bilingual descriptions, one pair per premise:
-- For example, use child 1 zh: and child 1 en: in separate line comments.

theorem Conjectures.Cuts.Cut56d855778f89b89b2d29f879 (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7)
    (h₂ : ∀ (x : ℝ), (0 : ℝ) < x → (0 : ℝ) < x) : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2 ∧ Odd x2 ∧ Nat.Prime (x1 - x2) ∧ Odd (x1 - x2), Real.log ↑x2 * Real.log ↑(x1 - x2)) / ↑x1; ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : Finset ℕ := Finset.Ioc ⌊x3⌋₊ ⌊x3 + (123 : ℝ) * x5⌋₊;         x2 * x5 ≤ ∑ x7 ∈ x6, x1 x7 ∧ (0 : ℝ) < x2) := by
  obtain ⟨x2, hx2pos, hforall⟩ := h₁
  refine ⟨x2, hx2pos, ?_⟩
  intro x3 hx3
  exact ⟨hforall x3 hx3, hx2pos⟩
