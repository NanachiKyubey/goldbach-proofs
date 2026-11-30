import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

theorem Conjectures.Cuts.Taska5b447bfe861e25399a191e7 : (∀ x1 ≤ (0 : ℝ), (1 / 2 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (0 : ℕ) < {x8 ∈ (Finset.range (x5 + (1 : ℕ))).product (Fintype.piFinset fun (x8 : Fin (6 : ℕ)) => Finset.range (x5 + (1 : ℕ))) | Nat.Prime x8.1 ∧ Nat.Prime (x5 - (x8.1 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ)))) ∧ (↑(∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1}.card) := by
  intro x1 h1 h2
  linarith
