import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

-- Replace both sample premises with independent closed propositions.
-- Optional bilingual descriptions, one pair per premise:
-- For example, use child 1 zh: and child 1 en: in separate line comments.

theorem Conjectures.Cuts.Cutda3f4a64e3c6f865cd70b116 (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card)
    (h₂ : ∀ (n : ℕ), 0 ≤ n) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ (0 : ℕ) ≤ x2) := by
  obtain ⟨x1, hx1⟩ := h₁
  refine ⟨x1, ?_⟩
  intro x2 hx2 hEven
  exact ⟨hx1 x2 hx2 hEven, Nat.zero_le _⟩
