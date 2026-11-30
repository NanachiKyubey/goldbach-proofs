import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Replace both sample premises with independent closed propositions.
-- Optional bilingual descriptions, one pair per premise:
-- For example, use child 1 zh: and child 1 en: in separate line comments.

theorem Conjectures.Cuts.Cutb000691da1e915e24dbc85ee (h₁ : ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N → Even N →
      ∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧
        ∃ (a : Fin 5 → ℕ), N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1))
    (h₂ : ∀ (N : ℕ),
      (∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧
        ∃ (a : Fin 5 → ℕ), N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1)) →
      (∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ q ≤ p ∧
        ∃ (a : Fin 5 → ℕ), N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1))) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x6 ≤ x5) := by
  obtain ⟨N₀, hN⟩ := h₁
  refine ⟨N₀, fun N hle hEven => ?_⟩
  obtain ⟨p, q, hp, hq, hpq, a, hEq⟩ := hN N hle hEven
  obtain ⟨p', q', hp', hq', hqp', a', hEq'⟩ := h₂ N ⟨p, q, hp, hq, hpq, a, hEq⟩
  exact ⟨p', q', hp', hq', a', hEq', hqp'⟩
