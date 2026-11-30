import Mathlib

-- child 1 zh: 只对奇数底数 x1 证明同样的计数上界。
-- child 1 en: The same counting bound, restricted to odd bases x1.
-- child 2 zh: 只对非奇数的底数 x1 证明同样的计数上界。
-- child 2 en: The same counting bound, restricted to bases x1 that are not odd.

theorem Conjectures.Cuts.Cutce61ccf3e6f9ae2d51ed40c3
  (h₁ : by
    classical
    exact ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → Odd x1 → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ) (x9 : Finset ℕ), (∀ (x10 : ℕ), x10 ∈ x9 ↔ x10 < x1 ^ x8 ∧ (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ (x11 : ℕ), x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) → ∀ (x11 : Finset ℕ), (∀ x12 ∈ x11, x12 ∈ x9) → (∀ x13 ∈ x11, Even x13 ∧ ¬∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x13) → ↑x11.card ≤ x7 * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6))
  (h₂ : by
    classical
    exact ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → ¬ Odd x1 → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ) (x9 : Finset ℕ), (∀ (x10 : ℕ), x10 ∈ x9 ↔ x10 < x1 ^ x8 ∧ (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ (x11 : ℕ), x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) → ∀ (x11 : Finset ℕ), (∀ x12 ∈ x11, x12 ∈ x9) → (∀ x13 ∈ x11, Even x13 ∧ ¬∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x13) → ↑x11.card ≤ x7 * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6)) :
  (by
    classical
    exact ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ) (x9 : Finset ℕ), (∀ (x10 : ℕ), x10 ∈ x9 ↔ x10 < x1 ^ x8 ∧ (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ (x11 : ℕ), x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) → ∀ (x11 : Finset ℕ), (∀ x12 ∈ x11, x12 ∈ x9) → (∀ x13 ∈ x11, Even x13 ∧ ¬∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x13) → ↑x11.card ≤ x7 * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6)) := by
  classical
  intro x1 hx1 x3 hsub hcard
  by_cases h : Odd x1
  · exact h₁ x1 hx1 x3 hsub hcard h
  · exact h₂ x1 hx1 x3 hsub hcard h
