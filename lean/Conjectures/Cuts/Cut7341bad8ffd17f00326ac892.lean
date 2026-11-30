import Mathlib

-- child 1 zh: 小参数段 1 < x1 ≤ 10 上的数位集计数界。
-- child 1 en: The digit-set counting bound on the small parameter range 1 < x1 <= 10.
-- child 2 zh: 大参数段 10 < x1 上的同一计数界。
-- child 2 en: The same counting bound on the large parameter range 10 < x1.

theorem Conjectures.Cuts.Cut7341bad8ffd17f00326ac892
    (h1 : ∀ (x1 : ℕ), (1 : ℕ) < x1 → (2 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → ∀ x4 ⊆ Finset.range x1, (2 : ℕ) ≤ x4.card → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8) (x1 ^ (x8 + (1 : ℕ))) | ((x1.digits x9).all fun (x10 : ℕ) => Decidable.decide (x10 ∈ x4)) = Bool.true} | Even x9 ∧ ∀ x10 ∈ Finset.range (x9 + (1 : ℕ)), ¬(Nat.Prime x10 ∧ Nat.Prime (x9 - x10))}.card ≤ x7 * √↑x4.card ^ x8)
    (h2 : ∀ (x1 : ℕ), (10 : ℕ) < x1 → (2 : ℕ) ≤ x1 → ∀ x4 ⊆ Finset.range x1, (2 : ℕ) ≤ x4.card → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8) (x1 ^ (x8 + (1 : ℕ))) | ((x1.digits x9).all fun (x10 : ℕ) => Decidable.decide (x10 ∈ x4)) = Bool.true} | Even x9 ∧ ∀ x10 ∈ Finset.range (x9 + (1 : ℕ)), ¬(Nat.Prime x10 ∧ Nat.Prime (x9 - x10))}.card ≤ x7 * √↑x4.card ^ x8) :
    (∀ (x1 : ℕ), (1 : ℕ) < x1 → (2 : ℕ) ≤ x1 → ∀ x4 ⊆ Finset.range x1, (2 : ℕ) ≤ x4.card → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8) (x1 ^ (x8 + (1 : ℕ))) | ((x1.digits x9).all fun (x10 : ℕ) => Decidable.decide (x10 ∈ x4)) = Bool.true} | Even x9 ∧ ∀ x10 ∈ Finset.range (x9 + (1 : ℕ)), ¬(Nat.Prime x10 ∧ Nat.Prime (x9 - x10))}.card ≤ x7 * √↑x4.card ^ x8) := by
  intro x1 hlt h2le
  by_cases hcut : x1 ≤ (10 : ℕ)
  · exact h1 x1 hlt h2le hcut
  · exact h2 x1 (lt_of_not_ge hcut) h2le
