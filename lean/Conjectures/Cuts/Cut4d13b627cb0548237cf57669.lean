import Mathlib

/-!
Split of the forbidden-neighbour digit-support exception bound by the size of
the digit set.  The parent statement is cut into the boundary case of a
two-element digit set and the case of at least three digits.

child 1 zh: 数字集恰有两个元素时的幂节省界。
child 1 en: Power-saving bound in the boundary case of a two-element digit set.
child 2 zh: 数字集至少有三个元素时的幂节省界。
child 2 en: Power-saving bound when the digit set has at least three elements.
-/

theorem Conjectures.Cuts.Cut4d13b627cb0548237cf57669
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → x3.card = 2 → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → ↑{x10 ∈ {x10 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x8, x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1} | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)}.card ≤ x7 * ((1 : ℝ) + ↑{x10 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x8, x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6))
    (h₂ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → 3 ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → ↑{x10 ∈ {x10 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x8, x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1} | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)}.card ≤ x7 * ((1 : ℝ) + ↑{x10 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x8, x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → ↑{x10 ∈ {x10 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x8, x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1} | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)}.card ≤ x7 * ((1 : ℝ) + ↑{x10 ∈ Finset.range (x1 ^ x8 / (2 : ℕ)) | (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x8, x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6)) := by
  intro x1 hx1 x3 hsub hc2
  by_cases h : x3.card = 2
  · exact h₁ x1 hx1 x3 hsub hc2 h
  · exact h₂ x1 hx1 x3 hsub hc2 (by omega)
