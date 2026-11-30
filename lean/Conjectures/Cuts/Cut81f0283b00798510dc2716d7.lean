import Mathlib

/-!
# Cut of `L-goldbach-cut-549ad444736dbc92085c2bfc`

The frozen statement is split into three ranges of its outer parameter.  The three
halves cover the whole range, each carries its own witnesses, and the assembly is two nested case
splits.

* `h₁` (small parameter: 0 < x ≤ 1/3)
* `h₂` (middle parameter: 1/3 ≤ x ≤ 2/3)
* `h₃` (large parameter: x > 2/3)

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is two nested case splits on `x ≤ 1/3` and `x ≤ 2/3`.
-/

-- child 1 zh: 参数 0 < x ≤ 1/3 的情形。
-- child 1 en: small parameter: 0 < x ≤ 1/3
-- child 2 zh: 参数 1/3 ≤ x ≤ 2/3 的情形。
-- child 2 en: middle parameter: 1/3 ≤ x ≤ 2/3

theorem Conjectures.Cuts.Cut81f0283b00798510dc2716d7
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 / 3 : ℝ) → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 / 3 : ℝ) < x1 → x1 ≤ (2 / 3 : ℝ) → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4)
    (h₃ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (2 / 3 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4)
    :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4) := by
  intro x1 hpos
  by_cases h1 : x1 ≤ (1 / 3 : ℝ)
  · exact h₁ x1 hpos h1
  · by_cases h2 : x1 ≤ (2 / 3 : ℝ)
    · exact h₂ x1 hpos (lt_of_not_ge h1) h2
    · exact h₃ x1 hpos (lt_of_not_ge h2)
