import Mathlib

/-!
# Cut of `L-goldbach-cut-3c8567a048a0784f50d520a9`

The frozen statement is split over the size of its outer parameter: the small
range carries the content, the large range is the tail.  The two halves cover every value of the
parameter and the conclusion is passed through unchanged, so each half stands on its own.

* `h₁` (small parameter: 0 < x ≤ 1)
* `h₂` (large parameter: x > 1)

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is a case split on `x ≤ 1`.
-/

-- child 1 zh: 参数 0 < x ≤ 1 的情形。
-- child 1 en: small parameter: 0 < x ≤ 1
-- child 2 zh: 参数 x > 1 的情形。
-- child 2 en: large parameter: x > 1

theorem Conjectures.Cuts.Cut87e0cc601b228d077c210035
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) ≤ √(↑x6 : ℝ) → (↑{x12 : ℕ | x12 ∈ Finset.Icc (x6 - x7) x6 ∧ Even x12 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ Nat.Prime (x14 + (6 : ℕ)) ∧ x13 + x14 = x12}.ncard : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) ≤ √(↑x6 : ℝ) → (↑{x12 : ℕ | x12 ∈ Finset.Icc (x6 - x7) x6 ∧ Even x12 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ Nat.Prime (x14 + (6 : ℕ)) ∧ x13 + x14 = x12}.ncard : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) ≤ √(↑x6 : ℝ) → (↑{x12 : ℕ | x12 ∈ Finset.Icc (x6 - x7) x6 ∧ Even x12 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ Nat.Prime (x14 + (6 : ℕ)) ∧ x13 + x14 = x12}.ncard : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro x1 hpos
  by_cases hle : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hpos hle
  · exact h₂ x1 hpos (lt_of_not_ge hle)
