import Mathlib

/-!
# Cut of `L-goldbach-cut-24fb643166d87f55de6f24c0`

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

theorem Conjectures.Cuts.Cut17f903b5bd1e898ef2e34ede
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → ↑{x13 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → ↑{x13 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → ↑{x13 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1) := by
  intro x1 hpos
  by_cases hle : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hpos hle
  · exact h₂ x1 hpos (lt_of_not_ge hle)
