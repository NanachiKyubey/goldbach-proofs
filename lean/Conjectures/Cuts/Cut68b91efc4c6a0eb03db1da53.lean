import Mathlib

/-!
# Cut of `L-goldbach-cut-41abc43041f207f79fe32397`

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

theorem Conjectures.Cuts.Cut68b91efc4c6a0eb03db1da53
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 → |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12 % x8 = x10 % x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12 - (∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12.Coprime x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧ ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 → |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12 % x8 = x10 % x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12 - (∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12.Coprime x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧ ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 → |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12 % x8 = x10 % x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12 - (∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12.Coprime x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧ ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1) := by
  intro x1 hpos
  by_cases hle : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hpos hle
  · exact h₂ x1 hpos (lt_of_not_ge hle)
