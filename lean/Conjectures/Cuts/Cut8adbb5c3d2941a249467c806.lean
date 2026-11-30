import Mathlib

/-!
# Cut of `L-goldbach-cut-cec2d8d81f75593ed1335124`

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

theorem Conjectures.Cuts.Cut8adbb5c3d2941a249467c806
    (h₁ : ∀ (x1 : ℝ),   (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ x6 ≥ x5,               ∀ (x8 : ℕ),                 x6 / (2 : ℕ) ≤ x8 →                   x8 ≤ x6 →                     have x11 : ℕ := Max.max (1 : ℕ) ⌈↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3⌉₊;                     ↑{x12 ∈ Finset.Icc (x8 - x11) x8 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x11 / Real.log ↑x6 ^ x1)
    (h₂ : ∀ (x1 : ℝ),   (0 : ℝ) < x1 → (1 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ x6 ≥ x5,               ∀ (x8 : ℕ),                 x6 / (2 : ℕ) ≤ x8 →                   x8 ≤ x6 →                     have x11 : ℕ := Max.max (1 : ℕ) ⌈↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3⌉₊;                     ↑{x12 ∈ Finset.Icc (x8 - x11) x8 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x11 / Real.log ↑x6 ^ x1) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ x6 ≥ x5,               ∀ (x8 : ℕ),                 x6 / (2 : ℕ) ≤ x8 →                   x8 ≤ x6 →                     have x11 : ℕ := Max.max (1 : ℕ) ⌈↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3⌉₊;                     ↑{x12 ∈ Finset.Icc (x8 - x11) x8 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x11 / Real.log ↑x6 ^ x1) := by
  intro x1 hpos
  by_cases hle : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hpos hle
  · exact h₂ x1 hpos (lt_of_not_ge hle)
