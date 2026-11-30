import Mathlib

/-!
# Cut of `L-goldbach-cut-100ecdc67cb82f1c5aa88ff2`

The frozen statement quantifies the outer parameter over a bounded interval, so the
interval is split in half: the lower half and the upper half cover it.  The witnesses stay inside
the statement, so each half keeps its own choice of parameters and the two premises do not mention
each other.

* `h₁` (the lower half: 3 / 2 ≤ x1 < 13 / 8)
* `h₂` (the upper half: 13 / 8 ≤ x1 < 7 / 4)

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is a case split on `x1 < 13 / 8`.
-/

-- child 1 zh: 区间下半段：3 / 2 ≤ x1 < 13 / 8 的情形。
-- child 1 en: the lower half: 3 / 2 ≤ x1 < 13 / 8
-- child 2 zh: 区间上半段：13 / 8 ≤ x1 < 7 / 4 的情形。
-- child 2 en: the upper half: 13 / 8 ≤ x1 < 7 / 4

theorem Conjectures.Cuts.Cut24b17e60045f7e2827306ce4
    (h₁ : ∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (3 / 2 : ℝ) ≤ x1 →       x1 < (13 / 8 : ℝ) →         Irrational x1 →           (∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (0 : ℕ) < x8 → ∀ (x10 : ℤ), x6 / ↑x8 ^ x7 ≤ |x1 - ↑x10 / ↑x8|) →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => Int.fract (↑x7 / x1);             have x8 : ℕ → Finset ℝ := fun (x8 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x8 + (1 : ℕ))).biUnion fun (x9 : ℕ) => {x7 x9, Int.fract (x7 x9 + (1 : ℝ) / x1)});             have x9 : ℝ → ℕ → Prop := fun (x9 : ℝ) (x10 : ℕ) => Int.fract (x9 - x7 x10) < (1 : ℝ) / x1;             ∃ (x10 : ℝ), (0 : ℝ) < x10 ∧ ∃ (x11 : ℕ), ∀ x12 ≥ x11, ∃ (x14 : Finset ℕ), ↑x14.card ≤ x10 * √↑x12 ∧ ∀ x15 ∈ Finset.Icc (4 : ℕ) x12, Even x15 → x15 ∉ x14 → ∀ x19 ∈ x8 x15, ∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ x21 + x22 = x15 ∧ x9 x19 x21 ∧ x9 x19 x22)
    (h₂ : ∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (3 / 2 : ℝ) ≤ x1 →       (13 / 8 : ℝ) ≤ x1 → x1 < (7 / 4 : ℝ) →         Irrational x1 →           (∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (0 : ℕ) < x8 → ∀ (x10 : ℤ), x6 / ↑x8 ^ x7 ≤ |x1 - ↑x10 / ↑x8|) →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => Int.fract (↑x7 / x1);             have x8 : ℕ → Finset ℝ := fun (x8 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x8 + (1 : ℕ))).biUnion fun (x9 : ℕ) => {x7 x9, Int.fract (x7 x9 + (1 : ℝ) / x1)});             have x9 : ℝ → ℕ → Prop := fun (x9 : ℝ) (x10 : ℕ) => Int.fract (x9 - x7 x10) < (1 : ℝ) / x1;             ∃ (x10 : ℝ), (0 : ℝ) < x10 ∧ ∃ (x11 : ℕ), ∀ x12 ≥ x11, ∃ (x14 : Finset ℕ), ↑x14.card ≤ x10 * √↑x12 ∧ ∀ x15 ∈ Finset.Icc (4 : ℕ) x12, Even x15 → x15 ∉ x14 → ∀ x19 ∈ x8 x15, ∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ x21 + x22 = x15 ∧ x9 x19 x21 ∧ x9 x19 x22) :
    (∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (3 / 2 : ℝ) ≤ x1 →       x1 < (7 / 4 : ℝ) →         Irrational x1 →           (∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (0 : ℕ) < x8 → ∀ (x10 : ℤ), x6 / ↑x8 ^ x7 ≤ |x1 - ↑x10 / ↑x8|) →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => Int.fract (↑x7 / x1);             have x8 : ℕ → Finset ℝ := fun (x8 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x8 + (1 : ℕ))).biUnion fun (x9 : ℕ) => {x7 x9, Int.fract (x7 x9 + (1 : ℝ) / x1)});             have x9 : ℝ → ℕ → Prop := fun (x9 : ℝ) (x10 : ℕ) => Int.fract (x9 - x7 x10) < (1 : ℝ) / x1;             ∃ (x10 : ℝ), (0 : ℝ) < x10 ∧ ∃ (x11 : ℕ), ∀ x12 ≥ x11, ∃ (x14 : Finset ℕ), ↑x14.card ≤ x10 * √↑x12 ∧ ∀ x15 ∈ Finset.Icc (4 : ℕ) x12, Even x15 → x15 ∉ x14 → ∀ x19 ∈ x8 x15, ∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ x21 + x22 = x15 ∧ x9 x19 x21 ∧ x9 x19 x22) := by
  intro x1 hx1
  intro hx2
  intro hx3
  intro hx4
  intro hxhyp
  by_cases h : x1 < (13 / 8 : ℝ)
  · exact h₁ x1 hx1 hx2 h hx4 hxhyp
  · exact h₂ x1 hx1 hx2 (le_of_not_gt h) hx3 hx4 hxhyp
