import Mathlib

/-!
# Cut of `L-goldbach-cut-b8a8850df22ecf689ecca274`

The frozen statement quantifies the outer parameter over a bounded interval, so the
interval is split in half: the lower half and the upper half cover it.  The witnesses stay inside
the statement, so each half keeps its own choice of parameters and the two premises do not mention
each other.

* `h₁` (the lower half: 1 ≤ x1 < 5 / 4)
* `h₂` (the upper half: 5 / 4 ≤ x1 < 3 / 2)

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is a case split on `x1 < 5 / 4`.
-/

-- child 1 zh: 区间下半段：1 ≤ x1 < 5 / 4 的情形。
-- child 1 en: the lower half: 1 ≤ x1 < 5 / 4
-- child 2 zh: 区间上半段：5 / 4 ≤ x1 < 3 / 2 的情形。
-- child 2 en: the upper half: 5 / 4 ≤ x1 < 3 / 2

theorem Conjectures.Cuts.Cut024c6a8d5a698d14b77e3d9c
    (h₁ : ∀ (x1 : ℝ),   (1 : ℝ) < x1 →     x1 < (5 / 4 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21)
    (h₂ : ∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (5 / 4 : ℝ) ≤ x1 → x1 < (3 / 2 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21) :
    (∀ (x1 : ℝ),   (1 : ℝ) < x1 →     x1 < (3 / 2 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21) := by
  intro x1 hx1
  intro hx2
  intro hx3
  intro hxhyp
  by_cases h : x1 < (5 / 4 : ℝ)
  · exact h₁ x1 hx1 h hx3 hxhyp
  · exact h₂ x1 hx1 (le_of_not_gt h) hx2 hx3 hxhyp
