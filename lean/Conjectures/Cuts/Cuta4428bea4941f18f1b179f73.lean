import Mathlib

/-!
# Cut of `L-goldbach-cut-618043cbdda5c1b23cb67848`

The frozen statement asks: for every badly approximable irrational `x1` in the interval from 1 to 2,
there is a constant and a threshold beyond which the even targets outside a square-root sized
exceptional set split into two primes, at the phases the arc geometry of `x1` prescribes.

The parameter interval is split in half.  Every `x1` lies in one of the two halves, and each `x1`
keeps its own witness inside the statement, so an estimate for the lower half together with an
estimate for the upper half covers the whole interval.

* `h₁` (lower half): the bound for every such `x1` below 3/2.
* `h₂` (upper half): the same for every such `x1` from 3/2 on.

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is a case split on `x1 < 3/2`.
-/

-- child 1 zh: 对每个位于 1 与 3/2 之间的无理数 x1，存在例外集与阈值，使其余偶数靶点按 x1 的相位可拆为两个素数。
-- child 1 en: For every badly approximable irrational x1 between 1 and 3/2 there is an exceptional set and a threshold beyond which the remaining even targets split into two primes at the phases prescribed by x1.
-- child 2 zh: 同一下界对位于 3/2 与 2 之间的无理数 x1 成立。
-- child 2 en: The same bound holds for every badly approximable irrational x1 between 3/2 and 2.

theorem Conjectures.Cuts.Cuta4428bea4941f18f1b179f73
    (h₁ : ∀ (x1 : ℝ),   (1 : ℝ) < x1 →     x1 < (3 / 2 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21)
    (h₂ : ∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (3 / 2 : ℝ) ≤ x1 → x1 < (2 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21) :
    (∀ (x1 : ℝ),   (1 : ℝ) < x1 →     x1 < (2 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21) := by
  intro x1 hx1
  intro hxlt2
  intro hxirr
  intro hhyp
  by_cases h : x1 < (3 / 2 : ℝ)
  · exact h₁ x1 hx1 h hxirr hhyp
  · exact h₂ x1 hx1 (le_of_not_gt h) hxlt2 hxirr hhyp
