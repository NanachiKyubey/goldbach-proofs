import Mathlib

-- child 1 zh: 下段 x1 不超过四分之五。
-- child 1 en: Lower segment up to five quarters.
-- child 2 zh: 上段 x1 超过四分之五。
-- child 2 en: Upper segment above five quarters.

theorem Conjectures.Cuts.Cutab667b3a33ada9023fbb0fd0
    (hA : ∀ (x1 : ℝ),   (1 : ℝ) < x1 →     x1 < (3 / 2 : ℝ) →       Irrational x1 → x1 ≤ (5 / 4 : ℝ) →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21)
    (hB : ∀ (x1 : ℝ),   (1 : ℝ) < x1 →     x1 < (3 / 2 : ℝ) →       Irrational x1 → (5 / 4 : ℝ) < x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21) :
    (∀ (x1 : ℝ),   (1 : ℝ) < x1 →     x1 < (3 / 2 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21) := by
  intro x1 h1 h2 h3 h4
  by_cases h : x1 ≤ (5 / 4 : ℝ)
  · exact hA x1 h1 h2 h3 h h4
  · exact hB x1 h1 h2 h3 (not_le.mp h) h4
