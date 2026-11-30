import Mathlib

-- Cut for L-no-three-in-line-cut-40c8af1a1302be5846d0f218 (module Conjectures.Cuts.Cutc12fccafe71c8dad25a9cb84).
-- child 1 zh: 起点 x6 不超过 1000 的一侧。任意正的常数参数下都能找到更靠后的见证，
--            并配一个满足三列约束的点集；这是有限段。
-- child 1 en: The side where the starting point x6 is at most 1000. For every positive constant
--            parameter a later witness exists together with a point set meeting the three-column
--            constraints; this is the finite range.
-- child 2 zh: 起点超过 1000 的一侧，同一常数参数下同样可解；无界的渐近内容在这一支。
-- child 2 en: The side where x6 exceeds 1000, solvable for the same constant parameter; the
--            unbounded asymptotic content sits here.
-- The parent fixes the constant to 1 and splits on the starting point.

theorem Conjectures.Cuts.Cutc12fccafe71c8dad25a9cb84
    (h₁ : have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x6 : ℕ), x6 ≤ (1000 : ℕ) → ∃ (x7 : ℕ), x6 < x7 ∧ ∃ (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) ∧ (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ)) ∧ ↑(∑ x9 ∈ x4 x8 with ¬(x9.1.1.1 = x9.1.2.1 ∧ x9.1.2.1 = x9.2.1), x2 x7 x9.1.1 x9.1.2 x9.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x7 * ↑x7)
    (h₂ : have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x6 : ℕ), (1000 : ℕ) < x6 → ∃ (x7 : ℕ), x6 < x7 ∧ ∃ (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) ∧ (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ)) ∧ ↑(∑ x9 ∈ x4 x8 with ¬(x9.1.1.1 = x9.1.2.1 ∧ x9.1.2.1 = x9.2.1), x2 x7 x9.1.1 x9.1.2 x9.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x7 * ↑x7) :
    have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ ∃ (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) ∧ (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ)) ∧ ↑(∑ x9 ∈ x4 x8 with ¬(x9.1.1.1 = x9.1.2.1 ∧ x9.1.2.1 = x9.2.1), x2 x7 x9.1.1 x9.1.2 x9.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x7 * ↑x7 := by
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro x6
  by_cases h : x6 ≤ (1000 : ℕ)
  · exact h₁ (1 : ℝ) (by norm_num) x6 h
  · exact h₂ (1 : ℝ) (by norm_num) x6 (not_le.mp h)
