import Mathlib

-- Cut for L-no-three-in-line-cut-83794cee3aa050c8701aac91 (module Conjectures.Cuts.Cut1790704123cd3eb726e5a10f).
-- child 1 zh: 起点 x4 不超过 1000 的一侧。任意正常数参数下都存在更靠后的见证与所需结构；
--            这是有限段。
-- child 1 en: The side where the starting point x4 is at most 1000. For every positive constant
--            parameter a later witness exists with the required structure; this is the finite
--            range.
-- child 2 zh: 起点超过 1000 的一侧，同一常数参数下同样可解；无界渐近内容在这一支。
-- child 2 en: The side where x4 exceeds 1000, solvable for the same constant parameter; this
--            branch carries the unbounded asymptotic content.
-- The parent fixes the constant to 1 and splits on the starting point.

theorem Conjectures.Cuts.Cut1790704123cd3eb726e5a10f
    (h₁ : have x1 : ℕ → ℕ → ℕ → ℕ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (x4 - (2 : ℕ)) * (x3.choose x4 * (x1 - x3).choose (x2 - x4)); have x2 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x2 : Finset (ℕ × ℕ)) => {x3 ∈ (x2 ×ˢ x2) ×ˢ x2 | x3.1.1.1 < x3.1.2.1 ∧ x3.1.2.1 < x3.2.1 ∧ x3.1.1.2 ≠ x3.1.2.2 ∧ ((↑x3.1.2.1 : ℤ) - (↑x3.1.1.1 : ℤ)) * ((↑x3.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) = ((↑x3.1.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) * ((↑x3.2.1 : ℤ) - (↑x3.1.1.1 : ℤ))}; ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∀ (x4 : ℕ), x4 ≤ (1000 : ℕ) → ∃ (x5 : ℕ), x4 < x5 ∧ ∃ (x6 : Finset (ℕ × ℕ)) (x7 : ℕ), (∀ x8 ∈ x6, x8.1 < x5 ∧ x8.2 < x5) ∧ (3 : ℕ) ≤ x7 ∧ x7 < x6.card ∧ ((3 / 2 : ℝ) + x3) * (↑x5 : ℝ) * (↑(x6.card.choose x7) : ℝ) + (↑(∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.1 = x8}.card + ∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.2 = x8}.card + (x2 x6).card * (x6.card - (3 : ℕ)).choose (x7 - (3 : ℕ))) : ℝ) ≤ (↑x7 : ℝ) * (↑(x6.card.choose x7) : ℝ))
    (h₂ : have x1 : ℕ → ℕ → ℕ → ℕ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (x4 - (2 : ℕ)) * (x3.choose x4 * (x1 - x3).choose (x2 - x4)); have x2 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x2 : Finset (ℕ × ℕ)) => {x3 ∈ (x2 ×ˢ x2) ×ˢ x2 | x3.1.1.1 < x3.1.2.1 ∧ x3.1.2.1 < x3.2.1 ∧ x3.1.1.2 ≠ x3.1.2.2 ∧ ((↑x3.1.2.1 : ℤ) - (↑x3.1.1.1 : ℤ)) * ((↑x3.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) = ((↑x3.1.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) * ((↑x3.2.1 : ℤ) - (↑x3.1.1.1 : ℤ))}; ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∀ (x4 : ℕ), (1000 : ℕ) < x4 → ∃ (x5 : ℕ), x4 < x5 ∧ ∃ (x6 : Finset (ℕ × ℕ)) (x7 : ℕ), (∀ x8 ∈ x6, x8.1 < x5 ∧ x8.2 < x5) ∧ (3 : ℕ) ≤ x7 ∧ x7 < x6.card ∧ ((3 / 2 : ℝ) + x3) * (↑x5 : ℝ) * (↑(x6.card.choose x7) : ℝ) + (↑(∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.1 = x8}.card + ∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.2 = x8}.card + (x2 x6).card * (x6.card - (3 : ℕ)).choose (x7 - (3 : ℕ))) : ℝ) ≤ (↑x7 : ℝ) * (↑(x6.card.choose x7) : ℝ)) :
    have x1 : ℕ → ℕ → ℕ → ℕ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (x4 - (2 : ℕ)) * (x3.choose x4 * (x1 - x3).choose (x2 - x4)); have x2 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x2 : Finset (ℕ × ℕ)) => {x3 ∈ (x2 ×ˢ x2) ×ˢ x2 | x3.1.1.1 < x3.1.2.1 ∧ x3.1.2.1 < x3.2.1 ∧ x3.1.1.2 ≠ x3.1.2.2 ∧ ((↑x3.1.2.1 : ℤ) - (↑x3.1.1.1 : ℤ)) * ((↑x3.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) = ((↑x3.1.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) * ((↑x3.2.1 : ℤ) - (↑x3.1.1.1 : ℤ))}; ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ), ∃ (x5 : ℕ), x4 < x5 ∧ ∃ (x6 : Finset (ℕ × ℕ)) (x7 : ℕ), (∀ x8 ∈ x6, x8.1 < x5 ∧ x8.2 < x5) ∧ (3 : ℕ) ≤ x7 ∧ x7 < x6.card ∧ ((3 / 2 : ℝ) + x3) * (↑x5 : ℝ) * (↑(x6.card.choose x7) : ℝ) + (↑(∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.1 = x8}.card + ∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.2 = x8}.card + (x2 x6).card * (x6.card - (3 : ℕ)).choose (x7 - (3 : ℕ))) : ℝ) ≤ (↑x7 : ℝ) * (↑(x6.card.choose x7) : ℝ) := by
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro x4
  by_cases h : x4 ≤ (1000 : ℕ)
  · exact h₁ (1 : ℝ) (by norm_num) x4 h
  · exact h₂ (1 : ℝ) (by norm_num) x4 (not_le.mp h)
