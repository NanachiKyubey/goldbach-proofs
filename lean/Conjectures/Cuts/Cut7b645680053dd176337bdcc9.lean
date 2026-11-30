import Mathlib

-- Halving the tail x8 > 10^12 of the cubic-polynomial exceptional-count estimate at 10^14.
-- Each half carries its own witness x7; the parent takes the larger of the two witnesses, which
-- is legitimate because the right-hand side is monotone in x7 and x8 rpow is nonnegative.
-- Source: frozen statement of L-goldbach-cut-b1c9f20984505ab9d6f41ad1.
-- child 1 zh: 10^12 < x8 <= 10^14 段上三次多项式例外计数的同阶估计。
-- child 1 en: Same-order exceptional count on 10^12 < x8 <= 10^14 for cubic polynomials.
-- child 2 zh: x8 >= 10^14 段上的同阶估计。
-- child 2 en: Same-order exceptional count on x8 >= 10^14 for cubic polynomials.

theorem Conjectures.Cuts.Cut7b645680053dd176337bdcc9
    (h₁ : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (3 / 8 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (10 : ℕ) ^ (12 : ℕ) < x8 → x8 ≤ (10 : ℕ) ^ (14 : ℕ) →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)))
    (h₂ : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (3 / 8 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (10 : ℕ) ^ (14 : ℕ) ≤ x8 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4))) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (3 / 8 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (10 : ℕ) ^ (12 : ℕ) < x8 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     (↑{x11 : ℕ | x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ x10 x11}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4)) := by
  intro x1 hdeg hlc x4 hx4 hx4b
  obtain ⟨w1, hw1pos, hw1⟩ := h₁ x1 hdeg hlc x4 hx4 hx4b
  obtain ⟨w2, hw2pos, hw2⟩ := h₂ x1 hdeg hlc x4 hx4 hx4b
  refine ⟨max w1 w2, lt_of_lt_of_le hw1pos (le_max_left w1 w2), ?_⟩
  intro x8 hx8
  have hnonneg : (0 : ℝ) ≤ (x8 : ℝ) ^ ((5 / 8 : ℝ) + x4) := Real.rpow_nonneg (Nat.cast_nonneg x8) _
  by_cases h : x8 ≤ (10 : ℕ) ^ (14 : ℕ)
  · exact le_trans (hw1 x8 hx8 h) (mul_le_mul_of_nonneg_right (le_max_left w1 w2) hnonneg)
  · exact le_trans (hw2 x8 (le_of_lt (not_le.mp h))) (mul_le_mul_of_nonneg_right (le_max_right w1 w2) hnonneg)
