import Mathlib

-- child 1 zh: 同一命题，但变量 x6 限制为偶数。
-- child 1 en: The same proposition with the variable x6 restricted to even values.
-- child 2 zh: 同一命题，但变量 x6 限制为奇数。
-- child 2 en: The same proposition with the variable x6 restricted to odd values.
-- child 3 zh: 廉价的实指对数比较：exp 100 小于 x 蕴含 100 小于 log x。
-- child 3 en: A cheap real exponential-versus-logarithm comparison.
-- child 4 zh: 素数倒数和随求和上界单调。
-- child 4 en: Monotonicity of the reciprocal-prime sum in the summation bound.

theorem Conjectures.Cuts.Cutb0863664b9704b01cfaa3707
    (h₁ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 → Even x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12);                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x13 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2};                   ↑{x14 ∈ x13 | ¬∃ (x15 : Fin (3 : ℕ)) (x16 : Fin (3 : ℕ)), x14.1 x15 = x14.2 x16}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 → Odd x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12);                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x13 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2};                   ↑{x14 ∈ x13 | ¬∃ (x15 : Fin (3 : ℕ)) (x16 : Fin (3 : ℕ)), x14.1 x15 = x14.2 x16}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ))
    (h₃ : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (100 : ℝ) < Real.log x1)
    (h₄ : ∀ (x1 : ℝ), (1 : ℝ) ≤ x1 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / ↑x3 ≤ ∑ x3 ∈ Finset.range (⌊x1⌋₊ + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12);                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x13 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2};                   ↑{x14 ∈ x13 | ¬∃ (x15 : Fin (3 : ℕ)) (x16 : Fin (3 : ℕ)), x14.1 x15 = x14.2 x16}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  intro x1 hdeg x3 hx3
  obtain ⟨x5a, h5a, ha⟩ := h₁ x1 hdeg x3 hx3
  obtain ⟨x5b, h5b, hb⟩ := h₂ x1 hdeg x3 hx3
  refine ⟨max x5a x5b, lt_of_lt_of_le h5a (le_max_left _ _), ?_⟩
  intro x6 hx6 x8 hx8
  have hna : (0 : ℝ) ≤ (↑x6 : ℝ) ^ x3 := Real.rpow_nonneg (Nat.cast_nonneg x6) x3
  have hcb : (0 : ℝ) ≤ (↑x8.card : ℝ) ^ (3 : ℕ) := pow_nonneg (Nat.cast_nonneg x8.card) 3
  by_cases he : Even x6
  · refine le_trans (ha x6 hx6 he x8 hx8) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hna) hcb
  · refine le_trans (hb x6 hx6 (Nat.not_even_iff_odd.mp he) x8 hx8) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hna) hcb
