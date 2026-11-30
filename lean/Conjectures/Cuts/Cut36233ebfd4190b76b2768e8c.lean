import Mathlib

-- child 1 zh: 中等支撑段 |S| ≤ N^(ε/2) 上，大支撑碰撞界成立。
-- child 1 en: On the moderate-support range |S| <= N^(eps/2) the large-support collision bound holds.
-- child 2 zh: 超大支撑段 |S| > N^(ε/2) 上，同一碰撞界成立。
-- child 2 en: On the very-large-support range |S| > N^(eps/2) the same bound holds.
theorem Conjectures.Cuts.Cut36233ebfd4190b76b2768e8c
    (h₁ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     (↑x7 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x9.card : ℝ) → (↑x9.card : ℝ) ≤ (↑x7 : ℝ) ^ (x4 / (2 : ℝ)) →                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x9;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14) : ℤ) x1;                       (↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ (⇑x15 : Fin (3 : ℕ) → Fin (3 : ℕ))}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     (↑x7 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x9.card : ℝ) → ¬ (↑x9.card : ℝ) ≤ (↑x7 : ℝ) ^ (x4 / (2 : ℝ)) →                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x9;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14) : ℤ) x1;                       (↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ (⇑x15 : Fin (3 : ℕ) → Fin (3 : ℕ))}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ))
    : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     (↑x7 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x9.card : ℝ) →                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x9;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14) : ℤ) x1;                       (↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ (⇑x15 : Fin (3 : ℕ) → Fin (3 : ℕ))}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ)) := by
  intro x1 hdeg hne x4 hx4
  obtain ⟨C₁, hC₁, h₁'⟩ := h₁ x1 hdeg hne x4 hx4
  obtain ⟨C₂, hC₂, h₂'⟩ := h₂ x1 hdeg hne x4 hx4
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro x7 h7 x9 hx9 hbig
  by_cases hcut : (↑x9.card : ℝ) ≤ (↑x7 : ℝ) ^ (x4 / (2 : ℝ))
  · have hA := h₁' x7 h7 x9 hx9 hbig hcut
    dsimp only at hA ⊢
    refine le_trans hA ?_
    have hstep : C₁ * (↑x7 : ℝ) ^ x4 ≤ max C₁ C₂ * (↑x7 : ℝ) ^ x4 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact mul_le_mul_of_nonneg_right hstep (by positivity)
  · have hB := h₂' x7 h7 x9 hx9 hbig hcut
    dsimp only at hB ⊢
    refine le_trans hB ?_
    have hstep : C₂ * (↑x7 : ℝ) ^ x4 ≤ max C₁ C₂ * (↑x7 : ℝ) ^ x4 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact mul_le_mul_of_nonneg_right hstep (by positivity)
