import Mathlib

-- Split the exponent threshold: eps >= 3 is handled by the trivial bound
-- (collision count <= |A|^6 <= N^3|A|^3), while 0 < eps < 3 needs Weyl differencing.
theorem Conjectures.Cuts.Cut59dcfa7b287c589273d3c986
    (h₁ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 → (3 : ℝ) ≤ x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x12 ∈ x11 | x10 x12.1 = x10 x12.2 ∧ (∀ (x13 x14 : Fin (3 : ℕ)), x12.1 x13 ≠ x12.2 x14) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 → x3 < (3 : ℝ) →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x12 ∈ x11 | x10 x12.1 = x10 x12.2 ∧ (∀ (x13 x14 : Fin (3 : ℕ)), x12.1 x13 ≠ x12.2 x14) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) :
    ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x12 ∈ x11 | x10 x12.1 = x10 x12.2 ∧ (∀ (x13 x14 : Fin (3 : ℕ)), x12.1 x13 ≠ x12.2 x14) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ) := by
  intro x1 hdeg x3 hx3
  by_cases h : (3 : ℝ) ≤ x3
  · exact h₁ x1 hdeg x3 hx3 h
  · push_neg at h
    exact h₂ x1 hdeg x3 hx3 h
