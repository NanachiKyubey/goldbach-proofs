import Mathlib

/-! Cut of `L-goldbach-cut-91bc15b62d7349cc9ea2a30e` by the support size.

child 1 zh: 小支撑 |A| ≤ M^(ε/3)：被积函数 ≤ ‖S‖^6 ≤ |A|^6，故只需 |A|^3·M^ε。
child 1 en: Small support |A| <= M^(ε/3): the integrand is at most ‖S‖^6 <= |A|^6, so |A|^3 * M^ε suffices.
child 2 zh: 大支撑 |A| > M^(ε/3)：真正的六阶/二阶矩估计。
child 2 en: Large support |A| > M^(ε/3): the genuine sixth-versus-second moment estimate.
-/

theorem Conjectures.Cuts.Cut7a3c1bc6c5854216dc4f5210
    (h1 : have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → (2 : ℕ) + (1 : ℕ) ≤ x7 → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, (↑x10.card : ℝ) ≤ (↑x7 : ℝ) ^ (x4 / (3 : ℝ)) → ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ))
    (h2 : have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → (2 : ℕ) + (1 : ℕ) ≤ x7 → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, (↑x7 : ℝ) ^ (x4 / (3 : ℝ)) < (↑x10.card : ℝ) → ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)) :
    (have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → (2 : ℕ) + (1 : ℕ) ≤ x7 → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)) := by
  dsimp only [] at h1 h2 ⊢
  intro x2 hdeg x4 hx4
  obtain ⟨C1, hC1, H1⟩ := h1 x2 hdeg x4 hx4
  obtain ⟨C2, hC2, H2⟩ := h2 x2 hdeg x4 hx4
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), ?_⟩
  intro x7 hx7 hx7' x10 hx10
  by_cases h : (↑x10.card : ℝ) ≤ (↑x7 : ℝ) ^ (x4 / (3 : ℝ))
  · have hh := H1 x7 hx7 hx7' x10 hx10 h
    have hle : C1 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)
        ≤ (max C1 C2) * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ) := by
      gcongr
      exact le_max_left _ _
    exact le_trans hh hle
  · push_neg at h
    have hh := H2 x7 hx7 hx7' x10 hx10 h
    have hle : C2 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)
        ≤ (max C1 C2) * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ) := by
      gcongr
      exact le_max_right _ _
    exact le_trans hh hle
