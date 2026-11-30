import Mathlib

-- child 1 zh: 只对能被 4 整除的偶数长度 x7 证明同样的积分上界。
-- child 1 en: The same integral upper bound, restricted to even lengths x7 divisible by 4.
-- child 2 zh: 只对不能被 4 整除的偶数长度 x7 证明同样的积分上界。
-- child 2 en: The same integral upper bound, restricted to even lengths x7 not divisible by 4.

theorem Conjectures.Cuts.Cutc5a63068c4d3f0ca4acea40b
  (h₁ : by
    classical
    exact have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % (2 : ℕ) = (0 : ℕ) → x7 % (4 : ℕ) = (0 : ℕ) → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ))
  (h₂ : by
    classical
    exact have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % (2 : ℕ) = (0 : ℕ) → ¬ (x7 % (4 : ℕ) = (0 : ℕ)) → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)) :
  (by
    classical
    exact have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % (2 : ℕ) = (0 : ℕ) → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x2 hdeg x4 hx4
  obtain ⟨C₁, hC₁, h₁'⟩ := h₁ x2 hdeg x4 hx4
  obtain ⟨C₂, hC₂, h₂'⟩ := h₂ x2 hdeg x4 hx4
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro x7 h7 h7e x10 hx10
  have ha : (0 : ℝ) ≤ (↑x7 : ℝ) ^ x4 := by positivity
  have hc : (0 : ℝ) ≤ (↑x10.card : ℝ) ^ (3 : ℕ) := by positivity
  by_cases h : x7 % (4 : ℕ) = (0 : ℕ)
  · exact le_trans (h₁' x7 h7 h7e h x10 hx10) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) ha) hc)
  · exact le_trans (h₂' x7 h7 h7e h x10 hx10) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) ha) hc)
