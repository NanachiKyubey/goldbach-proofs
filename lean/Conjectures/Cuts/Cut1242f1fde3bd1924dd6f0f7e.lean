import Mathlib

-- child 1 zh: 对所有四次整系数多项式和任意指标子集，证明八阶矩至多 C M^ε |A|⁴；C 仅依赖多项式和 ε。
-- child 1 en: Bound the eighth moment by C M^epsilon times the fourth power of support size for every degree-four integer polynomial and arbitrary support; C depends only on the polynomial and epsilon.
-- child 2 zh: 对所有五次及以上整系数多项式和任意指标子集，证明八阶矩至多 C M^ε |A|⁴；C 仅依赖多项式和 ε。
-- child 2 en: Bound the eighth moment by C M^epsilon times the fourth power of support size for every integer polynomial of degree at least five and arbitrary support; C depends only on the polynomial and epsilon.

theorem Conjectures.Cuts.Cut1242f1fde3bd1924dd6f0f7e
    (hquartic : ∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ x9, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x12) x1) * ↑x11);                     ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x11 x12‖ ^ (8 : ℕ) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (4 : ℕ))
    (hhigher : ∀ (x1 : Polynomial ℤ),   (5 : ℕ) ≤ x1.natDegree →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ x9, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x12) x1) * ↑x11);                     ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x11 x12‖ ^ (8 : ℕ) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (4 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ x9, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x12) x1) * ↑x11);                     ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x11 x12‖ ^ (8 : ℕ) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (4 : ℕ)) := by
  intro P hthree hnotthree
  by_cases hfour : P.natDegree = 4
  · exact hquartic P hfour
  · exact hhigher P (by omega)
