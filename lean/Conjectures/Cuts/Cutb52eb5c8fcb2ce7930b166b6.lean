import Mathlib

-- child 1 zh: 只对指数参数 x4 不超过 1 的情形证明同样的积分上界。
-- child 1 en: The same integral upper bound, restricted to exponent parameter x4 at most 1.
-- child 2 zh: 只对指数参数 x4 大于 1 的情形证明同样的积分上界。
-- child 2 en: The same integral upper bound, restricted to exponent parameter x4 greater than 1.

theorem Conjectures.Cuts.Cutb52eb5c8fcb2ce7930b166b6
  (h₁ : by
    classical
    exact have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % (2 : ℕ) = (0 : ℕ) → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ))
  (h₂ : by
    classical
    exact have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → (1 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % (2 : ℕ) = (0 : ℕ) → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)) :
  (by
    classical
    exact have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % (2 : ℕ) = (0 : ℕ) → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x2 hdeg x4 hx4
  by_cases h : x4 ≤ 1
  · exact h₁ x2 hdeg x4 hx4 h
  · exact h₂ x2 hdeg x4 hx4 (by linarith)
