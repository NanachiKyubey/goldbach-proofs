import Mathlib

-- child 1 zh: 只对指数参数 x4 不超过 1 的情形证明同样的计数上界。
-- child 1 en: The same counting bound, restricted to exponent parameter x4 at most 1.
-- child 2 zh: 只对指数参数 x4 大于 1 的情形证明同样的计数上界。
-- child 2 en: The same counting bound, restricted to exponent parameter x4 greater than 1.

theorem Conjectures.Cuts.Cut378f28584ba1bea3589bdaa0
  (h₁ : by
    classical
    exact ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 → x4 ≤ (1 : ℝ) →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   (1000 : ℕ) < x7 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     ∀ [x11 : DecidablePred x10], (↑(Finset.filter x10 (Finset.Icc (1 : ℕ) x7)).card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ ((5 / 8 : ℝ) + x4))
  (h₂ : by
    classical
    exact ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 → (1 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   (1000 : ℕ) < x7 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     ∀ [x11 : DecidablePred x10], (↑(Finset.filter x10 (Finset.Icc (1 : ℕ) x7)).card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ ((5 / 8 : ℝ) + x4)) :
  (by
    classical
    exact ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   (1000 : ℕ) < x7 →                     have x10 : ℕ → Prop := fun (x10 : ℕ) =>                       have x11 : ℤ := (2 : ℤ) * Polynomial.eval (↑x10 : ℤ) x1;                       ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ (↑x12 : ℤ) + (↑x13 : ℤ) = x11 ∧ |(↑x12 : ℤ) - (↑x13 : ℤ)| ^ (3 : ℕ) ≤ x11 ^ (2 : ℕ);                     ∀ [x11 : DecidablePred x10], (↑(Finset.filter x10 (Finset.Icc (1 : ℕ) x7)).card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ ((5 / 8 : ℝ) + x4)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x1 hdeg hlc x4 hx4
  by_cases h : x4 ≤ 1
  · exact h₁ x1 hdeg hlc x4 hx4 h
  · exact h₂ x1 hdeg hlc x4 hx4 (by linarith)
