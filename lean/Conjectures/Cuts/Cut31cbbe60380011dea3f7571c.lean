import Mathlib

-- child 1 zh: 同一结论，仅限参数 x4 ≤ (1 : ℝ) 的分支。
-- child 1 en: The same bound restricted to the branch x4 <= (1 : ℝ).
-- child 2 zh: 同一结论，仅限参数 (1 : ℝ) x4 的分支。
-- child 2 en: The same bound restricted to the branch (1 : ℝ) x4.

theorem Conjectures.Cuts.Cut31cbbe60380011dea3f7571c
    (h₁ : have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (1 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x9 x11‖ ^ (6 : ℕ) - ↑x9.card ^ (2 : ℕ) * ‖x1 x2 x9 x11‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ))
    (h₂ : have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → (1 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x9 x11‖ ^ (6 : ℕ) - ↑x9.card ^ (2 : ℕ) * ‖x1 x2 x9 x11‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ)) :
    (have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x9 x11‖ ^ (6 : ℕ) - ↑x9.card ^ (2 : ℕ) * ‖x1 x2 x9 x11‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ)) := by
  dsimp only
  dsimp only at h₁ h₂
  intro x2 hdeg x4 hx
  by_cases h : x4 ≤ (1 : ℝ)
  · exact h₁ x2 hdeg x4 hx h
  · exact h₂ x2 hdeg x4 hx (not_le.mp h)
