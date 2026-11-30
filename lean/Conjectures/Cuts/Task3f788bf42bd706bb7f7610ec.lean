import Mathlib

/-- Premise 1/2 of a cut of L-goldbach-cut-0b02ca3700e31d4afbb81558. -/
theorem Conjectures.Cuts.Task3f788bf42bd706bb7f7610ec :
    ∀ (x1 : ℕ → ℝ) (x2 : ℝ → ℂ) (x3 : ℕ → ℝ → ℂ) (x4 : ℕ → ℕ → ℝ → ℂ) (x5 : ℕ → ℕ → Set ℝ) (x6 x7 : ℕ → Set ℝ) (x8 : Set ℝ → ℕ → ℕ → ℂ) (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → x12 < (2 : ℕ) * x11 → Even x12 → -(x9 * ↑x12) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 _
  refine ⟨0, ?_⟩
  intro x12 _ hlt _
  omega
