import Mathlib.Analysis.SpecialFunctions.Log.Basic

theorem Conjectures.Cuts.Task719c03436d3fb1b33ac9e561 : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         x1 * x5 ≤ (2 : ℝ) * x1 * x5) := by
  intro a ha x _
  dsimp only
  have hL : 0 ≤ Real.log x ^ 2 := sq_nonneg _
  nlinarith
