import Conjectures.Cuts.Taskf3745562e4d34741ef45b5dd

theorem Conjectures.Cuts.Taskfd035af74f496f02d2090025 : (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x hxLt _ hxUpper
  have hb := Conjectures.Cuts.Taskf3745562e4d34741ef45b5dd x hxLt.le hxUpper
  exact ⟨(le_abs_self _).trans hb, le_trans (by positivity) hxLt.le⟩
