import Conjectures.Cuts.Task7297637066adea8289a754b2
import Conjectures.Cuts.Taskf4668fac2076ce0c1029ce04

theorem Conjectures.Cuts.Taska93f61f6c3eb4d1d76468480 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 hlo hhi
  by_cases hmid : x1 ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact (abs_le.mp (Conjectures.Cuts.Task7297637066adea8289a754b2 x1 hlo hmid)).2
  · exact (Conjectures.Cuts.Taskf4668fac2076ce0c1029ce04 x1 (lt_of_not_ge hmid) hhi).1
