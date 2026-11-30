import Mathlib

/- child 1 zh: 在 10^10 到 10^11 的区间上的同一估计 -/
/- child 1 en: the same estimate restricted to the lower half interval -/
/- child 2 zh: 在 10^11 到 10^12 的区间上的同一估计 -/
/- child 2 en: the same estimate restricted to the upper half interval -/

theorem Conjectures.Cuts.Cutc9507897d73daa70c457327d (h₁ : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)) (h₂ : (∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)) : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 hlo hhi
  by_cases h : x1 ≤ (10 : ℝ) ^ (11 : ℕ)
  · exact h₁ x1 hlo h
  · exact h₂ x1 (le_of_lt (not_le.mp h)) hhi
