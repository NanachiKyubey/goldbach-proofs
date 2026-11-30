import Mathlib

-- child 1 zh: 在低段 10^10 ≤ x ≤ 10^11 上，psi 误差界与非负性同时成立。
-- child 1 en: On the low segment 10^10 ≤ x ≤ 10^11, both the psi error bound and nonnegativity hold.
-- child 2 zh: 在高段 10^11 < x ≤ 10^12 上，psi 误差界与非负性同时成立。
-- child 2 en: On the high segment 10^11 < x ≤ 10^12, both the psi error bound and nonnegativity hold.

theorem Conjectures.Cuts.Cut0521dad7ffb2872eb8cff194
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 h10 h15 h12
  by_cases h : x1 ≤ (10 : ℝ) ^ (11 : ℕ)
  · exact h₁ x1 h10 h
  · rw [not_le] at h
    exact h₂ x1 h h12
