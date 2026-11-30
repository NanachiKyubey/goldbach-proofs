import Mathlib

theorem Conjectures.Cuts.Cutae837e0af3d96b8a4f9d6617
    (upperFirst : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 →
      x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (upperSecond : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 →
      x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (lower : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 →
      x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x hxlo hxhi
  apply abs_le.mpr
  constructor
  · have endpoints : (10 : ℕ) ^ (14 : ℕ) ≤ (10 : ℕ) ^ (15 : ℕ) := by decide
    have hx14 : (10 : ℝ) ^ (14 : ℕ) ≤ x :=
      (by exact_mod_cast endpoints : (10 : ℝ) ^ (14 : ℕ) ≤ (10 : ℝ) ^ (15 : ℕ)).trans hxlo
    have hlower := lower x hx14 hxhi
    linarith
  · by_cases hx : x ≤ (10 : ℝ) ^ (17 : ℕ)
    · exact upperFirst x hxlo hx
    · exact upperSecond x (le_of_lt (lt_of_not_ge hx)) hxhi
