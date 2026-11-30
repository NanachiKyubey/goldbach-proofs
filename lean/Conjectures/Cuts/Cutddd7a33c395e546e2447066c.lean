import Mathlib

-- child 1 zh: 在 10^10 <= x <= 10^12 上证明 Chebyshev psi 误差的单侧上界：psi(x) - x <= 0.94 * sqrt(x)。
-- child 1 en: Prove the one-sided upper bound Chebyshev.psi x - x <= 0.94 * sqrt x for 10^10 <= x <= 10^12.
-- child 2 zh: 在 10^10 <= x <= 10^12 上证明 Chebyshev psi 误差的单侧下界：x - psi(x) <= 0.94 * sqrt(x)。
-- child 2 en: Prove the one-sided lower bound x - Chebyshev.psi x <= 0.94 * sqrt x for 10^10 <= x <= 10^12.

theorem Conjectures.Cuts.Cutddd7a33c395e546e2447066c
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx1 hx2
  rw [abs_sub_le_iff]
  exact ⟨h₁ x1 hx1 hx2, h₂ x1 hx1 hx2⟩
