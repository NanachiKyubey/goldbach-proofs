import Mathlib

-- child 1 zh: 在区间 (10^12, 10^14] 上，素数加权和满足上界 psi(x) <= x + 0.94*sqrt(x)。
-- child 1 en: On the interval (10^12, 10^14], the weighted prime sum satisfies the upper bound psi(x) <= x + 0.94*sqrt(x).
-- child 2 zh: 在区间 (10^12, 10^14] 上，素数加权和满足下界 x - 0.94*sqrt(x) <= psi(x)。
-- child 2 en: On the interval (10^12, 10^14], the weighted prime sum satisfies the lower bound x - 0.94*sqrt(x) <= psi(x).

theorem Conjectures.Cuts.Cut19385a72bc2f6987ab22c339
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      Chebyshev.psi x1 ≤ x1 + 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      x1 - 0.94 * √x1 ≤ Chebyshev.psi x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hlo hhi
  have p1 := h₁ x hlo hhi
  have p2 := h₂ x hlo hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩
