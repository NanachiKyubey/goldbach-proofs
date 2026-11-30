import Mathlib

-- child 1 zh: ψ 单侧误差在 (10^15, 10^17] 上不超过 0.94√x。
-- child 1 en: On (10^15, 10^17] the one-sided psi error stays at most 0.94 sqrt(x).
-- child 2 zh: ψ 单侧误差在 (10^17, 10^19] 上不超过 0.94√x。
-- child 2 en: On (10^17, 10^19] the same one-sided bound holds.
theorem Conjectures.Cuts.Cut237b4653ce15d39a3899480a
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (17 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (lt_of_not_ge hcut) hx'
