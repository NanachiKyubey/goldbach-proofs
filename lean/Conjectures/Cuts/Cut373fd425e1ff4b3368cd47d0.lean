import Mathlib

/-!
child 1 zh: 低段前半 [10^10, 10^12]：该闭区间上的 psi 误差仍不超过 0.94 sqrt(x)。
child 1 en: First half of the band, the closed range from 10 to the tenth up to 10 to the twelfth: the psi error stays at most 0.94 times the square root of x.
child 2 zh: 低段后半 (10^12, 10^14]：同一误差界在该开下界闭上界的区间上成立。
child 2 en: Second half of the band, the interval with open lower end 10 to the twelfth and closed upper end 10 to the fourteenth: the same error bound holds.
-/

theorem Conjectures.Cuts.Cut373fd425e1ff4b3368cd47d0
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (lt_of_not_ge hcut) hx'
