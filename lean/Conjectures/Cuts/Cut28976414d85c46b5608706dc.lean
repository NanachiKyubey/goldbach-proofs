import Mathlib

/-!
# Cut of `L-goldbach-cut-22aed19b8753c4a56f8383c6`

The frozen child is the psi upper bound and the sign condition `0 ≤ x` on
`(10^8, 5 * 10^8]`.  We isolate the sign condition and then prove the conjunction
under that condition.
-/

-- child 1 zh: 在 (10^8, 5·10^8] 上，x1 非负。
-- child 1 en: On (10^8, 5 * 10^8], x1 is nonnegative.
-- child 2 zh: 在 (10^8, 5·10^8] 上，若 x1 非负，则 ψ(x1) − x1 ≤ 0.94√x1 且 x1 非负。
-- child 2 en: On (10^8, 5 * 10^8], if x1 is nonnegative then psi(x1) - x1 <= 0.94 sqrt(x1) and x1 is nonnegative.

theorem Conjectures.Cuts.Cut28976414d85c46b5608706dc
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) →
      (0 : ℝ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) →
      (0 : ℝ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x1 hxlo hxhi
  exact h₂ x1 hxlo hxhi (h₁ x1 hxlo hxhi)
