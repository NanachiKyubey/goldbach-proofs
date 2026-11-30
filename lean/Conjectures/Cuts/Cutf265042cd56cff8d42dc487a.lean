import Mathlib

/-!
# Cut of `L-goldbach-cut-8ee887b3d92e71b72a9fbd09`

The frozen child is the one-sided lower bound
`x1 - Chebyshev.psi x1 ≤ 0.94√x1` on `[10^10, 10^12]`.
We isolate the elementary sign condition `0 ≤ x1` and then prove the bound under that
condition.
-/

-- child 1 zh: 在 [10^10, 10^12] 上，x1 非负。
-- child 1 en: On [10^10, 10^12], x1 is nonnegative.
-- child 2 zh: 在 [10^10, 10^12] 上，若 x1 非负，则 x1 − ψ(x1) ≤ 0.94√x1。
-- child 2 en: On [10^10, 10^12], if x1 is nonnegative then x1 - psi(x1) <= 0.94 sqrt(x1).

theorem Conjectures.Cuts.Cutf265042cd56cff8d42dc487a
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      (0 : ℝ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      (0 : ℝ) ≤ x1 → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      x1 - Chebyshev.psi x1 ≤ 0.94 * √x1 := by
  intro x1 hxlo hxhi
  exact h₂ x1 hxlo hxhi (h₁ x1 hxlo hxhi)
