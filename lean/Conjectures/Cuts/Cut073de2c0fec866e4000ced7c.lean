import Mathlib

/-!
Cut of `L-goldbach-cut-8a0bbbc3f8f71d343d073b03` into three subranges.

child 1 zh: psi 误差在 [10^10, 10^12] 上不超过 0.94 倍的平方根。
child 1 en: The psi error is at most 0.94 sqrt x on [10^10, 10^12].
child 2 zh: psi 误差在 [10^12, 10^14] 上不超过 0.94 倍的平方根。
child 2 en: The psi error is at most 0.94 sqrt x on [10^12, 10^14].
child 3 zh: psi 误差在 [10^14, 10^15] 上不超过 0.94 倍的平方根。
child 3 en: The psi error is at most 0.94 sqrt x on [10^14, 10^15].
-/

theorem Conjectures.Cuts.Cut073de2c0fec866e4000ced7c
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₃ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx10 hx15
  by_cases h12 : x ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact h₁ x hx10 h12
  · have hx12 : (10 : ℝ) ^ (12 : ℕ) ≤ x := le_of_lt (lt_of_not_ge h12)
    by_cases h14 : x ≤ (10 : ℝ) ^ (14 : ℕ)
    · exact h₂ x hx12 h14
    · have hx14 : (10 : ℝ) ^ (14 : ℕ) ≤ x := le_of_lt (lt_of_not_ge h14)
      exact h₃ x hx14 hx15
