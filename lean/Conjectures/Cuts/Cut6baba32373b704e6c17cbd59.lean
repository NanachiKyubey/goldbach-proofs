import Mathlib

-- child 1 zh: 在十分之一段区间 10^10 ≤ x ≤ 10^11 上证明同一个双侧 psi 误差界。
-- child 1 en: Prove the same two-sided psi error bound on the tenth-range interval 10^10 to 10^11.
-- child 2 zh: 在区间 10^11 ≤ x ≤ 10^12 上证明同一个双侧 psi 误差界。
-- child 2 en: Prove the same two-sided psi error bound on the interval 10^11 to 10^12.
-- child 3 zh: 在区间 10^12 ≤ x ≤ 10^13 上证明同一个双侧 psi 误差界。
-- child 3 en: Prove the same two-sided psi error bound on the interval 10^12 to 10^13.

theorem Conjectures.Cuts.Cut6baba32373b704e6c17cbd59
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₃ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx hx13
  by_cases hA : x ≤ (10 : ℝ) ^ (11 : ℕ)
  · exact h₁ x hx hA
  · have hx11 : (10 : ℝ) ^ (11 : ℕ) ≤ x := le_of_lt (lt_of_not_ge hA)
    by_cases hB : x ≤ (10 : ℝ) ^ (12 : ℕ)
    · exact h₂ x hx11 hB
    · have hx12 : (10 : ℝ) ^ (12 : ℕ) ≤ x := le_of_lt (lt_of_not_ge hB)
      exact h₃ x hx12 hx13
