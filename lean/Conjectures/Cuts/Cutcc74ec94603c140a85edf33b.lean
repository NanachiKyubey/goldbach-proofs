import Mathlib

-- Range split of the one-sided upper bound for the Chebyshev psi error.
-- child 1 zh: 在 10^6 到 10^8 的区间上给出 psi 误差的单侧上界，可用分段零点表核验。
-- child 1 en: One-sided psi error bound on the low range from 10^6 to 10^8, attackable by a segmented zero table.
-- child 2 zh: 在 10^8 到 10^9 的区间上给出同一上界。
-- child 2 en: The same one-sided psi error bound on the middle range from 10^8 to 10^9.
-- child 3 zh: 在 10^9 到 10^10 的区间上给出同一上界，这一段留给显式公式的大参数方法。
-- child 3 en: The same bound on the high range from 10^9 to 10^10, left to the explicit formula at large parameters.

theorem Conjectures.Cuts.Cutcc74ec94603c140a85edf33b
    (h₁ : ∀ (x : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (8 : ℕ) →
      Chebyshev.psi x - x ≤ 0.94 * √x)
    (h₂ : ∀ (x : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x - x ≤ 0.94 * √x)
    (h₃ : ∀ (x : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (10 : ℕ) →
      Chebyshev.psi x - x ≤ 0.94 * √x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x h6 h10
  by_cases h8 : x ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact h₁ x h6 h8
  · push_neg at h8
    by_cases h9 : x ≤ (10 : ℝ) ^ (9 : ℕ)
    · exact h₂ x (le_of_lt h8) h9
    · push_neg at h9
      exact h₃ x (le_of_lt h9) h10
