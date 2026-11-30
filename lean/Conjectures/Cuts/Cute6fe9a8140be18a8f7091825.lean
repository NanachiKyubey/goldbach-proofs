import Mathlib

-- Range split of the one-sided upper bound for the Chebyshev psi error on the large interval.
-- The three sub-ranges are the natural work units: the low block is reached by published zero tables,
-- the middle block by an explicit formula with a short zero sum, and the top block from an explicit theta error
-- from theta together with an explicit error bound.
-- child 1 zh: 在 10^10 到 10^14 上给出 psi 误差的单侧上界，这一段可以交给现有零点表核对。
-- child 1 en: One-sided psi error bound on the block from 10^10 to 10^14, reachable from existing zero tables.
-- child 2 zh: 在 10^14 到 10^17 上给出同一上界，这一段留给显式公式加有限零点求和。
-- child 2 en: The same bound on the middle block from 10^14 to 10^17, left to the explicit formula with a short zero sum.
-- child 3 zh: 在 10^17 到 10^19 上给出同一上界，这一段用 theta 的部分求和加显式误差即可。
-- child 3 en: The same bound on the top block from 10^17 to 10^19, from Abel summation applied to theta.

theorem Conjectures.Cuts.Cute6fe9a8140be18a8f7091825
    (h₁ : ∀ (x : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (14 : ℕ) →
      Chebyshev.psi x - x ≤ 0.94 * √x)
    (h₂ : ∀ (x : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (17 : ℕ) →
      Chebyshev.psi x - x ≤ 0.94 * √x)
    (h₃ : ∀ (x : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x - x ≤ 0.94 * √x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x h10 h19
  by_cases h14 : x ≤ (10 : ℝ) ^ (14 : ℕ)
  · exact h₁ x h10 h14
  · push Not at h14
    by_cases h17 : x ≤ (10 : ℝ) ^ (17 : ℕ)
    · exact h₂ x (le_of_lt h14) h17
    · push Not at h17
      exact h₃ x (le_of_lt h17) h19
