import Mathlib

-- Cut of L-goldbach-cut-2e9a920ef909dde91dceb5be (upper side of the psi error on the high band).
--
-- The parent asks for Chebyshev.psi x - x <= 0.94 * sqrt x on the whole band
-- 10^14 <= x <= 10^19.  The two bands below need different mechanisms:
-- below 10^17 the sign of psi x - x is already known to be non-positive from the
-- published explicit psi upper bound, so the estimate there is a finite zero-table
-- verification; above 10^17 the bound has to come from an explicit-formula truncation
-- against the high-height zero tables.  Splitting at 10^17 keeps the two proof
-- mechanisms apart instead of cutting the interval in half.
--
-- child 1 zh: 低段 10^14 到 10^17：psi x - x 不超过 0.94 乘以 x 的平方根；该段可用已发表的显式 psi 上界把符号固定，再做有限零点表核验。
-- child 1 en: Low band 10^14 to 10^17: psi x - x is at most 0.94 times the square root of x, where the published explicit psi upper bound fixes the sign and only a finite zero table has to be checked.
-- child 2 zh: 高段 10^17 到 10^19：同一上界在高段成立，需对高阶零点表做显式公式截断。
-- child 2 en: High band 10^17 to 10^19: the same upper bound on the high band, obtained from an explicit-formula truncation against the high-height zero tables.

theorem Conjectures.Cuts.Cut77d83ded80cedf94c2dbdd7f
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h14 h19
  by_cases h17 : x1 ≤ (10 : ℝ) ^ (17 : ℕ)
  · exact h₁ x1 h14 h17
  · exact h₂ x1 (by linarith) h19
