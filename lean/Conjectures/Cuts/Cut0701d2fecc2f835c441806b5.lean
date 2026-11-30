import Mathlib

-- child 1 zh: 高段前半 [10^8, 10^9] 上的双侧误差界，对应 Büthe 显式表中的第一个十进制区块。
-- child 1 en: Two-sided psi error bound on the first half [10^8, 10^9] of the high segment, matching one decimal block of the explicit tables.
-- child 2 zh: 高段后半 [10^9, 10^10] 上的双侧误差界，对应下一个十进制区块。
-- child 2 en: Two-sided psi error bound on the second half [10^9, 10^10] of the high segment, matching the next decimal block of the explicit tables.

theorem Conjectures.Cuts.Cut0701d2fecc2f835c441806b5
    (h₁ : ∀ x : ℝ, (10 : ℝ) ^ (8 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (9 : ℕ) →
      |Chebyshev.psi x - x| ≤ 0.94 * √x)
    (h₂ : ∀ x : ℝ, (10 : ℝ) ^ (9 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (10 : ℕ) →
      |Chebyshev.psi x - x| ≤ 0.94 * √x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx8 hx10
  rcases le_total x ((10 : ℝ) ^ (9 : ℕ)) with h | h
  · exact h₁ x hx8 h
  · exact h₂ x h hx10