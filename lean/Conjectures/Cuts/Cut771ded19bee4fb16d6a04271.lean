import Mathlib

-- child 1 zh: 在 2·10^9 ≤ x ≤ 3·10^9 上证明单侧上界 ψ(x) − x ≤ 0.94·√x。
-- child 1 en: One-sided upper bound psi(x) - x <= 0.94 sqrt(x) on 2*10^9 <= x <= 3*10^9.
-- child 2 zh: 在 2·10^9 ≤ x ≤ 3·10^9 上证明单侧下界 −0.94·√x ≤ ψ(x) − x。
-- child 2 en: One-sided lower bound -(0.94 sqrt(x)) <= psi(x) - x on 2*10^9 <= x <= 3*10^9.

theorem Conjectures.Cuts.Cut771ded19bee4fb16d6a04271
    (h₁ : ∀ (x1 : ℝ), (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  exact abs_le.mpr ⟨h₂ x1 hlo hhi, h₁ x1 hlo hhi⟩
