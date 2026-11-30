import Mathlib

-- The absolute psi error bound on [10^15, 10^17] is split into its two one-sided halves:
-- the upper one-sided bound on the same range and the lower one-sided bound on the same
-- range. Each half is a separate analytic input on the identical interval, and the two
-- halves recombine into the frozen absolute-value statement by abs_le.
-- child 1 zh: 上侧单侧界：同一区间 [10^15, 10^17] 上 ψ(x) - x ≤ 0.94√x。
-- child 1 en: Upper one-sided bound: on the same range [10^15, 10^17], psi(x) - x <= 0.94 sqrt(x).
-- child 2 zh: 下侧单侧界：同一区间 [10^15, 10^17] 上 x - ψ(x) ≤ 0.94√x。
-- child 2 en: Lower one-sided bound: on the same range [10^15, 10^17], x - psi(x) <= 0.94 sqrt(x).

theorem Conjectures.Cuts.Cuteaaee8347b664a9b42914466
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx1 hx2
  have h1 := h₁ x1 hx1 hx2
  have h2 := h₂ x1 hx1 hx2
  rw [abs_le]
  exact ⟨by linarith, h1⟩
