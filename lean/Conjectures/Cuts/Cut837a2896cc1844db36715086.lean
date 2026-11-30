import Mathlib

/- Same reduction as Cut5f8d9e8afa5ba3cb53431e66, carried to the window with log x at most 4000.
   The two premises separate the explicit prime number theorem lower bound for psi from the
   elementary prime power correction psi minus theta. Constants: 875e-9 + 25e-9 = 9e-7. -/

-- child 1 zh: 当 x > 2 且 log x ≥ 3000 时，ψ(x) − x ≥ −8.75e-7·x/log x（显式素数定理的 ψ 下界）。
-- child 1 en: For x > 2 with log x at least 3000, psi(x) - x is at least -8.75e-7 x / log x (explicit PNT lower bound for psi).
-- child 2 zh: 当 x > 2 且 log x ≥ 3000 时，素数幂贡献 ψ(x) − θ(x) 至多 2.5e-8·x/log x（初等，由 |ψ − θ| ≤ 2√x log x 得到）。
-- child 2 en: For x > 2 with log x at least 3000, the prime power part psi(x) - theta(x) is at most 2.5e-8 x / log x (elementary, from |psi - theta| at most 2 sqrt x log x).

theorem Conjectures.Cuts.Cut837a2896cc1844db36715086
    (h₁ : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 →
      -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 →
      Chebyshev.psi x1 - Chebyshev.theta x1 ≤ 25e-9 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 →
      Real.log x1 ≤ (4000 : ℝ) → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) := by
  intro x h2a h2b hlog hhi
  have hA := h₁ x h2a hlog
  have hB := h₂ x h2a hlog
  have e1 : 875e-9 * x / Real.log x = 875e-9 * (x / Real.log x) := mul_div_assoc _ _ _
  have e2 : 25e-9 * x / Real.log x = 25e-9 * (x / Real.log x) := mul_div_assoc _ _ _
  have e3 : 9e-7 * x / Real.log x = 9e-7 * (x / Real.log x) := mul_div_assoc _ _ _
  rw [e1] at hA
  rw [e2] at hB
  rw [e3]
  linarith
