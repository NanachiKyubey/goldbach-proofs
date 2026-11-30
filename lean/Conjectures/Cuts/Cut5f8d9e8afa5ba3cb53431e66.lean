import Mathlib

/- Parent: L-goldbach-cut-76de8de11197dc63a08c7867 (lower theta error bound, log x at least 3000).
   The explicit prime number theorem bounds in the literature are proved for psi through the
   explicit formula (for example Platt and Trudgian 2021, Math. Comp. 90, Theorem 1, give
   |psi x - x| at most 9.22 x (log x)^(3/2) exp(-0.8476836 sqrt(log x)) for x at least 2, which at
   log x = 3000 is about 1e-14 x). The passage from psi to theta only costs the prime power
   contribution psi - theta, which is O(sqrt x log x) by an elementary argument
   (Mathlib: Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log) and is negligible when log x is at least 3000.
   Constants: 875e-9 + 25e-9 = 9e-7. -/

-- child 1 zh: 当 x > 2 且 log x ≥ 3000 时，ψ(x) − x ≥ −8.75e-7·x/log x（显式素数定理的 ψ 下界，可引用 Platt–Trudgian 2021 定理 1）。
-- child 1 en: For x > 2 with log x at least 3000, psi(x) - x is at least -8.75e-7 x / log x (explicit PNT lower bound for psi, e.g. Platt-Trudgian 2021, Theorem 1).
-- child 2 zh: 当 x > 2 且 log x ≥ 3000 时，素数幂贡献 ψ(x) − θ(x) 至多 2.5e-8·x/log x（初等，由 |ψ − θ| ≤ 2√x log x 得到）。
-- child 2 en: For x > 2 with log x at least 3000, the prime power part psi(x) - theta(x) is at most 2.5e-8 x / log x (elementary, from |psi - theta| at most 2 sqrt x log x).

theorem Conjectures.Cuts.Cut5f8d9e8afa5ba3cb53431e66
    (hPsiLower : ∀ x : ℝ, 2 < x → 3000 ≤ Real.log x →
      -(875e-9 * x / Real.log x) ≤ Chebyshev.psi x - x)
    (hPrimePowers : ∀ x : ℝ, 2 < x → 3000 ≤ Real.log x →
      Chebyshev.psi x - Chebyshev.theta x ≤ 25e-9 * x / Real.log x) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) := by
  intro x hx hlog
  have h1 := hPsiLower x hx hlog
  have h2 := hPrimePowers x hx hlog
  have e1 : 875e-9 * x / Real.log x = 875e-9 * (x / Real.log x) := mul_div_assoc _ _ _
  have e2 : 25e-9 * x / Real.log x = 25e-9 * (x / Real.log x) := mul_div_assoc _ _ _
  have e3 : 9e-7 * x / Real.log x = 9e-7 * (x / Real.log x) := mul_div_assoc _ _ _
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  linarith
