import Mathlib

/- Parent: L-goldbach-cut-09cef3d7 (psi lower bound -8.75e-7 x / log x for log x at least 3000).
   Platt and Trudgian, The error term in the prime number theorem, Math. Comp. 90 (2021) 871-881,
   Theorem 1 with Table 1 (arXiv:1809.03134v2): with R = 5.573412, for each row (X, A, B, C, eps0)
   one has |psi x - x| / x at most A (log x / R)^B exp(-C sqrt(log x / R)) for all log x at least X.
   The row X = 3000 has A = 379.6, B = 1.52, C = 1.89 (eps0 = 4.51e-13).
   The remaining step is a one-variable inequality in L = log x: at L = 3000 the product
   379.6 (L/R)^1.52 exp(-1.89 sqrt(L/R)) L is about 1.46e-9, and its logarithmic derivative
   2.52/L - 1.89/(2 sqrt(R L)) is negative for L above 40, so it stays below 8.75e-7. -/

-- child 1 zh: Platt–Trudgian 2021（Math. Comp. 90, 871–881）定理 1 表 1 中 X = 3000 一行：当 log x ≥ 3000 时，|ψ(x) − x| ≤ x · 379.6 (log x / R)^1.52 · exp(−1.89 √(log x / R))，其中 R = 5.573412。
-- child 1 en: Platt-Trudgian 2021 (Math. Comp. 90, 871-881), Theorem 1, Table 1 row X = 3000: for log x at least 3000, |psi(x) - x| is at most x times 379.6 (log x / R)^1.52 exp(-1.89 sqrt(log x / R)), with R = 5.573412.
-- child 2 zh: 初等单变量不等式：对 L ≥ 3000，379.6 (L/R)^1.52 · exp(−1.89 √(L/R)) · L ≤ 8.75e-7（L = 3000 时约 1.46e-9，此后递减）。
-- child 2 en: Elementary one-variable inequality: for L at least 3000, 379.6 (L/R)^1.52 exp(-1.89 sqrt(L/R)) L is at most 8.75e-7 (about 1.46e-9 at L = 3000 and decreasing afterwards).

theorem Conjectures.Cuts.Cut728a8845012e623bd70b2ff7
    (hPT : ∀ x : ℝ, (3000 : ℝ) ≤ Real.log x →
      |Chebyshev.psi x - x| ≤ x * ((3796 / 10 : ℝ) *
        (Real.log x / (5573412 / 1000000 : ℝ)) ^ ((152 : ℝ) / 100) *
        Real.exp (-((189 : ℝ) / 100) * √(Real.log x / (5573412 / 1000000 : ℝ)))))
    (hElem : ∀ L : ℝ, (3000 : ℝ) ≤ L →
      (3796 / 10 : ℝ) * (L / (5573412 / 1000000 : ℝ)) ^ ((152 : ℝ) / 100) *
        Real.exp (-((189 : ℝ) / 100) * √(L / (5573412 / 1000000 : ℝ))) * L ≤ 875e-9) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hx hL
  have h1 := hPT x hL
  have h2 := hElem (Real.log x) hL
  set F := (3796 / 10 : ℝ) * (Real.log x / (5573412 / 1000000 : ℝ)) ^ ((152 : ℝ) / 100) *
        Real.exp (-((189 : ℝ) / 100) * √(Real.log x / (5573412 / 1000000 : ℝ))) with hF
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have h3 : x * F ≤ 875e-9 * x / Real.log x := by
    rw [le_div_iff₀ hL0]
    calc x * F * Real.log x = x * (F * Real.log x) := by ring
      _ ≤ x * 875e-9 := mul_le_mul_of_nonneg_left h2 hx0.le
      _ = 875e-9 * x := by ring
  have h4 := neg_abs_le (Chebyshev.psi x - x)
  linarith
