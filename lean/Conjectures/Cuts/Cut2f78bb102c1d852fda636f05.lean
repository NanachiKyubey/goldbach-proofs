import Mathlib

-- child 1 zh: Platt–Trudgian（2021，Math. Comp. 90，871–881）定理 1 表 1 中 X = 3000 那一行：log x ≥ 3000 时 |ψ(x) − x| ≤ 379.6 (log x/R)^1.52 exp(−1.89 √(log x/R)) x，R = 5.573412。
-- child 1 en: Platt and Trudgian (2021, Math. Comp. 90, 871-881), Theorem 1, Table 1 row X = 3000: for log x >= 3000, |psi(x) - x| <= 379.6 (log x/R)^1.52 exp(-1.89 sqrt(log x/R)) x with R = 5.573412.
-- child 2 zh: 初等数值余项：对 L ≥ 3000，L · 379.6 (L/R)^1.52 exp(−1.89 √(L/R)) ≤ 9e-7（在 L = 3000 处约 1.46e-9，且 L ≥ 40 后单调递减）。
-- child 2 en: Elementary numerical residual: for L >= 3000, L * 379.6 (L/R)^1.52 exp(-1.89 sqrt(L/R)) <= 9e-7 (about 1.46e-9 at L = 3000, decreasing for L >= 40).
-- The transfer theta(x) <= psi(x) is Mathlib Chebyshev.theta_le_psi; dividing by log x gives the parent.

theorem Conjectures.Cuts.Cut2f78bb102c1d852fda636f05
    (hPT : ∀ x : ℝ, (3000 : ℝ) ≤ Real.log x →
      |Chebyshev.psi x - x| ≤
        (379.6 : ℝ) * (Real.log x / 5.573412) ^ ((152 : ℝ) / 100) *
          Real.exp (-((1.89 : ℝ) * Real.sqrt (Real.log x / 5.573412))) * x)
    (hNum : ∀ L : ℝ, (3000 : ℝ) ≤ L →
      L * ((379.6 : ℝ) * (L / 5.573412) ^ ((152 : ℝ) / 100) *
          Real.exp (-((1.89 : ℝ) * Real.sqrt (L / 5.573412)))) ≤ (9e-7 : ℝ)) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1) := by
  intro x hx hL
  have hLpos : 0 < Real.log x := by linarith
  have hxpos : 0 < x := by linarith
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (379.6 : ℝ) * (Real.log x / 5.573412) ^ ((152 : ℝ) / 100) *
      Real.exp (-((1.89 : ℝ) * Real.sqrt (Real.log x / 5.573412))) := ⟨_, rfl⟩
  have h2 : Chebyshev.psi x - x ≤ F * x := by
    rw [hF]
    exact le_trans (le_abs_self _) (hPT x hL)
  have h3 : Real.log x * F ≤ (9e-7 : ℝ) := by
    rw [hF]
    exact hNum (Real.log x) hL
  have h1 : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  rw [le_div_iff₀ hLpos]
  have h4 : (Chebyshev.theta x - x) * Real.log x ≤ (F * x) * Real.log x :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have h5 : (Real.log x * F) * x ≤ (9e-7 : ℝ) * x := mul_le_mul_of_nonneg_right h3 hxpos.le
  calc (Chebyshev.theta x - x) * Real.log x ≤ (F * x) * Real.log x := h4
    _ = (Real.log x * F) * x := by ring
    _ ≤ (9e-7 : ℝ) * x := h5
