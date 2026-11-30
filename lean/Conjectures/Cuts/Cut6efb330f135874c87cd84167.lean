import Mathlib

-- child 1 zh: 对 1000 至 10000 内的实数 y，θ(y) 至少为 0.89y，给出素数平方项的下界。
-- child 1 en: For real y in [1000, 10000], theta(y) is at least 0.89y, bounding the prime-square contribution.
-- child 2 zh: 对 10^6 至 10^8 内的实数 x，一次素数项的亏损 x − θ(x) 至多为 1.83√x。
-- child 2 en: For real x in [10^6, 10^8], the prime-only deficit x minus theta(x) is at most 1.83 sqrt(x).

theorem Conjectures.Cuts.Cut6efb330f135874c87cd84167
    (squares : ∀ y : ℝ, 1000 ≤ y → y ≤ 10000 → 0.89 * y ≤ Chebyshev.theta y)
    (primes : ∀ x : ℝ, (10 : ℝ) ^ (6 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (8 : ℕ) →
      x - Chebyshev.theta x ≤ 1.83 * √x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → -(Chebyshev.psi x1 - x1) ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (6 : ℕ) ≤ x1) := by
  intro x hlo hhi
  refine ⟨?_, hlo⟩
  have hx4 : (4 : ℝ) ≤ x := le_trans (by norm_num) hlo
  have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx4
  have hslo : (1000 : ℝ) ≤ √x := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1000 by norm_num)]
    exact Real.sqrt_le_sqrt (show (1000 : ℝ) ^ 2 ≤ x by norm_num at hlo ⊢; exact hlo)
  have hshi : √x ≤ (10000 : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 10000 by norm_num)]
    exact Real.sqrt_le_sqrt (show x ≤ (10000 : ℝ) ^ 2 by norm_num at hhi ⊢; exact hhi)
  have hlog : (2 : ℝ) * Real.log 2 ≤ Real.log x := by
    calc
      2 * Real.log 2 = Real.log (4 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        norm_num
      _ ≤ Real.log x := Real.log_le_log (by norm_num) hx4
  have hmem : (2 : ℕ) ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊ := by
    refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  have hsum := Finset.single_le_sum
    (f := fun n : ℕ => Chebyshev.theta (x ^ ((1 : ℝ) / n)))
    (fun n _ => Chebyshev.theta_nonneg (x ^ ((1 : ℝ) / n))) hmem
  have hpsi : Chebyshev.theta x + Chebyshev.theta (√x) ≤ Chebyshev.psi x := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx2, Real.sqrt_eq_rpow]
    simpa using add_le_add_right hsum (Chebyshev.theta x)
  linarith [squares (√x) hslo hshi, primes x hlo hhi]
