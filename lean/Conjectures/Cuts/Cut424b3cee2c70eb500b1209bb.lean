import Mathlib

-- child 1 zh: 对每个 t 大于 exp(100)，将切比雪夫函数 θ(t) 与 t 的绝对误差控制在 t/(10^6 log t) 以内。
-- child 1 en: For every t above exp(100), bound the absolute error of Chebyshev theta by t divided by one million times log t.
-- child 2 zh: 把形如 c t/log t 的切比雪夫误差界转为严格截断的素数倒数和误差界，保留显式二次对数项和端点项。
-- child 2 en: Transfer a Chebyshev bound c t/log t to a prime reciprocal sum over p strictly below a, keeping the explicit second logarithmic term and endpoint correction.

open Real

theorem Conjectures.Cuts.Cut424b3cee2c70eb500b1209bb (h₁ : ∀ t : ℝ, Real.exp 100<t → |Chebyshev.theta t-t|≤(1/1000000:ℝ)*t/Real.log t)
    (h₂ : let M : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))
      ∀ a c : ℝ, 2≤a → 1≤Real.log a → 0<c →
        (∀ t ≥ a, |Chebyshev.theta t-t|≤c*t/Real.log t) →
        |(∑ p ∈ (Finset.range ⌈a⌉₊).filter Nat.Prime,(1:ℝ)/p)-Real.log (Real.log a)-M| ≤
          c/Real.log a+3*c/(2*(Real.log a)^2)+1/a) : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ∧ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  intro x hx
  let M : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
    (Real.log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))
  let S : ℝ := ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1:ℝ)/p
  have hx0 := (exp_pos 100).trans hx
  have hlog : 100<log x := (log_exp 100).symm.trans_lt (log_lt_log (exp_pos _) hx)
  have h4 : 2≤x := (exp_one_gt_two.trans (exp_lt_exp.mpr (by norm_num : (1:ℝ)<100))).le.trans hx.le
  have h := h₂ x (1/1000000) h4 (by linarith) (by norm_num) (fun t ht => h₁ t (hx.trans_le ht))
  change |S-log (log x)-M| ≤ _ at h
  have hb : (1/1000000:ℝ)/log x+3*(1/1000000)/(2*(log x)^2) ≤ (2/1000000:ℝ)/log x := by
    have hL : 0<log x := by linarith
    field_simp
    linarith
  have he : 1/x ≤ (1/2000000:ℝ)/log x := by
    have hS := Real.sqrt_pos.mpr hx0
    have hs := Real.log_le_sub_one_of_pos hS
    have hl : log x=2*log (sqrt x) := by rw [Real.log_sqrt hx0.le];ring
    have hxS : 4000000 ≤ sqrt x := by
      have h50 : (4000000:ℝ)≤exp 50 := by
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
        simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
        norm_num
      apply h50.trans
      apply (Real.le_sqrt (exp_pos 50).le hx0.le).mpr
      rw [sq,←exp_add,show (50+50:ℝ)=100 by norm_num]
      exact hx.le
    have hL : 0<log x := by linarith
    field_simp
    nlinarith only [hs,hl,sq_sqrt hx0.le,mul_le_mul_of_nonneg_right hxS hS.le]
  have hR := h.trans (add_le_add hb he)
  change log (log x)+M-2964e-9/log x ≤ S ∧ S ≤ log (log x)+M+6836e-9/log x
  have hz : 0≤(log x)⁻¹ := inv_nonneg.mpr (by linarith)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hR
  simp only [div_eq_mul_inv] at hlo hhi ⊢
  constructor <;> linarith only [hlo,hhi,hz]
