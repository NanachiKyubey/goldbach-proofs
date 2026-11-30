import Mathlib
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.ExplicitPsiSubTheta

/- Parent: L-goldbach-cut-913e3e1b (integer grid Mertens lower bound with error 2964e-9 / log n
   on the infinite tail of integers n above 10^15, sum over primes below n).
   Inputs, all published:
   (1) Axler, Integers 18 (2018), paper A52, Proposition 7, left-hand inequality (valid for every
       x above 1), in the form already used as child 1 of cut 09e169de (x above e^100).
   (2) Broadbent, Kadiri, Lumley, Ng, Wilk, Math. Comp. 90 (2021) 2281-2315, Appendix B, Table 8,
       row b = 100: |psi(x) - x| < 2.45299e-12 x on [e^100, e^200].
   (3) The same Table 8, rows b = 40, 45, 50 (intervals [e^40, e^45], [e^45, e^50], [e^50, e^100],
       with eps = 1.93378e-8, 1.09073e-8, 1.11990e-9), stated with the largest value 1.93378e-8.
   (4) Buethe, An analytic method for bounding psi(x), Math. Comp. 87 (2018) 1991-2009,
       Theorem 2, (1.6) and (1.7): 0.05 sqrt x < x - theta(x) <= 1.95 sqrt x for
       1423 <= x <= 10^19, restricted to 10^15 <= x <= 10^19.
   Children (1)-(3) are word for word the inputs of the accepted cut of ca971468 (n above 10^19);
   child (4) is the new input that carries the bound down to 10^15.
   Proof, with y = n - 1 (so the parent sum is the sum over p up to y) and K = 2963e-9:
   log y above 132: Axler at y. e^100 < y, log y at most 132: Axler at X1 = e^132 minus one Abel
   summation step (verified module MertensAbelBridge) on [y, X1] with |theta t - t| <= 4e-12 t.
   10^19 <= y <= e^100: a second Abel step on [y, e^100] with |theta t - t| <= 2e-8 t
   (psi - theta from the verified module ExplicitPsiSubTheta).
   10^15 <= y < 10^19: a third Abel step on [y, 10^19] with |theta t - t| <= 1.95 sqrt t, at most
   6.2e-8 t there. The total error times log y is at most about 2.47e-6, below K. Passing from
   y to n costs less than 1e-12 / log n. -/

-- child 1 zh: Axler (2018, INTEGERS 18, A52, 命题 7) 左半不等式在 x > e^100 上的特例: 素数倒数和 (p ≤ x) 不小于 log log x + B 减去 1/(20 log^3 x) + 3/(16 log^4 x)。
-- child 1 en: Axler (2018, INTEGERS 18, A52, Prop. 7), left inequality, specialised to x > e^100: the sum of 1/p over p <= x is at least log log x + B - (1/(20 log^3 x) + 3/(16 log^4 x)).
-- child 2 zh: Broadbent–Kadiri–Lumley–Ng–Wilk 2021（Math. Comp. 90）附录 B 表 8 中 b = 100 一行：对 e^100 ≤ x ≤ e^200，|ψ(x) − x| < 2.45299e-12·x。
-- child 2 en: Broadbent-Kadiri-Lumley-Ng-Wilk 2021 (Math. Comp. 90), Appendix B, Table 8, row b = 100: for e^100 <= x <= e^200, |psi(x) - x| < 2.45299e-12 x.
-- child 3 zh: 同一表 8 中 b = 40、45、50 三行（取其中最大的 ε = 1.93378e-8）：对 e^40 ≤ x ≤ e^100，|ψ(x) − x| < 1.93378e-8·x。
-- child 3 en: The same Table 8, rows b = 40, 45, 50 (using the largest of their values, 1.93378e-8): for e^40 <= x <= e^100, |psi(x) - x| < 1.93378e-8 x.
-- child 4 zh: Büthe（2018，Math. Comp. 87，1991–2009）定理 2 的 (1.6) 与 (1.7) 在 10^15 ≤ x ≤ 10^19 上：0.05·√x < x − θ(x) ≤ 1.95·√x。
-- child 4 en: Buethe (2018, Math. Comp. 87, 1991-2009), Theorem 2, (1.6) and (1.7), on 10^15 <= x <= 10^19: 0.05 sqrt x < x - theta(x) <= 1.95 sqrt x.

set_option maxHeartbeats 8000000 in
theorem Conjectures.Cuts.Cut71186b127d9eb7cef1cf17ca
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log (Real.log x2) + x1 - ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) ≤ ∑ x5 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
    (h₂ : ∀ x : ℝ, Real.exp (100 : ℝ) ≤ x → x ≤ Real.exp (200 : ℝ) →
      |Chebyshev.psi x - x| < 2.45299e-12 * x)
    (h₃ : ∀ x : ℝ, Real.exp (40 : ℝ) ≤ x → x ≤ Real.exp (100 : ℝ) →
      |Chebyshev.psi x - x| < 1.93378e-8 * x)
    (h₄ : ∀ x : ℝ, (10 : ℝ) ^ (15 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
      0.05 * √x < x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.95 * √x) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (15 : ℕ) < x2 → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / ↑x4) := by
  dsimp only at h₁ ⊢
  generalize hBdef : (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))) = B at h₁ ⊢
  -- splitting prime reciprocal sums
  have hsplit : ∀ a b : ℕ, a ≤ b →
      (∑ p ∈ Finset.range (b + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ Finset.range (a + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    intro a b hab
    have hU : Finset.range (b + 1) = Finset.range (a + 1) ∪ Finset.Ioc a b := by
      ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hD : Disjoint (Finset.range (a + 1)) (Finset.Ioc a b) := by
      rw [Finset.disjoint_left]; intro p hp hq
      simp only [Finset.mem_range, Finset.mem_Ioc] at hp hq; omega
    rw [hU, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hD)]
  -- theta in the form used by the Abel summation module
  have hθeq : ∀ t : ℝ, (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) =
      Chebyshev.theta t := by
    intro t
    have hIcc : Finset.Icc (1 : ℕ) ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
      simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊t⌋₊
    rw [Chebyshev.theta, hIcc]
  -- size facts
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he50 : (2 : ℝ) ^ 50 ≤ Real.exp 50 := by
    have h : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]; exact pow_le_pow_left₀ (by norm_num) he1 50
  have hsq100 : √(Real.exp 100) = Real.exp 50 := by
    rw [← Real.exp_half]; norm_num
  have he43 : Real.exp 43 ≤ (10 : ℝ) ^ 19 := by
    have h1 : Real.exp 43 = Real.exp 1 ^ 43 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : Real.exp 1 ^ 43 ≤ (2.7182818286 : ℝ) ^ 43 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 43
    have h3 : (2.7182818286 : ℝ) ^ 43 ≤ (10 : ℝ) ^ 19 := by norm_num
    linarith
  have he40 : Real.exp 40 ≤ (10 : ℝ) ^ 19 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) he43
  -- psi - theta, large range (Mathlib)
  have hptBig : ∀ t : ℝ, Real.exp 100 ≤ t → Real.log t ≤ 132 →
      Chebyshev.psi t - Chebyshev.theta t ≤ 1e-12 * t := by
    intro t hte hlogt
    have h1e : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
    have h1t : (1 : ℝ) ≤ t := le_trans h1e hte
    have ht0 : 0 < t := by linarith
    have hsub := Chebyshev.psi_sub_theta_le h1t
    have hsqrt : (2 : ℝ) ^ 50 ≤ √t := by
      have := Real.sqrt_le_sqrt hte
      rw [hsq100] at this
      linarith
    have hsqrt0 : 0 ≤ √t := Real.sqrt_nonneg t
    have htt : √t * √t = t := Real.mul_self_sqrt ht0.le
    have h264 : 2 * √t * Real.log t ≤ 264 * √t := by
      have := mul_le_mul_of_nonneg_left hlogt hsqrt0
      linarith
    have h2 : (264 : ℝ) ≤ 1e-12 * √t := by
      have : (264 : ℝ) ≤ 1e-12 * (2 : ℝ) ^ 50 := by norm_num
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hsqrt0
    have h4 : 1e-12 * √t * √t = 1e-12 * t := by rw [mul_assoc, htt]
    linarith
  -- psi - theta, from 10^19 on (verified module ExplicitPsiSubTheta)
  have hptSmall : ∀ t : ℝ, (10 : ℝ) ^ 19 ≤ t → Real.log t ≤ 132 →
      Chebyshev.psi t - Chebyshev.theta t ≤ 6e-10 * t := by
    intro t ht hlogt
    have h2t : (2 : ℝ) ≤ t := le_trans (by norm_num) ht
    have ht0 : 0 < t := by linarith
    have hb := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound h2t).2
    have hlog4 : Real.log 4 ≤ 1.3863 := by
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [e]; linarith [Real.log_two_lt_d9]
    have hsq : (3e9 : ℝ) ≤ √t := by
      apply Real.le_sqrt_of_sq_le
      have : ((3e9 : ℝ)) ^ 2 ≤ (10 : ℝ) ^ 19 := by norm_num
      linarith
    have hsqrt0 : 0 ≤ √t := Real.sqrt_nonneg t
    have htt : √t * √t = t := Real.mul_self_sqrt ht0.le
    have e1 : Real.log 4 * √t ≤ 5e-10 * t := by
      have a1 : Real.log 4 * √t ≤ 1.3863 * √t := mul_le_mul_of_nonneg_right hlog4 hsqrt0
      have a2 : (1.3863 : ℝ) ≤ 5e-10 * √t := by linarith
      have a3 := mul_le_mul_of_nonneg_right a2 hsqrt0
      have a4 : 5e-10 * √t * √t = 5e-10 * t := by rw [mul_assoc, htt]
      linarith
    have hs0 : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht0.le _
    have hs3 : (t ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    have hs2 : (2e6 : ℝ) ≤ t ^ (1 / 3 : ℝ) := by
      by_contra hcon
      push Not at hcon
      have a1 : (t ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (2e6 : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hcon hs0 (by norm_num)
      have a2 : (2e6 : ℝ) ^ (3 : ℕ) < (10 : ℝ) ^ 19 := by norm_num
      linarith
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have e2 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 1e-10 * t := by
      have a1 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 264 * t ^ (1 / 3 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogt hs0
        linarith
      have a2 : (264 : ℝ) ≤ 1e-10 * (t ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
        have : (2e6 : ℝ) ^ (2 : ℕ) ≤ (t ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hs2 2
        have : (264 : ℝ) ≤ 1e-10 * (2e6 : ℝ) ^ (2 : ℕ) := by norm_num
        linarith
      have a3 := mul_le_mul_of_nonneg_right a2 hs0
      have a4 : 1e-10 * (t ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * t ^ (1 / 3 : ℝ) = 1e-10 * t := by
        rw [mul_assoc, show (t ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * t ^ (1 / 3 : ℝ) =
          (t ^ (1 / 3 : ℝ)) ^ (3 : ℕ) by ring, hs3]
      linarith
    linarith
  -- theta bound from a psi bound
  have hθb : ∀ t ε δ c : ℝ, |Chebyshev.psi t - t| < ε * t →
      Chebyshev.psi t - Chebyshev.theta t ≤ δ * t → 0 ≤ t → ε + δ ≤ c →
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ c * t := by
    intro t ε δ c hpsi hpt ht0 hc
    rw [hθeq t]
    have hle := Chebyshev.theta_le_psi t
    have hp := abs_lt.mp hpsi
    have hct : (ε + δ) * t ≤ c * t := mul_le_mul_of_nonneg_right hc ht0
    have hεδ : (ε + δ) * t = ε * t + δ * t := by ring
    have hδ0 : 0 ≤ δ * t := le_trans (sub_nonneg.mpr hle) hpt
    rw [abs_le]
    constructor <;> linarith
  -- one Abel summation step on [a, b]
  have hbr : ∀ a b c κ : ℝ, 2 ≤ a → a ≤ b → 0 < Real.log a → 0 ≤ c →
      (∀ t ∈ Set.Icc a b, Real.log t + 1 ≤ κ * Real.log t ^ 2) →
      (∀ t ∈ Set.Icc a b,
        |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ c * t) →
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log b) - Real.log (Real.log a) + c / Real.log b + c / Real.log a +
          c * κ * (Real.log b - Real.log a) := by
    intro a b c κ h2a hab hla hc hκ hθ
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hlb : 0 < Real.log b := lt_of_lt_of_le hla (Real.log_le_log ha0 hab)
    have hpos : ∀ t ∈ Set.Icc a b, 0 < t ∧ 0 < Real.log t := fun t ht =>
      ⟨lt_of_lt_of_le ha0 ht.1, lt_of_lt_of_le hla (Real.log_le_log ha0 ht.1)⟩
    have hcont : ContinuousOn (fun t : ℝ => c * t) (Set.Icc a b) := by fun_prop
    have hB := Conjectures.Goldbach.MertensAbelBridge a b (fun t => c * t) h2a hab hcont hθ
    beta_reduce at hB
    have hB2 := (abs_le.mp hB).2
    have e1 : c * b / (b * Real.log b) = c / Real.log b := by field_simp
    have e2 : c * a / (a * Real.log a) = c / Real.log a := by field_simp
    have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht => (hpos t ht).1.ne'
    have hne2 : ∀ t ∈ Set.Icc a b, t ^ 2 * Real.log t ^ 2 ≠ 0 := by
      intro t ht
      obtain ⟨ht0, hlt⟩ := hpos t ht
      positivity
    have hlogc : ContinuousOn Real.log (Set.Icc a b) := Real.continuousOn_log.mono hne
    have hnumc : ContinuousOn (fun t : ℝ => c * t * (Real.log t + 1)) (Set.Icc a b) :=
      (continuousOn_const.mul continuousOn_id).mul (hlogc.add continuousOn_const)
    have hdenc : ContinuousOn (fun t : ℝ => t ^ 2 * Real.log t ^ 2) (Set.Icc a b) :=
      (continuousOn_id.pow 2).mul (hlogc.pow 2)
    have hfc : ContinuousOn (fun t : ℝ => c * t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
        (Set.Icc a b) := hnumc.div hdenc hne2
    have hgc : ContinuousOn (fun t : ℝ => (c * κ) * t⁻¹) (Set.Icc a b) :=
      continuousOn_const.mul (continuousOn_inv₀.mono hne)
    have hmono : ∫ t in a..b, c * t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) ≤
        ∫ t in a..b, (c * κ) * t⁻¹ := by
      apply intervalIntegral.integral_mono_on hab
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab]
        exact hfc
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab]
        exact hgc
      · intro t ht
        obtain ⟨ht0, hlt0⟩ := hpos t ht
        rw [div_le_iff₀ (by positivity)]
        have hk := hκ t ht
        have htt : t⁻¹ * t ^ 2 = t := by
          rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
        have e3 : c * κ * t⁻¹ * (t ^ 2 * Real.log t ^ 2) = c * t * (κ * Real.log t ^ 2) := by
          calc c * κ * t⁻¹ * (t ^ 2 * Real.log t ^ 2) = c * κ * (t⁻¹ * t ^ 2) * Real.log t ^ 2 := by ring
            _ = c * t * (κ * Real.log t ^ 2) := by rw [htt]; ring
        rw [e3]
        exact mul_le_mul_of_nonneg_left hk (mul_nonneg hc ht0.le)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0,
      Real.log_div hb0.ne' ha0.ne'] at hmono
    rw [e1, e2] at hB2
    linarith
  -- Axler at X1 = e^132
  have hlogX1 : Real.log (Real.exp 132) = 132 := Real.log_exp _
  have hlogE100 : Real.log (Real.exp 100) = 100 := Real.log_exp _
  have hAX := h₁ (Real.exp 132) (Real.exp_lt_exp.mpr (by norm_num))
  rw [hlogX1] at hAX
  have hAx : (1 : ℝ) / ((20 : ℝ) * (132 : ℝ) ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * (132 : ℝ) ^ (4 : ℕ)) ≤
      22358e-12 := by norm_num
  -- more size facts
  have he34 : Real.exp 34 ≤ (10 : ℝ) ^ 15 := by
    have h1 : Real.exp 34 = Real.exp 1 ^ 34 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : Real.exp 1 ^ 34 ≤ (2.7182818286 : ℝ) ^ 34 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 34
    have h3 : (2.7182818286 : ℝ) ^ 34 ≤ (10 : ℝ) ^ 15 := by norm_num
    linarith
  have he44 : (10 : ℝ) ^ 19 ≤ Real.exp 44 := by
    have h1 : Real.exp 44 = Real.exp 1 ^ 44 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (2.7182818283 : ℝ) ^ 44 ≤ Real.exp 1 ^ 44 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 44
    have h3 : (10 : ℝ) ^ 19 ≤ (2.7182818283 : ℝ) ^ 44 := by norm_num
    linarith
  -- the real-variable core estimate with K = 2963e-9
  have core : ∀ y : ℝ, (10 : ℝ) ^ 15 ≤ y →
      Real.log (Real.log y) + B - 2963e-9 / Real.log y ≤
        ∑ p ∈ Finset.range (⌊y⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
    have hLy34 : 34 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy0]; linarith
    have hL0 : 0 < Real.log y := by linarith
    rcases lt_or_ge 132 (Real.log y) with hA | hBC
    · -- Axler directly
      have hye : Real.exp 100 < y := by
        rw [← Real.exp_log hy0]; exact Real.exp_lt_exp.mpr (by linarith)
      have hax := h₁ y hye
      set L := Real.log y with hL
      have hL2 : (17424 : ℝ) ≤ L ^ 2 := by nlinarith
      have hb : 1 / (20 * L ^ 3) ≤ 1 / (348480 * L) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have hc3 : 3 / (16 * L ^ 4) ≤ 3 / (36799488 * L) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have h3 : (2299968 : ℝ) ≤ L ^ 3 := by nlinarith
        nlinarith
      have hsum : 1 / (348480 * L) + 3 / (36799488 * L) = (1 / 348480 + 3 / 36799488) / L := by
        field_simp
      have hfin : (1 / 348480 + 3 / 36799488) / L ≤ 2963e-9 / L :=
        (div_le_div_iff_of_pos_right hL0).mpr (by norm_num)
      linarith
    · set X1 := Real.exp 132 with hX1
      have hX1pos : 0 < X1 := Real.exp_pos _
      have hyX1 : y ≤ X1 := by
        rw [hX1, ← Real.exp_log hy0]; exact Real.exp_le_exp.mpr hBC
      have hκ1 : ∀ a b : ℝ, Real.exp 100 ≤ a → ∀ t ∈ Set.Icc a b,
          Real.log t + 1 ≤ (101 / 10000) * Real.log t ^ 2 := by
        intro a b ha t ht
        have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 100) (le_trans ha ht.1)
        have hlt : 100 ≤ Real.log t := by
          rw [Real.le_log_iff_exp_le ht0]; exact le_trans ha ht.1
        have := mul_le_mul_of_nonneg_left hlt (by linarith : (0 : ℝ) ≤ Real.log t)
        nlinarith
      have h2E : (2 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
      have hθhigh : ∀ a : ℝ, Real.exp 100 ≤ a → ∀ t ∈ Set.Icc a X1,
          |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ 4e-12 * t := by
        intro a ha t ht
        have hte : Real.exp 100 ≤ t := le_trans ha ht.1
        have htE : t ≤ Real.exp 200 := le_trans ht.2 (Real.exp_le_exp.mpr (by norm_num))
        have ht0 : 0 ≤ t := le_trans (Real.exp_pos 100).le hte
        have hlogt : Real.log t ≤ 132 := by
          rw [← hlogX1]; exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 100) hte) ht.2
        exact hθb t _ _ _ (h₂ t hte htE) (hptBig t hte hlogt) ht0 (by norm_num)
      have hnum1 : (4e-12 : ℝ) / 132 + 4e-12 / 100 + 4e-12 * (101 / 10000) * 32 ≤ 14e-13 := by
        norm_num
      rcases lt_or_ge (Real.exp 100) y with hBy | hCy
      · -- band e^100 < y <= e^132: one Abel step on [y, X1]
        have hL100 : 100 < Real.log y := by rw [Real.lt_log_iff_exp_lt hy0]; exact hBy
        have hstep := hbr y X1 4e-12 (101 / 10000) (by linarith) hyX1 hL0 (by norm_num)
          (hκ1 y X1 hBy.le) (hθhigh y hBy.le)
        rw [hlogX1] at hstep
        have hsp := hsplit ⌊y⌋₊ ⌊X1⌋₊ (Nat.floor_le_floor hyX1)
        have hcx : (4e-12 : ℝ) / Real.log y ≤ 4e-12 / 100 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL100.le
        have hint2 : (4e-12 : ℝ) * (101 / 10000) * (132 - Real.log y) ≤ 4e-12 * (101 / 10000) * 32 :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        have hbud : 2963e-9 / 132 ≤ 2963e-9 / Real.log y :=
          div_le_div_of_nonneg_left (by norm_num) hL0 hBC
        have hfin : (22358e-12 : ℝ) + 14e-13 ≤ 2963e-9 / 132 := by norm_num
        linarith
      · -- y <= e^100: Abel steps on [y, e^100] (split at 10^19 if needed) and [e^100, X1]
        set E := Real.exp 100 with hE
        have hEX1 : E ≤ X1 := Real.exp_le_exp.mpr (by norm_num)
        have hstep2 := hbr E X1 4e-12 (101 / 10000) h2E hEX1 (by rw [hlogE100]; norm_num)
          (by norm_num) (hκ1 E X1 le_rfl) (hθhigh E le_rfl)
        rw [hlogX1, hlogE100] at hstep2
        have hL100 : Real.log y ≤ 100 := by
          rw [← hlogE100]; exact Real.log_le_log hy0 hCy
        have hθlow : ∀ a : ℝ, (10 : ℝ) ^ 19 ≤ a → ∀ t ∈ Set.Icc a E,
            |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ 2e-8 * t := by
          intro a ha t ht
          have ht19 : (10 : ℝ) ^ 19 ≤ t := le_trans ha ht.1
          have hte : Real.exp 40 ≤ t := le_trans he40 ht19
          have ht0 : 0 ≤ t := le_trans (Real.exp_pos 40).le hte
          have hlogt : Real.log t ≤ 132 := by
            have : Real.log t ≤ 100 := by
              rw [← hlogE100]; exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 40) hte) ht.2
            linarith
          exact hθb t _ _ _ (h₃ t hte ht.2) (hptSmall t ht19 hlogt) ht0 (by norm_num)
        have hκ2 : ∀ a b : ℝ, (10 : ℝ) ^ 19 ≤ a → ∀ t ∈ Set.Icc a b,
            Real.log t + 1 ≤ (238 / 10000) * Real.log t ^ 2 := by
          intro a b ha t ht
          have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans ha ht.1)
          have hlt : 43 ≤ Real.log t := by
            rw [Real.le_log_iff_exp_le ht0]; exact le_trans he43 (le_trans ha ht.1)
          have := mul_le_mul_of_nonneg_left (by linarith : (0 : ℝ) ≤ Real.log t - 43)
            (by linarith : (0 : ℝ) ≤ Real.log t - 43)
          nlinarith
        rcases le_or_gt ((10 : ℝ) ^ 19) y with h19 | h19
        · -- 10^19 <= y <= e^100
          have hstep1 := hbr y E 2e-8 (238 / 10000) (by linarith) hCy hL0 (by norm_num)
            (hκ2 y E h19) (hθlow y h19)
          rw [hlogE100] at hstep1
          have hsp1 := hsplit ⌊y⌋₊ ⌊E⌋₊ (Nat.floor_le_floor hCy)
          have hsp2 := hsplit ⌊E⌋₊ ⌊X1⌋₊ (Nat.floor_le_floor hEX1)
          have hLy43 : 43 ≤ Real.log y := by
            rw [Real.le_log_iff_exp_le hy0]; linarith
          -- the error budget, multiplied by log y
          set L := Real.log y with hL
          have hkey : 22358e-12 + 14e-13 + 2e-8 / 100 + 2e-8 / L + 2e-8 * (238 / 10000) * (100 - L) ≤
              2963e-9 / L := by
            rw [le_div_iff₀ hL0]
            have hcL : 2e-8 / L * L = 2e-8 := div_mul_cancel₀ _ hL0.ne'
            have hexp : (22358e-12 + 14e-13 + 2e-8 / 100 + 2e-8 / L + 2e-8 * (238 / 10000) * (100 - L)) * L =
                (22358e-12 + 14e-13 + 2e-8 / 100) * L + 2e-8 / L * L + 2e-8 * (238 / 10000) * (100 - L) * L := by
              ring
            rw [hexp, hcL]
            nlinarith [sq_nonneg (L - 74)]
          linarith
        · -- 10^15 <= y < 10^19: a third Abel step on [y, 10^19] with the bounds of Buethe
          set Z : ℝ := (10 : ℝ) ^ 19 with hZ
          have hZ0 : 0 < Z := by norm_num
          have hyZ : y ≤ Z := h19.le
          have hZE : Z ≤ E := le_trans he44 (Real.exp_le_exp.mpr (by norm_num))
          have hLZ43 : 43 ≤ Real.log Z := by
            rw [Real.le_log_iff_exp_le hZ0]; exact he43
          have hLZ44 : Real.log Z ≤ 44 := by
            rw [Real.log_le_iff_le_exp hZ0]; exact he44
          have hLy44 : Real.log y ≤ 44 := le_trans (Real.log_le_log hy0 hyZ) hLZ44
          have hstepM := hbr Z E 2e-8 (238 / 10000) (by norm_num) hZE (by linarith) (by norm_num)
            (hκ2 Z E le_rfl) (hθlow Z le_rfl)
          rw [hlogE100] at hstepM
          have hθband : ∀ t ∈ Set.Icc y Z,
              |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ 62e-9 * t := by
            intro t ht
            have ht15 : (10 : ℝ) ^ 15 ≤ t := le_trans hy ht.1
            have ht0 : 0 < t := lt_of_lt_of_le hy0 ht.1
            obtain ⟨hlo, hhi⟩ := h₄ t ht15 ht.2
            rw [hθeq t]
            have hsq : (3.15e7 : ℝ) ≤ √t := by
              apply Real.le_sqrt_of_sq_le
              have : ((3.15e7 : ℝ)) ^ 2 ≤ (10 : ℝ) ^ 15 := by norm_num
              linarith
            have hsqrt0 : 0 ≤ √t := Real.sqrt_nonneg t
            have htt : √t * √t = t := Real.mul_self_sqrt ht0.le
            have a2 : (1.95 : ℝ) ≤ 62e-9 * √t := by linarith
            have a3 := mul_le_mul_of_nonneg_right a2 hsqrt0
            have a4 : 62e-9 * √t * √t = 62e-9 * t := by rw [mul_assoc, htt]
            have a5 : (0 : ℝ) ≤ 0.05 * √t := by positivity
            rw [abs_le]
            constructor <;> linarith
          have hκ3 : ∀ t ∈ Set.Icc y Z, Real.log t + 1 ≤ (303 / 10000) * Real.log t ^ 2 := by
            intro t ht
            have ht0 : 0 < t := lt_of_lt_of_le hy0 ht.1
            have hlt : 34 ≤ Real.log t := le_trans hLy34 (Real.log_le_log hy0 ht.1)
            have := mul_le_mul_of_nonneg_left (by linarith : (0 : ℝ) ≤ Real.log t - 34)
              (by linarith : (0 : ℝ) ≤ Real.log t - 34)
            nlinarith
          have h2y : (2 : ℝ) ≤ y := le_trans (by norm_num) hy
          have hstepB := hbr y Z 62e-9 (303 / 10000) h2y hyZ hL0 (by norm_num) hκ3 hθband
          have hsp1 := hsplit ⌊y⌋₊ ⌊Z⌋₊ (Nat.floor_le_floor hyZ)
          have hsp2 := hsplit ⌊Z⌋₊ ⌊E⌋₊ (Nat.floor_le_floor hZE)
          have hsp3 := hsplit ⌊E⌋₊ ⌊X1⌋₊ (Nat.floor_le_floor hEX1)
          -- the error budget
          set L := Real.log y with hL
          set LZ := Real.log Z with hLZ
          have b1 : (2e-8 : ℝ) / LZ ≤ 2e-8 / 43 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLZ43
          have b2 : (2e-8 : ℝ) * (238 / 10000) * (100 - LZ) ≤ 2e-8 * (238 / 10000) * 57 :=
            mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
          have b3 : (62e-9 : ℝ) / LZ ≤ 62e-9 / 43 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLZ43
          have b4 : (62e-9 : ℝ) * (303 / 10000) * (LZ - L) ≤ 62e-9 * (303 / 10000) * (44 - L) :=
            mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
          have hkey : 22358e-12 + 14e-13 + 2e-8 / 100 + 2e-8 / 43 + 2e-8 * (238 / 10000) * 57 +
              62e-9 / 43 + 62e-9 / L + 62e-9 * (303 / 10000) * (44 - L) ≤ 2963e-9 / L := by
            rw [le_div_iff₀ hL0]
            have hcL : 62e-9 / L * L = 62e-9 := div_mul_cancel₀ _ hL0.ne'
            have hexp : (22358e-12 + 14e-13 + 2e-8 / 100 + 2e-8 / 43 + 2e-8 * (238 / 10000) * 57 +
                62e-9 / 43 + 62e-9 / L + 62e-9 * (303 / 10000) * (44 - L)) * L =
                (22358e-12 + 14e-13 + 2e-8 / 100 + 2e-8 / 43 + 2e-8 * (238 / 10000) * 57 +
                62e-9 / 43) * L + 62e-9 / L * L + 62e-9 * (303 / 10000) * (44 - L) * L := by
              ring
            rw [hexp, hcL]
            nlinarith [sq_nonneg (L - 3573 / 100)]
          linarith
  -- from y = n - 1 to n
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (10 : ℕ) ^ 15 ≤ m := by omega
  have hmR : (10 : ℝ) ^ 15 ≤ (m : ℝ) := by exact_mod_cast hm
  have hc := core (m : ℝ) hmR
  rw [Nat.floor_natCast] at hc
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by norm_num) hmR
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hn0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  set Lm := Real.log (m : ℝ) with hLm
  set Ln := Real.log ((m : ℝ) + 1) with hLn
  have hLm34 : 34 ≤ Lm := by
    rw [hLm, Real.le_log_iff_exp_le hm0]; linarith
  have hLm0 : 0 < Lm := by linarith
  have hd0 : Lm ≤ Ln := Real.log_le_log hm0 (by linarith)
  have hLn0 : 0 < Ln := by linarith
  have hd1 : Ln - Lm ≤ 1 / (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
    rw [Real.log_div hn0.ne' hm0.ne'] at h
    have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
    linarith
  have hinv : 1 / (m : ℝ) ≤ 1e-13 := by
    rw [div_le_iff₀ hm0]
    have h1 : (1 : ℝ) ≤ 1e-13 * (10 : ℝ) ^ 15 := by norm_num
    have h2 : (1e-13 : ℝ) * (10 : ℝ) ^ 15 ≤ 1e-13 * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hmR (by norm_num)
    linarith only [h1, h2]
  have hd : Ln - Lm ≤ 1e-13 := le_trans hd1 hinv
  have hll : Real.log Ln - Real.log Lm ≤ (Ln - Lm) / Lm := by
    have h := Real.log_le_sub_one_of_pos (div_pos hLn0 hLm0)
    rw [Real.log_div hLn0.ne' hLm0.ne'] at h
    have h2 : Ln / Lm - 1 = (Ln - Lm) / Lm := by field_simp
    linarith
  have ha : (Ln - Lm) / Lm ≤ 1e-13 / Lm := div_le_div_of_nonneg_right hd hLm0.le
  have hfin : 1e-13 / Lm + 2963e-9 / Lm ≤ 2964e-9 / Ln := by
    rw [← add_div, div_le_div_iff₀ hLm0 hLn0]
    have h1 := mul_le_mul_of_nonneg_left (show Ln ≤ Lm + 1e-13 by linarith)
      (show (0 : ℝ) ≤ 1e-13 + 2963e-9 by norm_num)
    have h2 : (1e-13 + 2963e-9 : ℝ) * (Lm + 1e-13) =
        (1e-13 + 2963e-9) * Lm + (1e-13 + 2963e-9) * 1e-13 := by ring
    linarith only [h1, h2, hLm34]
  linarith
