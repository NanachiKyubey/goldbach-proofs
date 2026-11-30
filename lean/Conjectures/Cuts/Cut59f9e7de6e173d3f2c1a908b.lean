import Mathlib
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.ExplicitPsiSubTheta

/- Parent: L-goldbach-cut-b3a0b2c9e9f2a81af9c56ab6 (Mertens upper bound with error 6836e-9 / log x on
   the band 10^15 < x <= 10^19, sum over primes below ceil x).
   Inputs, all published:
   (1) Axler, Integers 18 (2018), paper A52, Proposition 7, right-hand inequality (valid for every
       x at least 46909074), in the form already used as child 1 of cut a848b96d (x above 10^15);
       it is applied once, at X1 = e^100.
   (2) Broadbent, Kadiri, Lumley, Ng, Wilk, Math. Comp. 90 (2021) 2281-2315, Appendix B, Table 8,
       rows b = 40, 45, 50: |psi(x) - x| < 1.93378e-8 x on [e^40, e^100] (existing node).
   (3) Buethe, An analytic method for bounding psi(x), Math. Comp. 87 (2018) 1991-2009,
       Theorem 2, (1.6) and (1.7): 0.05 sqrt x < x - theta(x) <= 1.95 sqrt x for
       1423 <= x <= 10^19, restricted to 10^15 <= x <= 10^19.
   Proof (elementary transfer): two Abel summation steps with the verified module
   MertensAbelBridge. On [x, 10^19] Buethe gives |theta t - t| <= 1.95 sqrt t <= 6.2e-8 t
   (sqrt t >= 3.15e7); on [10^19, e^100] BKLNW plus the verified bound
   psi - theta <= log 4 sqrt t + 2 t^(1/3) log t gives |theta t - t| <= 2e-8 t. Subtracting
   both Abel pieces from Axler at e^100 leaves a total error of at most 1.06e-7, while
   6836e-9 / log x is at least 1.55e-7 for log x <= 44. The ceiling in the parent only drops
   terms. -/

-- child 1 zh: Axler (2018, INTEGERS 18, A52, 命题 7) 右半不等式 (原文对 x ≥ 46909074 成立) 在 x > 10^15 上的特例: 素数倒数和 (p ≤ x) 不超过 log log x + B 加上 1/(20 log^3 x) + 3/(16 log^4 x)。
-- child 1 en: Axler (2018, INTEGERS 18, A52, Prop. 7), right inequality (stated for x >= 46909074), specialised to x > 10^15: the sum of 1/p over p <= x is at most log log x + B + 1/(20 log^3 x) + 3/(16 log^4 x).
-- child 2 zh: Broadbent–Kadiri–Lumley–Ng–Wilk 2021（Math. Comp. 90）附录 B 表 8 中 b = 40、45、50 三行（取其中最大的 ε = 1.93378e-8）：对 e^40 ≤ x ≤ e^100，|ψ(x) − x| < 1.93378e-8·x。
-- child 2 en: Broadbent-Kadiri-Lumley-Ng-Wilk 2021 (Math. Comp. 90), Appendix B, Table 8, rows b = 40, 45, 50 (using the largest of their values, 1.93378e-8): for e^40 <= x <= e^100, |psi(x) - x| < 1.93378e-8 x.
-- child 3 zh: Büthe（2018，Math. Comp. 87，1991–2009）定理 2 的 (1.6) 与 (1.7) 在 10^15 ≤ x ≤ 10^19 上：0.05·√x < x − θ(x) ≤ 1.95·√x。
-- child 3 en: Buethe (2018, Math. Comp. 87, 1991-2009), Theorem 2, (1.6) and (1.7), on 10^15 <= x <= 10^19: 0.05 sqrt x < x - theta(x) <= 1.95 sqrt x.

set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Cut59f9e7de6e173d3f2c1a908b
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)))))
    (h₂ : ∀ x : ℝ, Real.exp (40 : ℝ) ≤ x → x ≤ Real.exp (100 : ℝ) →
      |Chebyshev.psi x - x| < 1.93378e-8 * x)
    (h₃ : ∀ x : ℝ, (10 : ℝ) ^ (15 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
      0.05 * √x < x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.95 * √x) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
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
  have he43 : Real.exp 43 ≤ (10 : ℝ) ^ 19 := by
    have h1 : Real.exp 43 = Real.exp 1 ^ 43 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : Real.exp 1 ^ 43 ≤ (2.7182818286 : ℝ) ^ 43 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 43
    have h3 : (2.7182818286 : ℝ) ^ 43 ≤ (10 : ℝ) ^ 19 := by norm_num
    linarith
  have he40 : Real.exp 40 ≤ (10 : ℝ) ^ 19 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) he43
  have hlogE100 : Real.log (Real.exp 100) = 100 := Real.log_exp _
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
  -- one Abel summation step on [a, b], lower side
  have hbrL : ∀ a b c κ : ℝ, 2 ≤ a → a ≤ b → 0 < Real.log a → 0 ≤ c →
      (∀ t ∈ Set.Icc a b, Real.log t + 1 ≤ κ * Real.log t ^ 2) →
      (∀ t ∈ Set.Icc a b,
        |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ c * t) →
      Real.log (Real.log b) - Real.log (Real.log a) -
          (c / Real.log b + c / Real.log a + c * κ * (Real.log b - Real.log a)) ≤
        ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    intro a b c κ h2a hab hla hc hκ hθ
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hlb : 0 < Real.log b := lt_of_lt_of_le hla (Real.log_le_log ha0 hab)
    have hpos : ∀ t ∈ Set.Icc a b, 0 < t ∧ 0 < Real.log t := fun t ht =>
      ⟨lt_of_lt_of_le ha0 ht.1, lt_of_lt_of_le hla (Real.log_le_log ha0 ht.1)⟩
    have hcont : ContinuousOn (fun t : ℝ => c * t) (Set.Icc a b) := by fun_prop
    have hB := Conjectures.Goldbach.MertensAbelBridge a b (fun t => c * t) h2a hab hcont hθ
    beta_reduce at hB
    have hB1 := (abs_le.mp hB).1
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
    rw [e1, e2] at hB1
    linarith
  -- the main estimate
  intro x hx15 hx19
  have hx0 : 0 < x := lt_trans (by norm_num) hx15
  have hL34 : 34 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith
  have hL44 : Real.log x ≤ 44 := by
    rw [Real.log_le_iff_le_exp hx0]; linarith
  have hL0 : 0 < Real.log x := by linarith
  set Y := (10 : ℝ) ^ 19 with hY
  set X1 := Real.exp 100 with hX1
  have hY0 : (0 : ℝ) < Y := by positivity
  have hLY43 : 43 ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]; exact he43
  have hLY44 : Real.log Y ≤ 44 := by
    rw [Real.log_le_iff_le_exp hY0]; exact he44
  have hYX1 : Y ≤ X1 := by
    have : Real.exp 44 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  -- Axler at X1 = e^100
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he50 : (2 : ℝ) ^ 50 ≤ Real.exp 50 := by
    have h : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]; exact pow_le_pow_left₀ (by norm_num) he1 50
  have hX15 : (10 : ℝ) ^ 15 < X1 := by
    have h1 : Real.exp 100 = Real.exp 50 * Real.exp 50 := by rw [← Real.exp_add]; norm_num
    have h2 : (2 : ℝ) ^ 50 * 2 ^ 50 ≤ Real.exp 50 * Real.exp 50 := by
      have h0 : (0 : ℝ) ≤ 2 ^ 50 := by positivity
      exact mul_le_mul he50 he50 h0 (le_trans h0 he50)
    have h3 : (10 : ℝ) ^ 15 < (2 : ℝ) ^ 50 * 2 ^ 50 := by norm_num
    rw [hX1, h1]; linarith
  have hAX := h₁ X1 hX15
  rw [hlogE100] at hAX
  have hAx : (1 : ℝ) / ((20 : ℝ) * (100 : ℝ) ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * (100 : ℝ) ^ (4 : ℕ)) ≤
      51875e-12 := by norm_num
  -- theta error on [x, Y] from Buethe
  have hθ1 : ∀ t ∈ Set.Icc x Y,
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ 6.2e-8 * t := by
    intro t ht
    have ht15 : (10 : ℝ) ^ 15 ≤ t := le_trans hx15.le ht.1
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    rw [hθeq t]
    obtain ⟨hlo, hhi⟩ := h₃ t ht15 ht.2
    have hsq : (3.15e7 : ℝ) ≤ √t := by
      apply Real.le_sqrt_of_sq_le
      have : ((3.15e7 : ℝ)) ^ 2 ≤ (10 : ℝ) ^ 15 := by norm_num
      linarith
    have hsqrt0 : 0 ≤ √t := Real.sqrt_nonneg t
    have htt : √t * √t = t := Real.mul_self_sqrt ht0.le
    have a2 : (1.95 : ℝ) ≤ 6.2e-8 * √t := by linarith
    have a3 := mul_le_mul_of_nonneg_right a2 hsqrt0
    have a4 : 6.2e-8 * √t * √t = 6.2e-8 * t := by rw [mul_assoc, htt]
    have a5 : (0 : ℝ) ≤ 0.05 * √t := by positivity
    rw [abs_le]
    constructor <;> linarith
  -- theta error on [Y, X1] from BKLNW and psi - theta
  have hθ2 : ∀ t ∈ Set.Icc Y X1,
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ 2e-8 * t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hY0 ht.1
    rw [hθeq t]
    have hte : Real.exp 40 ≤ t := le_trans he40 ht.1
    have hlogt : Real.log t ≤ 132 := by
      have : Real.log t ≤ 100 := by
        rw [← hlogE100]; exact Real.log_le_log ht0 ht.2
      linarith
    have hpsi := abs_lt.mp (h₂ t hte ht.2)
    have hpt := hptSmall t ht.1 hlogt
    have hle := Chebyshev.theta_le_psi t
    rw [abs_le]
    constructor <;> linarith
  have hκ1 : ∀ t ∈ Set.Icc x Y, Real.log t + 1 ≤ (31 / 1000) * Real.log t ^ 2 := by
    intro t ht
    have hlt : 34 ≤ Real.log t := le_trans hL34 (Real.log_le_log hx0 ht.1)
    have := mul_le_mul_of_nonneg_left (by linarith : (0 : ℝ) ≤ Real.log t - 34)
      (by linarith : (0 : ℝ) ≤ Real.log t - 34)
    nlinarith
  have hκ2 : ∀ t ∈ Set.Icc Y X1, Real.log t + 1 ≤ (264 / 10000) * Real.log t ^ 2 := by
    intro t ht
    have hlt : 39 ≤ Real.log t := by
      have := Real.log_le_log hY0 ht.1
      linarith
    have := mul_le_mul_of_nonneg_left (by linarith : (0 : ℝ) ≤ Real.log t - 39)
      (by linarith : (0 : ℝ) ≤ Real.log t - 39)
    nlinarith
  have h2x : (2 : ℝ) ≤ x := by linarith [show (2 : ℝ) ≤ (10 : ℝ) ^ 15 by norm_num]
  have hxY : x ≤ Y := hx19
  have h2Y : (2 : ℝ) ≤ Y := by rw [hY]; norm_num
  have hLY0 : 0 < Real.log Y := by linarith
  have hstep1 := hbrL x Y 6.2e-8 (31 / 1000) h2x hxY hL0 (by norm_num) hκ1 hθ1
  have hstep2 := hbrL Y X1 2e-8 (264 / 10000) h2Y hYX1 hLY0 (by norm_num) hκ2 hθ2
  rw [hlogE100] at hstep2
  have hsp1 := hsplit ⌊x⌋₊ ⌊Y⌋₊ (Nat.floor_le_floor hxY)
  have hsp2 := hsplit ⌊Y⌋₊ ⌊X1⌋₊ (Nat.floor_le_floor hYX1)
  -- the ceiling only drops terms
  have hceil : (∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (Nat.ceil_le_floor_add_one x))
    · intro p _ _; positivity
  -- numerical bookkeeping
  have n1 : (6.2e-8 : ℝ) / Real.log Y ≤ 6.2e-8 / 43 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLY43
  have n2 : (6.2e-8 : ℝ) / Real.log x ≤ 6.2e-8 / 34 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL34
  have n3 : (6.2e-8 : ℝ) * (31 / 1000) * (Real.log Y - Real.log x) ≤ 6.2e-8 * (31 / 1000) * 10 :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have n4 : (2e-8 : ℝ) / Real.log Y ≤ 2e-8 / 43 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLY43
  have n5 : (2e-8 : ℝ) * (264 / 10000) * (100 - Real.log Y) ≤ 2e-8 * (264 / 10000) * 57 :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have n6 : (6836e-9 : ℝ) / 44 ≤ 6836e-9 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) hL0 hL44
  have n7 : (51875e-12 : ℝ) + 6.2e-8 / 43 + 6.2e-8 / 34 + 6.2e-8 * (31 / 1000) * 10 +
      2e-8 / 100 + 2e-8 / 43 + 2e-8 * (264 / 10000) * 57 ≤ 6836e-9 / 44 := by
    norm_num
  linarith
