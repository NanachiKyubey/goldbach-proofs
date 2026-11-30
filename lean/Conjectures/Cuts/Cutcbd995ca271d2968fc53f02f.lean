import Mathlib
import Conjectures.Goldbach.MertensAbelBridge

open Finset hiding tsum_subtype
open MeasureTheory

/-! Upper Mertens bound on 10^12 < x <= e^100 from three published theorems.

Write S(y) for the sum of 1/p over p <= y and M for the Meissel-Mertens constant.  Abel summation
(Conjectures.Goldbach.MertensAbelBridge) between x and X = e^200 gives

  S(x) - log log x - M = (S(X) - log log X - M) - (theta(X) - X) w(X) + (theta(x) - x) w(x)
                         - int_x^X (theta(t) - t) g(t) dt,

with w(t) = 1/(t log t) and g(t) = (log t + 1)/(t^2 log^2 t).

* Child 1 is Buthe, An analytic method for bounding psi(x), Math. Comp. 87 (2018), 1991-2009,
  Theorem 2, eqs. (1.6) and (1.7), used from x = 1427 on: for 1427 <= x <= 10^19,
  0.05 sqrt x < x - theta(x) <= 1.95 sqrt x.  (The printed lower limit of (1.6) is 1423, but just
  below the prime 1427 one has x - theta(x) = 1.9636 sqrt x, so the child starts at 1427; from there
  the bound holds numerically, with maximum 1.9372 sqrt x up to 2e7, and only x > 10^12 is used.)
  It gives theta(x) <= x for x <= 10^19 and, on [x, 10^19], the integral is at least
  -3.9/(sqrt x log x) >= -3.9e-6/log x (primitive 3.9/(sqrt t log t)).
* Child 2 is Broadbent-Kadiri-Lumley-Ng-Wilk, Sharper bounds for the Chebyshev function theta(x),
  Math. Comp. 90 (2021), 2281-2315, Appendix B.1, Table 8, rows b = 40, 45, 50, 100
  (|psi(x) - x| < eps(b, b') x on [e^b, e^b']).  With psi - theta <= 2 sqrt t log t (Mathlib) it gives
  t - theta(t) <= 1.77e-3 t/log^3 t + 2 sqrt t log t on [10^19, e^200]; that part of the integral is
  at least -1e-8, the endpoint term at e^200 at least -1e-9, and theta(x) - x <= 1.93378e-8 x.
* Child 3 is the right inequality of Axler, New estimates for some functions defined over primes,
  Integers 18 (2018), A52, Proposition 7 (stated for x >= 46909074, B the Mertens constant):
  S(X) <= log log X + M + 1/(20 log^3 X) + 3/(16 log^4 X), used only at X = e^200 (error < 6.4e-9).

Since log x <= 100 every absolute error c is at most 100 c/log x, and the total is below
5.7e-6/log x < 6.836e-6/log x.  The sum over p < ceil(x) is at most S(x). -/

-- child 1 zh: Büthe（2018，Math. Comp. 87，1991–2009）定理 2 的 (1.6)(1.7)，取 x ≥ 1427（原文 (1.6) 印作 1423，但素数 1427 前一点处比值为 1.9636）：对 1427 ≤ x ≤ 10^19，0.05√x < x − θ(x) ≤ 1.95√x。
-- child 1 en: Buthe (2018, Math. Comp. 87, 1991-2009), Theorem 2, (1.6) and (1.7), taken from x = 1427 (the printed limit 1423 of (1.6) fails just below the prime 1427): for 1427 <= x <= 10^19, 0.05 sqrt(x) < x - theta(x) <= 1.95 sqrt(x).
-- child 2 zh: Broadbent–Kadiri–Lumley–Ng–Wilk（2021，Math. Comp. 90，2281–2315）附录 B.1 表 8 的 b = 40、45、50、100 四行：在 [e^40, e^45]、[e^45, e^50]、[e^50, e^100]、[e^100, e^200] 上 |ψ(x) − x| 分别小于 1.93378e-8 x、1.09073e-8 x、1.11990e-9 x、2.45299e-12 x。
-- child 2 en: Broadbent-Kadiri-Lumley-Ng-Wilk (2021, Math. Comp. 90, 2281-2315), Appendix B.1, Table 8, rows b = 40, 45, 50, 100: on [e^40, e^45], [e^45, e^50], [e^50, e^100] and [e^100, e^200], |psi(x) - x| is below 1.93378e-8 x, 1.09073e-8 x, 1.11990e-9 x and 2.45299e-12 x.
-- child 3 zh: Axler（2018，INTEGERS 18，A52，命题 7）右半不等式（原文对 x ≥ 46909074 成立）在 x > 10^15 上的特例：素数倒数和（p ≤ x）不超过 log log x + B 加上 1/(20 log^3 x) + 3/(16 log^4 x)。
-- child 3 en: Axler (2018, INTEGERS 18, A52, Prop. 7), right inequality (stated for x >= 46909074), specialised to x > 10^15: the sum of 1/p over p <= x is at most log log x + B + 1/(20 log^3 x) + 3/(16 log^4 x).

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cutcbd995ca271d2968fc53f02f
    (hButhe : ∀ x : ℝ, (1427 : ℝ) ≤ x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
      (0.05 : ℝ) * √x < x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ (1.95 : ℝ) * √x)
    (hBKLNW : (∀ x : ℝ, Real.exp 40 ≤ x → x ≤ Real.exp 45 →
        |Chebyshev.psi x - x| < (1.93378e-8 : ℝ) * x) ∧
      (∀ x : ℝ, Real.exp 45 ≤ x → x ≤ Real.exp 50 →
        |Chebyshev.psi x - x| < (1.09073e-8 : ℝ) * x) ∧
      (∀ x : ℝ, Real.exp 50 ≤ x → x ≤ Real.exp 100 →
        |Chebyshev.psi x - x| < (1.11990e-9 : ℝ) * x) ∧
      (∀ x : ℝ, Real.exp 100 ≤ x → x ≤ Real.exp 200 →
        |Chebyshev.psi x - x| < (2.45299e-12 : ℝ) * x))
    (hAxler : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1) := by
  dsimp only at hAxler
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hBKLNW
  intro x hx0 hx12 hxE
  -- numerical facts about e
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hexpn (n : ℕ) : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  have hexp_le (n : ℕ) : Real.exp (n : ℝ) ≤ (2.7182818286 : ℝ) ^ n := by
    rw [hexpn]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he1.le n
  have hexp_ge (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    rw [hexpn]; exact pow_le_pow_left₀ (by norm_num) he2.le n
  set Y : ℝ := (10 : ℝ) ^ (19 : ℕ) with hYdef
  set X1 : ℝ := Real.exp 200 with hX1def
  have h40Y : Real.exp 40 ≤ Y := by
    have h := hexp_le 40
    push_cast at h
    exact h.trans (by rw [hYdef]; norm_num)
  have h43Y : Real.exp 43 ≤ Y := by
    have h := hexp_le 43
    push_cast at h
    exact h.trans (by rw [hYdef]; norm_num)
  have hY45 : Y ≤ Real.exp 45 := by
    have h := hexp_ge 45
    push_cast at h
    exact (show Y ≤ (2.7182818283 : ℝ) ^ 45 by rw [hYdef]; norm_num).trans h
  have hYX1 : Y ≤ X1 := hY45.trans (Real.exp_le_exp.mpr (by norm_num))
  have hxX1 : x ≤ X1 := hxE.trans (Real.exp_le_exp.mpr (by norm_num))
  have hx2 : (2 : ℝ) ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ 12 by norm_num]
  have hx1427 : (1427 : ℝ) ≤ x := by linarith [show (1427 : ℝ) ≤ 10 ^ 12 by norm_num]
  have hLx0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLx100 : Real.log x ≤ 100 := by
    have h := Real.log_le_log hx0 hxE
    rwa [Real.log_exp] at h
  have hsx : (10 : ℝ) ^ 6 ≤ √x := by
    rw [show (10 : ℝ) ^ 6 = √((10 : ℝ) ^ 12) by
      rw [show (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 6) ^ 2 by ring]
      exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hx12.le
  have hlogY (t : ℝ) (ht : Y ≤ t) : 43 ≤ Real.log t := by
    have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 43) (h43Y.trans ht)
    exact (Real.le_log_iff_exp_le htpos).mpr (h43Y.trans ht)
  have hsqrtY (t : ℝ) (ht : Y ≤ t) : (3e9 : ℝ) ≤ √t := by
    rw [show (3e9 : ℝ) = √((3e9 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (le_trans (by rw [hYdef]; norm_num) ht)
  -- the Mertens-sum objects
  let θ := GoldbachMertensSum.theta
  let w := GoldbachMertensSum.w
  let g := GoldbachMertensSum.g
  have hθ (t : ℝ) : θ t = Chebyshev.theta t := by
    have hset : Icc 1 ⌊t⌋₊ = Ioc 0 ⌊t⌋₊ := by
      ext p
      simp only [mem_Icc, mem_Ioc]
      omega
    simp only [θ, GoldbachMertensSum.theta, Chebyshev.theta, hset]
  have hInt (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => (θ t - t) * g t) volume a b := by
    have h1 : IntervalIntegrable (fun t => θ t * g t) volume a b :=
      GoldbachMertensSum.theta_mul_g_integrable ha hab
    have h2 : IntervalIntegrable (fun t : ℝ => t * g t) volume a b :=
      GoldbachMertensSmooth.baseline_integrable ha hab
    simpa only [sub_mul] using h1.sub h2
  -- child 2 turned into a single envelope on [10^19, e^200]
  have hconv (t ε b : ℝ) (ht : 0 < t) (hL : 0 < Real.log t) (hb : Real.log t ≤ b)
      (hc : ε * b ^ 3 ≤ 1.77e-3) (hε : 0 ≤ ε) (h : |Chebyshev.psi t - t| < ε * t) :
      |Chebyshev.psi t - t| ≤ 1.77e-3 * t / Real.log t ^ 3 := by
    rw [le_div_iff₀ (pow_pos hL 3)]
    have h3 : Real.log t ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hL.le hb 3
    calc |Chebyshev.psi t - t| * Real.log t ^ 3 ≤ (ε * t) * Real.log t ^ 3 :=
          mul_le_mul_of_nonneg_right h.le (by positivity)
      _ ≤ (ε * t) * b ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (ε * b ^ 3) * t := by ring
      _ ≤ 1.77e-3 * t := mul_le_mul_of_nonneg_right hc ht.le
  have hpsi (t : ℝ) (h1 : Y ≤ t) (h2 : t ≤ X1) :
      |Chebyshev.psi t - t| ≤ 1.77e-3 * t / Real.log t ^ 3 ∧
      |Chebyshev.psi t - t| < 1.93378e-8 * t := by
    have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 40) (h40Y.trans h1)
    have hL := hlogY t h1
    have hL0 : 0 < Real.log t := by linarith
    have hlog_le (b : ℝ) (h : t ≤ Real.exp b) : Real.log t ≤ b := by
      have h' := Real.log_le_log htpos h
      rwa [Real.log_exp] at h'
    by_cases c45 : t ≤ Real.exp 45
    · have h := hR1 t (h40Y.trans h1) c45
      exact ⟨hconv t _ 45 htpos hL0 (hlog_le 45 c45) (by norm_num) (by norm_num) h, h⟩
    push Not at c45
    by_cases c50 : t ≤ Real.exp 50
    · have h := hR2 t c45.le c50
      exact ⟨hconv t _ 50 htpos hL0 (hlog_le 50 c50) (by norm_num) (by norm_num) h,
        h.trans_le (mul_le_mul_of_nonneg_right (by norm_num) htpos.le)⟩
    push Not at c50
    by_cases c100 : t ≤ Real.exp 100
    · have h := hR3 t c50.le c100
      exact ⟨hconv t _ 100 htpos hL0 (hlog_le 100 c100) (by norm_num) (by norm_num) h,
        h.trans_le (mul_le_mul_of_nonneg_right (by norm_num) htpos.le)⟩
    push Not at c100
    have h := hR4 t c100.le h2
    exact ⟨hconv t _ 200 htpos hL0 (hlog_le 200 h2) (by norm_num) (by norm_num) h,
      h.trans_le (mul_le_mul_of_nonneg_right (by norm_num) htpos.le)⟩
  have hlow2 (t : ℝ) (h1 : Y ≤ t) (h2 : t ≤ X1) :
      t - Chebyshev.theta t ≤ 1.77e-3 * t / Real.log t ^ 3 + 2 * √t * Real.log t := by
    have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 40) (h40Y.trans h1)
    have hp := (hpsi t h1 h2).1
    have hpt := Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ t by linarith [Real.add_one_le_exp (40 : ℝ), h40Y])
    have hn := neg_abs_le (Chebyshev.psi t - t)
    linarith
  -- piece 1: [a, b] inside [x, 10^19], child 1
  have hpiece1 (a b : ℝ) (ha : x ≤ a) (hab : a ≤ b) (hb : b ≤ Y) :
      -((3.9 : ℝ) / (√a * Real.log a)) ≤ ∫ t in a..b, (θ t - t) * g t := by
    have ha2 : 2 ≤ a := hx2.trans ha
    have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t ∧ 0 < Real.log t :=
      ⟨by linarith [ht.1], Real.log_pos (by linarith [ht.1])⟩
    let k := fun t : ℝ => -((1.95 : ℝ) * (Real.log t + 2) / (t * √t * Real.log t ^ 2))
    have hderiv (t : ℝ) (ht : t ∈ Set.uIcc a b) :
        HasDerivAt (fun y : ℝ => (3.9 : ℝ) / (√y * Real.log y)) (k t) t := by
      rw [Set.uIcc_of_le hab] at ht
      obtain ⟨h0, hL⟩ := hpos t ht
      have ht0 : t ≠ 0 := h0.ne'
      have hs : 0 < √t := Real.sqrt_pos.mpr h0
      have hD : √t * Real.log t ≠ 0 := (mul_pos hs hL).ne'
      have h := (hasDerivAt_const t (3.9 : ℝ)).div (hasDerivAt_sqrt_mul_log ht0) hD
      convert h using 1
      simp only [k]
      rw [mul_pow, Real.sq_sqrt h0.le]
      field_simp
      ring
    have hk : ContinuousOn k (Set.Icc a b) := by
      intro t ht
      obtain ⟨h0, hL⟩ := hpos t ht
      have ht0 : t ≠ 0 := h0.ne'
      have hden : t * √t * Real.log t ^ 2 ≠ 0 := by
        have := Real.sqrt_pos.mpr h0
        positivity
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hIntK : IntervalIntegrable k volume a b := hk.intervalIntegrable_of_Icc hab
    have hmaj (t : ℝ) (ht : t ∈ Set.Icc a b) : k t ≤ (θ t - t) * g t := by
      obtain ⟨h0, hL⟩ := hpos t ht
      have hB := (hButhe t (hx1427.trans (ha.trans ht.1)) (ht.2.trans hb)).2
      have hs : √t * √t = t := Real.mul_self_sqrt h0.le
      have hsp : 0 < √t := Real.sqrt_pos.mpr h0
      have hg0 : 0 ≤ g t := by
        change 0 ≤ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)
        positivity
      have e1 : √t / t ^ 2 = 1 / (t * √t) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc √t * (t * √t) = t * (√t * √t) := by ring
          _ = 1 * t ^ 2 := by rw [hs]; ring
      have hstep1 : -((1.95 : ℝ) * √t * g t) ≤ (θ t - t) * g t := by
        have hm := mul_le_mul_of_nonneg_right
          (show -((1.95 : ℝ) * √t) ≤ Chebyshev.theta t - t by linarith) hg0
        rw [hθ]
        linarith
      have hstep2 : (1.95 : ℝ) * √t * g t ≤
          (1.95 : ℝ) * (Real.log t + 2) / (t * √t * Real.log t ^ 2) := by
        have hgt : g t = (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) := rfl
        have e2 : (1.95 : ℝ) * √t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) =
            ((1.95 : ℝ) * (Real.log t + 1) / Real.log t ^ 2) * (√t / t ^ 2) := by ring
        have e3 : (1.95 : ℝ) * (Real.log t + 2) / (t * √t * Real.log t ^ 2) =
            ((1.95 : ℝ) * (Real.log t + 2) / Real.log t ^ 2) * (1 / (t * √t)) := by ring
        rw [hgt, e2, e3, e1]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      change -((1.95 : ℝ) * (Real.log t + 2) / (t * √t * Real.log t ^ 2)) ≤ _
      linarith
    have hI := intervalIntegral.integral_mono_on hab hIntK (hInt a b ha2 hab) hmaj
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hIntK] at hI
    have hb0 : 0 ≤ (3.9 : ℝ) / (√b * Real.log b) := by
      have := Real.log_pos (show (1 : ℝ) < b by linarith)
      positivity
    linarith
  -- piece 2: [a, b] inside [10^19, e^200], child 2
  have hpiece2 (a b : ℝ) (ha : Y ≤ a) (hab : a ≤ b) (hb : b ≤ X1) :
      -((1.77e-3 : ℝ) / (3 * Real.log a ^ 3) + (1.77e-3 : ℝ) / (4 * Real.log a ^ 4) +
        (4.2 : ℝ) / √a) ≤ ∫ t in a..b, (θ t - t) * g t := by
    have ha2 : 2 ≤ a := by
      have := Real.add_one_le_exp (40 : ℝ)
      linarith
    have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t ∧ 43 ≤ Real.log t :=
      ⟨by linarith [ht.1], hlogY t (ha.trans ht.1)⟩
    let k := fun t : ℝ =>
      -((1.77e-3 : ℝ) * (Real.log t + 1) / (t * Real.log t ^ 5) + (2.1 : ℝ) / (t * √t))
    have hderiv (t : ℝ) (ht : t ∈ Set.uIcc a b) :
        HasDerivAt (fun y : ℝ => (1.77e-3 : ℝ) / (3 * Real.log y ^ 3) +
          (1.77e-3 : ℝ) / (4 * Real.log y ^ 4) + (4.2 : ℝ) / √y) (k t) t := by
      rw [Set.uIcc_of_le hab] at ht
      obtain ⟨h0, hL43⟩ := hpos t ht
      have hL : 0 < Real.log t := by linarith
      have ht0 : t ≠ 0 := h0.ne'
      have hs : 0 < √t := Real.sqrt_pos.mpr h0
      have hl := Real.hasDerivAt_log ht0
      have h3 : HasDerivAt (fun y : ℝ => 3 * Real.log y ^ 3)
          (3 * (3 * Real.log t ^ 2 * t⁻¹)) t := by
        simpa using (hl.pow 3).const_mul (3 : ℝ)
      have h4 : HasDerivAt (fun y : ℝ => 4 * Real.log y ^ 4)
          (4 * (4 * Real.log t ^ 3 * t⁻¹)) t := by
        simpa using (hl.pow 4).const_mul (4 : ℝ)
      have hA := (hasDerivAt_const t (1.77e-3 : ℝ)).div h3 (by positivity)
      have hB := (hasDerivAt_const t (1.77e-3 : ℝ)).div h4 (by positivity)
      have hC := (hasDerivAt_const t (4.2 : ℝ)).div (Real.hasDerivAt_sqrt ht0) hs.ne'
      convert (hA.add hB).add hC using 1
      simp only [k]
      rw [Real.sq_sqrt h0.le]
      field_simp
      ring
    have hk : ContinuousOn k (Set.Icc a b) := by
      intro t ht
      obtain ⟨h0, hL43⟩ := hpos t ht
      have hL : 0 < Real.log t := by linarith
      have ht0 : t ≠ 0 := h0.ne'
      have hden1 : t * Real.log t ^ 5 ≠ 0 := by positivity
      have hden2 : t * √t ≠ 0 := by
        have := Real.sqrt_pos.mpr h0
        positivity
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hIntK : IntervalIntegrable k volume a b := hk.intervalIntegrable_of_Icc hab
    have hmaj (t : ℝ) (ht : t ∈ Set.Icc a b) : k t ≤ (θ t - t) * g t := by
      obtain ⟨h0, hL43⟩ := hpos t ht
      have hL : 0 < Real.log t := by linarith
      have hlo := hlow2 t (ha.trans ht.1) (ht.2.trans hb)
      have hs : √t * √t = t := Real.mul_self_sqrt h0.le
      have hsp : 0 < √t := Real.sqrt_pos.mpr h0
      have hg0 : 0 ≤ g t := by
        change 0 ≤ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)
        positivity
      have e1 : √t / t ^ 2 = 1 / (t * √t) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc √t * (t * √t) = t * (√t * √t) := by ring
          _ = 1 * t ^ 2 := by rw [hs]; ring
      have hstep1 : -((1.77e-3 * t / Real.log t ^ 3 + 2 * √t * Real.log t) * g t) ≤
          (θ t - t) * g t := by
        have hm := mul_le_mul_of_nonneg_right
          (show -(1.77e-3 * t / Real.log t ^ 3 + 2 * √t * Real.log t) ≤
            Chebyshev.theta t - t by linarith) hg0
        rw [hθ]
        linarith
      have hgt : g t = (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) := rfl
      have e2 : (1.77e-3 * t / Real.log t ^ 3 + 2 * √t * Real.log t) * g t =
          (1.77e-3 : ℝ) * (Real.log t + 1) / (t * Real.log t ^ 5) +
            (2 * (Real.log t + 1) / Real.log t) * (√t / t ^ 2) := by
        rw [hgt]
        field_simp
      have hstep2 : (2 * (Real.log t + 1) / Real.log t) * (√t / t ^ 2) ≤ (2.1 : ℝ) / (t * √t) := by
        rw [e1, show (2.1 : ℝ) / (t * √t) = 2.1 * (1 / (t * √t)) by ring]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ hL]
        linarith
      change -((1.77e-3 : ℝ) * (Real.log t + 1) / (t * Real.log t ^ 5) + (2.1 : ℝ) / (t * √t)) ≤ _
      rw [e2] at hstep1
      linarith
    have hI := intervalIntegral.integral_mono_on hab hIntK (hInt a b ha2 hab) hmaj
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hIntK] at hI
    have hb0 : 0 ≤ (1.77e-3 : ℝ) / (3 * Real.log b ^ 3) + (1.77e-3 : ℝ) / (4 * Real.log b ^ 4) +
        (4.2 : ℝ) / √b := by
      have := hlogY b (ha.trans hab)
      have := Real.sqrt_nonneg b
      have : 0 < Real.log b := by linarith
      positivity
    linarith
  have hG2 (t : ℝ) (ht : Y ≤ t) :
      (1.77e-3 : ℝ) / (3 * Real.log t ^ 3) + (1.77e-3 : ℝ) / (4 * Real.log t ^ 4) +
        (4.2 : ℝ) / √t ≤ 1e-8 := by
    have hL := hlogY t ht
    have hs := hsqrtY t ht
    have h1 : (1.77e-3 : ℝ) / (3 * Real.log t ^ 3) ≤ 1.77e-3 / (3 * 43 ^ 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by have := pow_le_pow_left₀ (by norm_num) hL 3; linarith)
    have h2 : (1.77e-3 : ℝ) / (4 * Real.log t ^ 4) ≤ 1.77e-3 / (4 * 43 ^ 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by have := pow_le_pow_left₀ (by norm_num) hL 4; linarith)
    have h3 : (4.2 : ℝ) / √t ≤ 4.2 / 3e9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
    have h4 : (1.77e-3 : ℝ) / (3 * 43 ^ 3) + 1.77e-3 / (4 * 43 ^ 4) + 4.2 / 3e9 ≤ 1e-8 := by
      norm_num
    linarith
  -- the integral over [x, e^200]
  have hIntBound : -(3.9e-6 / Real.log x + 1e-8) ≤ ∫ t in x..X1, (θ t - t) * g t := by
    have hG1 : (3.9 : ℝ) / (√x * Real.log x) ≤ 3.9e-6 / Real.log x := by
      rw [div_le_div_iff₀ (by positivity) hLx0]
      have := mul_le_mul_of_nonneg_right hsx hLx0.le
      linarith
    by_cases hxY : x ≤ Y
    · have h1 := hpiece1 x Y le_rfl hxY le_rfl
      have h2 := hpiece2 Y X1 le_rfl hYX1 le_rfl
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hInt x Y hx2 hxY) (hInt Y X1 (hx2.trans hxY) hYX1)
      have h3 := hG2 Y le_rfl
      rw [← hadd]
      linarith
    · push Not at hxY
      have h2 := hpiece2 x X1 hxY.le hxX1 le_rfl
      have h3 := hG2 x hxY.le
      have : 0 ≤ 3.9e-6 / Real.log x := by positivity
      linarith
  -- the endpoint e^200
  have hlX1 : Real.log X1 = 200 := Real.log_exp 200
  have hX1pos : 0 < X1 := Real.exp_pos 200
  have hEnd : -(1e-9 : ℝ) ≤ (θ X1 - X1) * w X1 := by
    have hlo := hlow2 X1 hYX1 le_rfl
    rw [hlX1] at hlo
    have hsX := hsqrtY X1 hYX1
    have hss : √X1 * √X1 = X1 := Real.mul_self_sqrt hX1pos.le
    have hw : w X1 = 1 / (X1 * 200) := by
      change 1 / (X1 * Real.log X1) = _
      rw [hlX1]
    rw [hw, hθ]
    have key : X1 - Chebyshev.theta X1 ≤ 2e-7 * X1 := by
      have h1 : (1.77e-3 : ℝ) * X1 / 200 ^ 3 ≤ 1e-9 * X1 := by
        rw [div_le_iff₀ (by norm_num)]
        have := hX1pos.le
        norm_num
        linarith
      have h2 : 2 * √X1 * 200 ≤ 1.5e-7 * X1 := by
        have h := mul_le_mul_of_nonneg_left hsX (Real.sqrt_nonneg X1)
        have h' := Real.sqrt_nonneg X1
        linarith
      linarith
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  -- the upper bound at x
  have hUp : (θ x - x) * w x ≤ 1.93378e-8 / Real.log x := by
    have hup : Chebyshev.theta x - x ≤ 1.93378e-8 * x := by
      by_cases hxY : x ≤ Y
      · have h := (hButhe x hx1427 hxY).1
        have : 0 ≤ (0.05 : ℝ) * √x := by positivity
        linarith
      · push Not at hxY
        have h := (hpsi x hxY.le hxX1).2
        have h' := le_abs_self (Chebyshev.psi x - x)
        have h'' := Chebyshev.theta_le_psi x
        linarith
    have hw : w x = 1 / (x * Real.log x) := rfl
    rw [hw, hθ, mul_one_div, div_le_div_iff₀ (by positivity) hLx0]
    have := mul_le_mul_of_nonneg_right hup hLx0.le
    linarith
  -- Axler at e^200
  have hAx := hAxler X1 (lt_of_lt_of_le (by rw [hYdef]; norm_num) hYX1)
  have hErrA : (1 : ℝ) / ((20 : ℝ) * Real.log X1 ^ (3 : ℕ)) +
      (3 : ℝ) / ((16 : ℝ) * Real.log X1 ^ (4 : ℕ)) ≤ 6.4e-9 := by
    rw [hlX1]; norm_num
  -- Abel summation between x and e^200
  have hsub : ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.range_mono (Nat.ceil_le_floor_add_one x)))
      (fun i _ _ => by positivity)
  have hsplit : ∑ p ∈ Finset.range (⌊X1⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) +
      ∑ p ∈ (Ioc ⌊x⌋₊ ⌊X1⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hle : ⌊x⌋₊ ≤ ⌊X1⌋₊ := Nat.floor_mono hxX1
    have he : range (⌊X1⌋₊ + 1) = range (⌊x⌋₊ + 1) ∪ Ioc ⌊x⌋₊ ⌊X1⌋₊ := by
      ext p
      simp only [mem_union, mem_range, mem_Ioc]
      omega
    have hd : Disjoint (range (⌊x⌋₊ + 1)) (Ioc ⌊x⌋₊ ⌊X1⌋₊) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      simp only [mem_range, mem_Ioc] at hp hq
      omega
    rw [he, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd)]
  have hA := GoldbachMertensSum.abel_reciprocal_sum hx2 hxX1
  change _ = θ X1 * w X1 - θ x * w x + ∫ t in x..X1, θ t * g t at hA
  have hB : X1 * w X1 - x * w x + (∫ t in x..X1, t * g t) =
      Real.log (Real.log X1) - Real.log (Real.log x) := GoldbachMertensSmooth.baseline hx2 hxX1
  have hThetaInt : IntervalIntegrable (fun t => θ t * g t) volume x X1 :=
    GoldbachMertensSum.theta_mul_g_integrable hx2 hxX1
  have hIdInt : IntervalIntegrable (fun t : ℝ => t * g t) volume x X1 :=
    GoldbachMertensSmooth.baseline_integrable hx2 hxX1
  have hSub : (∫ t in x..X1, (θ t - t) * g t) =
      (∫ t in x..X1, θ t * g t) - ∫ t in x..X1, t * g t := by
    simp only [sub_mul]
    exact intervalIntegral.integral_sub hThetaInt hIdInt
  -- budget
  have hu : (1 / 100 : ℝ) ≤ (Real.log x)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hLx0 hLx100
  simp only [sub_mul] at hEnd hUp
  simp only [div_eq_mul_inv] at hIntBound hUp
  rw [div_eq_mul_inv (6836e-9 : ℝ) (Real.log x)]
  linarith
