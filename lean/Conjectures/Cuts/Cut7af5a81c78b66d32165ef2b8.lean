import Mathlib
import Conjectures.Goldbach.MertensAbelBridge

/- Parent: L-goldbach-cut-ce85517f (Mertens lower bound with error 2964e-9 / log x on the band
   e^100 < x, log x at most 132, the residual left by cut 09e169de).
   Inputs:
   (1) Axler, New estimates for some functions defined over primes, Integers 18 (2018), paper A52,
       Proposition 7, left-hand inequality (valid for every x above 1), in the form already used as
       child 1 of cut 09e169de; it is applied once, at X1 = e^132.
   (2) Broadbent, Kadiri, Lumley, Ng, Wilk, Sharper bounds for the Chebyshev function theta(x),
       Math. Comp. 90 (2021) 2281-2315, Appendix B, Table 8, row b = 100 (b prime = 200):
       |psi(x) - x| < 2.45299e-12 x for e^100 <= x <= e^200.
   Proof: psi - theta is at most 2 sqrt t log t (Mathlib), which is below 1e-12 t for t at least
   e^100, so |theta t - t| <= 4e-12 t on [x, X1]. The verified Abel summation module
   MertensAbelBridge then bounds the prime reciprocal sum over (x, X1] by
   log log X1 - log log x plus 4e-12 (1/132 + 1/log x) plus the integral of
   4e-12 (log t + 1)/(t log^2 t), which is at most 4e-12 * 0.0101 * (132 - log x).
   Subtracting from Axler at X1 leaves an error of at most 2.2358e-8 + 1.4e-12, below
   2964e-9 / 132 = 2.24545e-8. The ceiling in the parent costs at most one term 1/floor(x). -/

-- child 1 zh: Axler (2018, INTEGERS 18, A52, 命题 7) 左半不等式在 x > e^100 上的特例: 素数倒数和 (p ≤ x) 不小于 log log x + B 减去 1/(20 log^3 x) + 3/(16 log^4 x)。
-- child 1 en: Axler (2018, INTEGERS 18, A52, Prop. 7), left inequality, specialised to x > e^100: the sum of 1/p over p <= x is at least log log x + B - (1/(20 log^3 x) + 3/(16 log^4 x)).
-- child 2 zh: Broadbent–Kadiri–Lumley–Ng–Wilk 2021（Math. Comp. 90）附录 B 表 8 中 b = 100 一行：对 e^100 ≤ x ≤ e^200，|ψ(x) − x| < 2.45299e-12·x。
-- child 2 en: Broadbent-Kadiri-Lumley-Ng-Wilk 2021 (Math. Comp. 90), Appendix B, Table 8, row b = 100: for e^100 <= x <= e^200, |psi(x) - x| < 2.45299e-12 x.

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Cut7af5a81c78b66d32165ef2b8
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log (Real.log x2) + x1 - ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) ≤ ∑ x5 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
    (h₂ : ∀ x : ℝ, Real.exp (100 : ℝ) ≤ x → x ≤ Real.exp (200 : ℝ) →
      |Chebyshev.psi x - x| < 2.45299e-12 * x) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (132 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5) := by
  dsimp only at h₁ ⊢
  intro x hx hlog
  have hx0 : 0 < x := lt_trans (Real.exp_pos 100) hx
  have hL100 : 100 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]; exact hx
  have hL0 : 0 < Real.log x := by linarith
  set X1 := Real.exp (132 : ℝ) with hX1
  have hX1pos : 0 < X1 := Real.exp_pos _
  have hxX1 : x ≤ X1 := by
    rw [hX1, ← Real.exp_log hx0]; exact Real.exp_le_exp.mpr hlog
  have hlogX1 : Real.log X1 = 132 := Real.log_exp _
  have hexp_lt : Real.exp 100 < X1 := Real.exp_lt_exp.mpr (by norm_num)
  -- Axler at X1
  have hA := h₁ X1 hexp_lt
  rw [hlogX1] at hA
  -- size of e^50 and e^100
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he50 : (2 : ℝ) ^ 50 ≤ Real.exp 50 := by
    have h : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]; exact pow_le_pow_left₀ (by norm_num) he1 50
  have he100 : Real.exp 100 = Real.exp 50 * Real.exp 50 := by
    rw [← Real.exp_add]; norm_num
  have hsq100 : √(Real.exp 100) = Real.exp 50 := by
    rw [← Real.exp_half]; norm_num
  -- theta bound on [x, X1]
  set c : ℝ := 4e-12 with hc
  have hθ : ∀ t ∈ Set.Icc x X1,
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ c * t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    have hθeq : (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) =
        Chebyshev.theta t := by
      have hIcc : Finset.Icc (1 : ℕ) ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
        simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊t⌋₊
      rw [Chebyshev.theta, hIcc]
    rw [hθeq]
    have hte : Real.exp 100 ≤ t := le_trans hx.le ht.1
    have htE : t ≤ Real.exp 200 := le_trans ht.2 (Real.exp_le_exp.mpr (by norm_num))
    have hpsi := abs_lt.mp (h₂ t hte htE)
    have hle := Chebyshev.theta_le_psi t
    have h1t : (1 : ℝ) ≤ t := by
      have : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
      linarith
    have hsub := Chebyshev.psi_sub_theta_le h1t
    have hlogt : Real.log t ≤ 132 := by
      rw [← hlogX1]; exact Real.log_le_log ht0 ht.2
    have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg h1t
    have hsqrt : (2 : ℝ) ^ 50 ≤ √t := by
      have := Real.sqrt_le_sqrt hte
      rw [hsq100] at this
      linarith
    have hsqrt0 : 0 ≤ √t := Real.sqrt_nonneg t
    have htt : √t * √t = t := Real.mul_self_sqrt ht0.le
    have hpt : 2 * √t * Real.log t ≤ 1e-12 * t := by
      have h264 : 2 * √t * Real.log t ≤ 264 * √t := by
        have := mul_le_mul_of_nonneg_left hlogt hsqrt0
        linarith
      have h2 : (264 : ℝ) ≤ 1e-12 * √t := by
        have : (264 : ℝ) ≤ 1e-12 * (2 : ℝ) ^ 50 := by norm_num
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 hsqrt0
      have h4 : 1e-12 * √t * √t = 1e-12 * t := by rw [mul_assoc, htt]
      linarith
    rw [abs_le, hc]
    constructor <;> linarith
  have hcont : ContinuousOn (fun t : ℝ => c * t) (Set.Icc x X1) := by fun_prop
  have h2x : (2 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hbr := Conjectures.Goldbach.MertensAbelBridge x X1 (fun t => c * t) h2x hxX1 hcont hθ
  beta_reduce at hbr
  rw [hlogX1] at hbr
  have hbr2 := (abs_le.mp hbr).2
  -- the integral term
  have hint : ∫ t in x..X1, c * t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) ≤
      c * (101 / 10000) * (132 - Real.log x) := by
    have hpos : ∀ t ∈ Set.Icc x X1, 0 < t ∧ 100 < Real.log t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
      exact ⟨ht0, lt_of_lt_of_le hL100 (Real.log_le_log hx0 ht.1)⟩
    have hne : ∀ t ∈ Set.Icc x X1, t ≠ 0 := fun t ht => (hpos t ht).1.ne'
    have hne2 : ∀ t ∈ Set.Icc x X1, t ^ 2 * Real.log t ^ 2 ≠ 0 := by
      intro t ht
      obtain ⟨ht0, hlt⟩ := hpos t ht
      have : 0 < Real.log t := by linarith
      positivity
    have hlogc : ContinuousOn Real.log (Set.Icc x X1) := Real.continuousOn_log.mono hne
    have hnumc : ContinuousOn (fun t : ℝ => c * t * (Real.log t + 1)) (Set.Icc x X1) :=
      (continuousOn_const.mul continuousOn_id).mul (hlogc.add continuousOn_const)
    have hdenc : ContinuousOn (fun t : ℝ => t ^ 2 * Real.log t ^ 2) (Set.Icc x X1) :=
      (continuousOn_id.pow 2).mul (hlogc.pow 2)
    have hfc : ContinuousOn (fun t : ℝ => c * t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
        (Set.Icc x X1) := hnumc.div hdenc hne2
    have hgc : ContinuousOn (fun t : ℝ => (c * (101 / 10000)) * t⁻¹) (Set.Icc x X1) :=
      continuousOn_const.mul (continuousOn_inv₀.mono hne)
    have hmono : ∫ t in x..X1, c * t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) ≤
        ∫ t in x..X1, (c * (101 / 10000)) * t⁻¹ := by
      apply intervalIntegral.integral_mono_on hxX1
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hxX1]
        exact hfc
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hxX1]
        exact hgc
      · intro t ht
        obtain ⟨ht0, hlt⟩ := hpos t ht
        have hlt0 : 0 < Real.log t := by linarith
        rw [div_le_iff₀ (by positivity)]
        have hk : (10000 : ℝ) * (Real.log t + 1) ≤ 101 * Real.log t ^ 2 := by
          have := mul_le_mul_of_nonneg_left hlt.le hlt0.le
          have e : Real.log t ^ 2 = Real.log t * Real.log t := by ring
          rw [e]; linarith
        have hc0 : 0 ≤ c := by rw [hc]; norm_num
        have e1 : c * (101 / 10000) * t⁻¹ * (t ^ 2 * Real.log t ^ 2) =
            c * t * (101 * Real.log t ^ 2) / 10000 := by
          field_simp
        rw [e1]
        have : c * t * (10000 * (Real.log t + 1)) ≤ c * t * (101 * Real.log t ^ 2) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        calc c * t * (Real.log t + 1) = c * t * (10000 * (Real.log t + 1)) / 10000 := by ring
          _ ≤ c * t * (101 * Real.log t ^ 2) / 10000 :=
            (div_le_div_iff_of_pos_right (by norm_num)).mpr this
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx0 hX1pos,
      Real.log_div hX1pos.ne' hx0.ne', hlogX1] at hmono
    exact hmono
  -- splitting the prime sums
  set n := ⌊x⌋₊ with hn
  set N := ⌊X1⌋₊ with hN
  have hnN : n ≤ N := Nat.floor_le_floor hxX1
  have hsplit : (∑ p ∈ Finset.range (N + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ Finset.range (n + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ (Finset.Ioc n N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hU : Finset.range (N + 1) = Finset.range (n + 1) ∪ Finset.Ioc n N := by
      ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hD : Disjoint (Finset.range (n + 1)) (Finset.Ioc n N) := by
      rw [Finset.disjoint_left]; intro p hp hq
      simp only [Finset.mem_range, Finset.mem_Ioc] at hp hq; omega
    rw [hU, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hD)]
  have hceil : (∑ p ∈ Finset.range (n + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ)) + 1 / (n : ℝ) := by
    have h1 : n ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
    have h2 : ⌈x⌉₊ ≤ n + 1 := Nat.ceil_le_floor_add_one x
    have hinv0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    rcases (show ⌈x⌉₊ = n ∨ ⌈x⌉₊ = n + 1 by omega) with h | h
    · rw [h, Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
      have : (if Nat.Prime n then (1 : ℝ) / (n : ℝ) else 0) ≤ 1 / (n : ℝ) := by
        split_ifs
        · exact le_refl _
        · exact hinv0
      linarith
    · rw [h]; linarith
  have hnbig : (1e21 : ℝ) ≤ (n : ℝ) := by
    have h1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (2 : ℝ) ^ 50 * 2 ^ 50 ≤ Real.exp 50 * Real.exp 50 := by
      have h0 : (0 : ℝ) ≤ 2 ^ 50 := by positivity
      exact mul_le_mul he50 he50 h0 (le_trans h0 he50)
    have h3 : (1e21 : ℝ) + 1 ≤ (2 : ℝ) ^ 50 * 2 ^ 50 := by norm_num
    linarith
  have hninv : 1 / (n : ℝ) ≤ 1e-21 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  -- numerical bookkeeping
  have hX1t : c * X1 / (X1 * 132) = c / 132 := by field_simp
  have hxt : c * x / (x * Real.log x) = c / Real.log x := by field_simp
  have hcx : c / Real.log x ≤ c / 100 := by
    apply div_le_div_of_nonneg_left (by rw [hc]; norm_num) (by norm_num) hL100.le
  have hbud : 2964e-9 / 132 ≤ 2964e-9 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) hL0 hlog
  have hint2 : c * (101 / 10000) * (132 - Real.log x) ≤ c * (101 / 10000) * 32 := by
    have hc0 : 0 ≤ c * (101 / 10000) := by rw [hc]; norm_num
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  have hnum : (1 : ℝ) / ((20 : ℝ) * (132 : ℝ) ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * (132 : ℝ) ^ (4 : ℕ)) +
      (c / 132 + c / 100 + c * (101 / 10000) * 32) + 1e-21 ≤ 2964e-9 / 132 := by
    rw [hc]; norm_num
  rw [hX1t, hxt] at hbr2
  linarith
