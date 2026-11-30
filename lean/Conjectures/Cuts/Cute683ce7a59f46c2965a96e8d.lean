import Mathlib
import Conjectures.Goldbach.MertensAbelBridge

/- Parent: L-goldbach-cut-f849e9453b5612ed7e12dc8e, the residual band of the cut of
   f76b5d25: two-sided Mertens bounds -2964e-9 / log x and +6836e-9 / log x for real x with
   10^12 < x and log x at most 136, sum over the primes below x.
   The residual was left for exactly this route: integrate the theta bounds of Buethe 2018 and
   of BKLNW 2021 Table 8 through the Abel summation identity, starting from Axler at e^200.
   Inputs, all published:
   (1) Axler, Integers 18 (2018), paper A52, Proposition 7, both inequalities, specialised to
       x above e^100: |sum over p up to x of 1/p - log log x - B| <= 1/(20 L^3) + 3/(16 L^4).
       It is used once, at X1 = e^200, where the error is below 6.368e-9.
   (2) Broadbent, Kadiri, Lumley, Ng, Wilk, Math. Comp. 90 (2021) 2281-2315, Appendix B, Table 8,
       row b = 100: |psi(x) - x| < 2.45299e-12 x on [e^100, e^200].
   (3) The same Table 8, rows b = 40, 45, 50 (largest value 1.93378e-8): |psi(x) - x| < 1.93378e-8 x
       on [e^40, e^100].
   (4) Buethe, An analytic method for bounding psi(x), Math. Comp. 87 (2018) 1991-2009,
       Theorem 2, (1.6) and (1.7): 0.05 sqrt x < x - theta(x) <= 1.95 sqrt x for
       1423 <= x <= 10^19, restricted to 10^12 <= x <= 10^19.
   Proof. One Abel summation step on [x, e^200] (identity of the verified module
   MertensAbelBridge): the sum over (x, e^200] equals log log e^200 - log log x plus
   R = (theta - t) w at e^200, minus (theta - t) w at x, plus the integral of (theta(t) - t) g(t),
   with w = 1/(t log t) and g = (log t + 1)/(t^2 log^2 t). The sign information of Buethe is
   what makes the start 10^12 possible: on [x, 10^19] one has theta(t) < t, so that piece of the
   integral is at most 0 (lower bound), and theta(t) >= t - 1.95 sqrt t gives at least
   -1.95 (28/(27 log x)) 2/sqrt x (upper bound), the endpoint term at x having the right sign
   for the upper bound and being at most 1.95/(sqrt x log x) for the lower bound.
   On [10^19, e^100] and [e^100, e^200] the relative errors 2e-8 and 4e-12 (BKLNW plus
   psi - theta <= log 4 sqrt t + 2 t^(1/3) log t, proved inline) cost at most 2.72e-8 and 4.1e-12.
   Times log x the lower budget is at most 2.93e-6 (worst at x = 10^12) and the upper one
   at most 5.6e-6. The sum over primes below x differs from the sum up to x by at most
   1/floor x <= 1e-12. -/

-- child 1 zh: Axler (2018, INTEGERS 18, A52, 命题 7) 的两个不等式在 x > e^100 上的特例: 素数倒数和 (p ≤ x) 与 log log x + B 之差的绝对值不超过 1/(20 log^3 x) + 3/(16 log^4 x)。
-- child 1 en: Axler (2018, INTEGERS 18, A52, Prop. 7), both inequalities, specialised to x > e^100: the sum of 1/p over p <= x differs from log log x + B by at most 1/(20 log^3 x) + 3/(16 log^4 x).
-- child 2 zh: Broadbent–Kadiri–Lumley–Ng–Wilk 2021（Math. Comp. 90）附录 B 表 8 中 b = 100 一行：对 e^100 ≤ x ≤ e^200，|ψ(x) − x| < 2.45299e-12·x。
-- child 2 en: Broadbent-Kadiri-Lumley-Ng-Wilk 2021 (Math. Comp. 90), Appendix B, Table 8, row b = 100: for e^100 <= x <= e^200, |psi(x) - x| < 2.45299e-12 x.
-- child 3 zh: 同一表 8 中 b = 40、45、50 三行（取其中最大的 ε = 1.93378e-8）：对 e^40 ≤ x ≤ e^100，|ψ(x) − x| < 1.93378e-8·x。
-- child 3 en: The same Table 8, rows b = 40, 45, 50 (using the largest of their values, 1.93378e-8): for e^40 <= x <= e^100, |psi(x) - x| < 1.93378e-8 x.
-- child 4 zh: Büthe（2018，Math. Comp. 87，1991–2009）定理 2 的 (1.6) 与 (1.7) 在 10^12 ≤ x ≤ 10^19 上：0.05·√x < x − θ(x) ≤ 1.95·√x。
-- child 4 en: Buethe (2018, Math. Comp. 87, 1991-2009), Theorem 2, (1.6) and (1.7), on 10^12 <= x <= 10^19: 0.05 sqrt x < x - theta(x) <= 1.95 sqrt x.

set_option maxHeartbeats 8000000 in
theorem Conjectures.Cuts.Cute683ce7a59f46c2965a96e8d
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log (Real.log x2) + x1 - ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) ≤ ∑ x5 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ∧ ∑ x5 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)))))
    (h₂ : ∀ x : ℝ, Real.exp (100 : ℝ) ≤ x → x ≤ Real.exp (200 : ℝ) →
      |Chebyshev.psi x - x| < 2.45299e-12 * x)
    (h₃ : ∀ x : ℝ, Real.exp (40 : ℝ) ≤ x → x ≤ Real.exp (100 : ℝ) →
      |Chebyshev.psi x - x| < 1.93378e-8 * x)
    (h₄ : ∀ x : ℝ, (10 : ℝ) ^ (12 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
      0.05 * √x < x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.95 * √x) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → Real.log x2 ≤ (136 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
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
  -- theta of the Abel summation module is Chebyshev theta
  have hθeq : ∀ t : ℝ, GoldbachMertensSum.theta t = Chebyshev.theta t := by
    intro t
    have hIcc : Finset.Icc (1 : ℕ) ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
      simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊t⌋₊
    unfold GoldbachMertensSum.theta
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
  have he44 : (10 : ℝ) ^ 19 ≤ Real.exp 44 := by
    have h1 : Real.exp 44 = Real.exp 1 ^ 44 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (2.7182818283 : ℝ) ^ 44 ≤ Real.exp 1 ^ 44 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 44
    have h3 : (10 : ℝ) ^ 19 ≤ (2.7182818283 : ℝ) ^ 44 := by norm_num
    linarith
  have he40 : Real.exp 40 ≤ (10 : ℝ) ^ 19 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) he43
  have he27 : Real.exp 27 ≤ (10 : ℝ) ^ 12 := by
    have h1 : Real.exp 27 = Real.exp 1 ^ 27 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : Real.exp 1 ^ 27 ≤ (2.7182818286 : ℝ) ^ 27 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 27
    have h3 : (2.7182818286 : ℝ) ^ 27 ≤ (10 : ℝ) ^ 12 := by norm_num
    linarith
  have he29 : (39e11 : ℝ) ≤ Real.exp 29 := by
    have h1 : Real.exp 29 = Real.exp 1 ^ 29 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (2.7182818283 : ℝ) ^ 29 ≤ Real.exp 1 ^ 29 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 29
    have h3 : (39e11 : ℝ) ≤ (2.7182818283 : ℝ) ^ 29 := by norm_num
    linarith
  have hlogE100 : Real.log (Real.exp 100) = 100 := Real.log_exp _
  -- psi - theta, large range (Mathlib)
  have hptBig : ∀ t : ℝ, Real.exp 100 ≤ t → Real.log t ≤ 200 →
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
    have h400 : 2 * √t * Real.log t ≤ 400 * √t := by
      have := mul_le_mul_of_nonneg_left hlogt hsqrt0
      linarith
    have h2 : (400 : ℝ) ≤ 1e-12 * √t := by
      have : (400 : ℝ) ≤ 1e-12 * (2 : ℝ) ^ 50 := by norm_num
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hsqrt0
    have h4 : 1e-12 * √t * √t = 1e-12 * t := by rw [mul_assoc, htt]
    linarith
  -- psi - theta <= log 4 sqrt x + 2 x^(1/3) log x (the bound of the verified module
  -- ExplicitPsiSubTheta, proved here again)
  have hpsb : ∀ x : ℝ, 2 ≤ x → Chebyshev.psi x - Chebyshev.theta x ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : 0 ≤ Real.log x / Real.log 2 := div_nonneg hlog hlog2.le
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
    have hNle : (N : ℝ) ≤ Real.log x / Real.log 2 := Nat.floor_le hdiv
    have hdiff : Chebyshev.psi x - Chebyshev.theta x =
        ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
      rw [Chebyshev.psi_eq_theta_add_sum_theta hx]
      ring
    have hsplit2 : (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
        Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
          ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
      let f : ℕ → ℝ := fun n => Chebyshev.theta (x ^ ((1 : ℝ) / n))
      by_cases hN : 2 ≤ N
      · have h2 : Finset.Icc 3 N = Finset.Ioc 2 N := Finset.Icc_succ_left_eq_Ioc 2 N
        calc (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
            = f 2 + ∑ n ∈ Finset.Ioc 2 N, f n :=
              (Finset.add_sum_Ioc_eq_sum_Icc (f := f) hN).symm
          _ = Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
                ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
              rw [h2]
              norm_num [f]
          _ ≤ _ := le_rfl
      · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        exact add_nonneg (Chebyshev.theta_nonneg _)
          (Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _)
    have hsq : Chebyshev.theta (x ^ ((1 : ℝ) / 2)) ≤ Real.log 4 * Real.sqrt x := by
      calc Chebyshev.theta (x ^ ((1 : ℝ) / 2))
          ≤ Real.log 4 * x ^ ((1 : ℝ) / 2) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / 2))
        _ = Real.log 4 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]
    have hhigh : (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
        (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
      have hterm : ∀ n ∈ Finset.Icc 3 N,
          Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
        intro n hn
        have hn3 : (3 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
        have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
        have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hnpos (by norm_num)]
          linarith
        calc Chebyshev.theta (x ^ ((1 : ℝ) / n))
            ≤ Real.log 4 * x ^ ((1 : ℝ) / n) :=
              Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (n : ℝ)))
          _ ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
              gcongr
      have hcard : ((Finset.Icc 3 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
        rw [Nat.card_Icc]
        have hc : ((N + 1 - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : N + 1 - 3 ≤ N)
        linarith
      calc (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
          ≤ ∑ _n ∈ Finset.Icc 3 N, Real.log 4 * x ^ (1 / 3 : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc 3 N).card : ℝ) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
            gcongr
    calc Chebyshev.psi x - Chebyshev.theta x
        = ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hdiff
      _ ≤ Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
            ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hsplit2
      _ ≤ Real.log 4 * Real.sqrt x +
            (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          gcongr
      _ = Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
          rw [hlog4]
          field_simp
  -- psi - theta, from 10^19 on
  have hptSmall : ∀ t : ℝ, (10 : ℝ) ^ 19 ≤ t → Real.log t ≤ 132 →
      Chebyshev.psi t - Chebyshev.theta t ≤ 6e-10 * t := by
    intro t ht hlogt
    have h2t : (2 : ℝ) ≤ t := le_trans (by norm_num) ht
    have ht0 : 0 < t := by linarith
    have hb := hpsb t h2t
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
  -- theta bound from a psi bound
  have hθb : ∀ t ε δ c : ℝ, |Chebyshev.psi t - t| < ε * t →
      Chebyshev.psi t - Chebyshev.theta t ≤ δ * t → 0 ≤ t → ε + δ ≤ c →
      |GoldbachMertensSum.theta t - t| ≤ c * t := by
    intro t ε δ c hpsi hpt ht0 hc
    rw [hθeq t]
    have hle := Chebyshev.theta_le_psi t
    have hp := abs_lt.mp hpsi
    have hct : (ε + δ) * t ≤ c * t := mul_le_mul_of_nonneg_right hc ht0
    have hεδ : (ε + δ) * t = ε * t + δ * t := by ring
    have hδ0 : 0 ≤ δ * t := le_trans (sub_nonneg.mpr hle) hpt
    rw [abs_le]
    constructor <;> linarith
  -- the Abel summation identity with its exact remainder
  have habel : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        Real.log (Real.log b) - Real.log (Real.log a) +
          ((GoldbachMertensSum.theta b - b) * (1 / (b * Real.log b)) -
            (GoldbachMertensSum.theta a - a) * (1 / (a * Real.log a)) +
            ∫ t in a..b, (GoldbachMertensSum.theta t - t) *
              ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) := by
    intro a b ha hab
    have hA := GoldbachMertensSum.abel_reciprocal_sum ha hab
    have hS := GoldbachMertensSmooth.baseline ha hab
    have hI1 := GoldbachMertensSum.theta_mul_g_integrable ha hab
    have hI2 := GoldbachMertensSmooth.baseline_integrable ha hab
    have hsub : (∫ t in a..b, (GoldbachMertensSum.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) =
        (∫ t in a..b, GoldbachMertensSum.theta t * GoldbachMertensSum.g t) -
          ∫ t in a..b, t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) := by
      rw [← intervalIntegral.integral_sub hI1 hI2]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [GoldbachMertensSum.g]
      ring
    rw [hA, hsub, ← hS]
    simp only [GoldbachMertensSum.w]
    ring
  -- integrability of the remainder integrand
  have hFint : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => (GoldbachMertensSum.theta t - t) *
        ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) MeasureTheory.volume a b := by
    intro a b ha hab
    have h := (GoldbachMertensSum.theta_mul_g_integrable ha hab).sub
      (GoldbachMertensSmooth.baseline_integrable ha hab)
    convert h using 1
    funext t
    simp only [GoldbachMertensSum.g]
    ring
  -- the remainder integral with a relative envelope c t
  have hIabs : ∀ a b c κ : ℝ, 2 ≤ a → a ≤ b → 0 < Real.log a → 0 ≤ c →
      (∀ t ∈ Set.Icc a b, Real.log t + 1 ≤ κ * Real.log t ^ 2) →
      (∀ t ∈ Set.Icc a b, |GoldbachMertensSum.theta t - t| ≤ c * t) →
      |∫ t in a..b, (GoldbachMertensSum.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))| ≤ c * κ * (Real.log b - Real.log a) := by
    intro a b c κ h2a hab hla hc hκ hθ
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hpos : ∀ t ∈ Set.Icc a b, 0 < t ∧ 0 < Real.log t := fun t ht =>
      ⟨lt_of_lt_of_le ha0 ht.1, lt_of_lt_of_le hla (Real.log_le_log ha0 ht.1)⟩
    have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht => (hpos t ht).1.ne'
    have hgc : ContinuousOn (fun t : ℝ => (c * κ) * t⁻¹) (Set.Icc a b) :=
      continuousOn_const.mul (continuousOn_inv₀.mono hne)
    have h1 : |∫ t in a..b, (GoldbachMertensSum.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))| ≤ ∫ t in a..b, (c * κ) * t⁻¹ := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le hab ?_
        (hgc.intervalIntegrable_of_Icc hab)
      refine Filter.Eventually.of_forall ?_
      intro t ht
      have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
      obtain ⟨ht0, hlt0⟩ := hpos t ht'
      have hg0 : 0 ≤ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0]
      have hk := hκ t ht'
      calc |GoldbachMertensSum.theta t - t| * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
          ≤ c * t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) :=
            mul_le_mul_of_nonneg_right (hθ t ht') hg0
        _ = c * t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) := by ring
        _ ≤ (c * κ) * t⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          have htt : t⁻¹ * t ^ 2 = t := by
            rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
          have e3 : c * κ * t⁻¹ * (t ^ 2 * Real.log t ^ 2) = c * t * (κ * Real.log t ^ 2) := by
            calc c * κ * t⁻¹ * (t ^ 2 * Real.log t ^ 2) = c * κ * (t⁻¹ * t ^ 2) * Real.log t ^ 2 := by ring
              _ = c * t * (κ * Real.log t ^ 2) := by rw [htt]; ring
          rw [e3]
          exact mul_le_mul_of_nonneg_left hk (mul_nonneg hc ht0.le)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0,
      Real.log_div hb0.ne' ha0.ne'] at h1
    linarith
  -- the remainder integral when theta t <= t throughout
  have hIneg : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      (∀ t ∈ Set.Icc a b, GoldbachMertensSum.theta t - t ≤ 0) →
      (∫ t in a..b, (GoldbachMertensSum.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) ≤ 0 := by
    intro a b h2a hab hθ
    have h := intervalIntegral.integral_mono_on hab (hFint a b h2a hab)
      (intervalIntegrable_const (c := (0 : ℝ))) (by
        intro t ht
        have ht2 : 2 ≤ t := le_trans h2a ht.1
        have ht0 : 0 < t := by linarith
        have hlt : 0 < Real.log t := Real.log_pos (by linarith)
        have hg0 : 0 ≤ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) := by positivity
        exact mul_nonpos_of_nonpos_of_nonneg (hθ t ht) hg0)
    simpa using h
  -- the remainder integral with the envelope -1.95 sqrt t from below
  have hIsqrt : ∀ a b κ : ℝ, 2 ≤ a → a ≤ b → 0 ≤ κ →
      (∀ t ∈ Set.Icc a b, Real.log t + 1 ≤ κ * Real.log t ^ 2) →
      (∀ t ∈ Set.Icc a b, -(1.95 * √t) ≤ GoldbachMertensSum.theta t - t) →
      -(1.95 * κ * (2 / √a)) ≤ ∫ t in a..b, (GoldbachMertensSum.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
    intro a b κ h2a hab hκ0 hκ hθ
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => -2 / √s) (1 / (t * √t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
      have hs0 : 0 < √t := Real.sqrt_pos.mpr ht0
      have h1 := (Real.hasDerivAt_sqrt ht0.ne').fun_inv hs0.ne'
      have h2 := h1.const_mul (-2)
      convert h2 using 1
      · funext s
        simp only [div_eq_mul_inv]
      · simp only [Real.sq_sqrt ht0.le]
        field_simp
    have hcont : ContinuousOn (fun t : ℝ => 1 / (t * √t)) (Set.uIcc a b) := by
      apply ContinuousOn.div continuousOn_const
      · exact continuousOn_id.mul Real.continuous_sqrt.continuousOn
      · intro t ht
        rw [Set.uIcc_of_le hab] at ht
        have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
        exact (mul_pos ht0 (Real.sqrt_pos.mpr ht0)).ne'
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable (μ := MeasureTheory.volume))
    have hint' : (∫ t in a..b, 1 / (t * √t)) = -2 / √b - -2 / √a := by rw [hint]
    have hGint : IntervalIntegrable (fun t : ℝ => -(1.95 * κ) * (1 / (t * √t)))
        MeasureTheory.volume a b :=
      (hcont.intervalIntegrable (μ := MeasureTheory.volume)).const_mul _
    have hmono := intervalIntegral.integral_mono_on hab hGint (hFint a b h2a hab) (by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hs0 : 0 < √t := Real.sqrt_pos.mpr ht0
      have hst : √t * √t = t := Real.mul_self_sqrt ht0.le
      have hg0 : 0 ≤ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) := by positivity
      have hk : (Real.log t + 1) / Real.log t ^ 2 ≤ κ := by
        rw [div_le_iff₀ (by positivity)]
        exact hκ t ht
      have e1 : √t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) =
          (Real.log t + 1) / Real.log t ^ 2 * (√t / t ^ 2) := by ring
      have e2 : 1 / (t * √t) = √t / t ^ 2 := by
        rw [div_eq_div_iff (mul_pos ht0 hs0).ne' (pow_pos ht0 2).ne']
        rw [show √t * (t * √t) = t * (√t * √t) by ring, hst]
        ring
      have hq0 : 0 ≤ √t / t ^ 2 := by positivity
      have key : √t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) ≤ κ * (1 / (t * √t)) := by
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right hk hq0
      have hθt := hθ t ht
      have k2 : -(1.95 * √t) * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) ≤
          (GoldbachMertensSum.theta t - t) * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) :=
        mul_le_mul_of_nonneg_right hθt hg0
      have k3 : -(1.95 * κ) * (1 / (t * √t)) ≤
          -(1.95 * √t) * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
        have := mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℝ) ≤ 1.95)
        linarith
      exact le_trans k3 k2)
    rw [intervalIntegral.integral_const_mul, hint'] at hmono
    have e3 : -(1.95 * κ) * (-2 / √b - -2 / √a) =
        -(1.95 * κ * (2 / √a)) + 1.95 * κ * (2 / √b) := by ring
    have h4 : 0 ≤ 1.95 * κ * (2 / √b) :=
      mul_nonneg (mul_nonneg (by norm_num) hκ0) (by positivity)
    linarith
  -- the constants kappa
  have hκ1 : ∀ a b : ℝ, Real.exp 100 ≤ a → ∀ t ∈ Set.Icc a b,
      Real.log t + 1 ≤ (101 / 10000) * Real.log t ^ 2 := by
    intro a b ha t ht
    have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 100) (le_trans ha ht.1)
    have hlt : 100 ≤ Real.log t := by
      rw [Real.le_log_iff_exp_le ht0]; exact le_trans ha ht.1
    have := mul_le_mul_of_nonneg_left hlt (by linarith : (0 : ℝ) ≤ Real.log t)
    nlinarith
  have hκ2 : ∀ a b : ℝ, (10 : ℝ) ^ 19 ≤ a → ∀ t ∈ Set.Icc a b,
      Real.log t + 1 ≤ (238 / 10000) * Real.log t ^ 2 := by
    intro a b ha t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans ha ht.1)
    have hlt : 43 ≤ Real.log t := by
      rw [Real.le_log_iff_exp_le ht0]; exact le_trans he43 (le_trans ha ht.1)
    have := mul_le_mul_of_nonneg_left (by linarith : (0 : ℝ) ≤ Real.log t - 43)
      (by linarith : (0 : ℝ) ≤ Real.log t - 43)
    nlinarith
  have hκ3 : ∀ a b : ℝ, 0 < a → 27 ≤ Real.log a → ∀ t ∈ Set.Icc a b,
      Real.log t + 1 ≤ (28 / (27 * Real.log a)) * Real.log t ^ 2 := by
    intro a b ha hla t ht
    have hu : Real.log a ≤ Real.log t := Real.log_le_log ha ht.1
    have hpos : 0 < 27 * Real.log a := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    have h1 := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ Real.log t)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (27 : ℝ) ≤ Real.log t)
      (by linarith : (0 : ℝ) ≤ Real.log t)
    nlinarith
  -- the endpoint terms
  have hend : ∀ t c : ℝ, 0 < t → 0 < Real.log t → |GoldbachMertensSum.theta t - t| ≤ c * t →
      |(GoldbachMertensSum.theta t - t) * (1 / (t * Real.log t))| ≤ c / Real.log t := by
    intro t c ht hlt h
    have hw : 0 < 1 / (t * Real.log t) := by positivity
    rw [abs_mul, abs_of_pos hw]
    have hne : Real.log t ≠ 0 := hlt.ne'
    have htne : t ≠ 0 := ht.ne'
    calc |GoldbachMertensSum.theta t - t| * (1 / (t * Real.log t))
        ≤ c * t * (1 / (t * Real.log t)) := mul_le_mul_of_nonneg_right h hw.le
      _ = c / Real.log t := by field_simp
  -- the main estimate
  intro x hx hL136
  have hx0 : 0 < x := lt_trans (by norm_num) hx
  have h2x : (2 : ℝ) ≤ x := le_trans (by norm_num) hx.le
  have hL27 : 27 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith
  have hL0 : 0 < Real.log x := by linarith
  have hLne : Real.log x ≠ 0 := hL0.ne'
  have hX1pos : 0 < Real.exp 200 := Real.exp_pos _
  have hlogX1 : Real.log (Real.exp 200) = 200 := Real.log_exp _
  have hxX1 : x ≤ Real.exp 200 := by
    rw [← Real.exp_log hx0]; exact Real.exp_le_exp.mpr (by linarith)
  have hAX := h₁ (Real.exp 200) (Real.exp_lt_exp.mpr (by norm_num))
  rw [hlogX1] at hAX
  have hEA : (1 : ℝ) / ((20 : ℝ) * (200 : ℝ) ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * (200 : ℝ) ^ (4 : ℕ)) ≤
      6368e-12 := by norm_num
  have hsp := hsplit ⌊x⌋₊ ⌊Real.exp 200⌋₊ (Nat.floor_le_floor hxX1)
  have hab := habel x (Real.exp 200) h2x hxX1
  have hEX1 : Real.exp 100 ≤ Real.exp 200 := Real.exp_le_exp.mpr (by norm_num)
  have h2E : (2 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hθX1 : |GoldbachMertensSum.theta (Real.exp 200) - Real.exp 200| ≤ 4e-12 * Real.exp 200 :=
    hθb (Real.exp 200) _ _ _ (h₂ (Real.exp 200) hEX1 le_rfl)
      (hptBig (Real.exp 200) hEX1 (le_of_eq hlogX1)) hX1pos.le (by norm_num)
  have hTX := hend (Real.exp 200) 4e-12 hX1pos (by rw [hlogX1]; norm_num) hθX1
  rw [hlogX1] at hab hTX
  have hTX' := abs_le.mp hTX
  -- names for the pieces of the remainder
  set TX := (GoldbachMertensSum.theta (Real.exp 200) - Real.exp 200) *
    (1 / (Real.exp 200 * 200)) with hTXdef
  set Ty := (GoldbachMertensSum.theta x - x) * (1 / (x * Real.log x)) with hTydef
  set I := ∫ t in x..Real.exp 200, (GoldbachMertensSum.theta t - t) *
      ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) with hIdef
  have hθhigh : ∀ a : ℝ, Real.exp 100 ≤ a → ∀ t ∈ Set.Icc a (Real.exp 200),
      |GoldbachMertensSum.theta t - t| ≤ 4e-12 * t := by
    intro a ha t ht
    have hte : Real.exp 100 ≤ t := le_trans ha ht.1
    have ht0 : 0 ≤ t := le_trans (Real.exp_pos 100).le hte
    have hlogt : Real.log t ≤ 200 := by
      rw [← hlogX1]; exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 100) hte) ht.2
    exact hθb t _ _ _ (h₂ t hte ht.2) (hptBig t hte hlogt) ht0 (by norm_num)
  have hθmid : ∀ a : ℝ, (10 : ℝ) ^ 19 ≤ a → ∀ t ∈ Set.Icc a (Real.exp 100),
      |GoldbachMertensSum.theta t - t| ≤ 2e-8 * t := by
    intro a ha t ht
    have ht19 : (10 : ℝ) ^ 19 ≤ t := le_trans ha ht.1
    have hte : Real.exp 40 ≤ t := le_trans he40 ht19
    have ht0 : 0 ≤ t := le_trans (Real.exp_pos 40).le hte
    have hlogt : Real.log t ≤ 132 := by
      have : Real.log t ≤ 100 := by
        rw [← hlogE100]; exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 40) hte) ht.2
      linarith
    exact hθb t _ _ _ (h₃ t hte ht.2) (hptSmall t ht19 hlogt) ht0 (by norm_num)
  have hTXL1 : TX * Real.log x ≤ 4e-12 / 200 * Real.log x :=
    mul_le_mul_of_nonneg_right hTX'.2 hL0.le
  have hTXL2 : -TX * Real.log x ≤ 4e-12 / 200 * Real.log x :=
    mul_le_mul_of_nonneg_right (by linarith [hTX'.1]) hL0.le
  -- the remainder bounds, multiplied by log x
  have hR : (TX - Ty + I) * Real.log x ≤ 2963e-9 - 6368e-12 * Real.log x ∧
      -(TX - Ty + I) * Real.log x ≤ 6836e-9 - 6368e-12 * Real.log x := by
    rcases le_or_gt x ((10 : ℝ) ^ 19) with hA | hBC
    · -- case 10^12 < x <= 10^19: pieces [x, 10^19], [10^19, e^100], [e^100, e^200]
      have hZ0 : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
      have h2Z : (2 : ℝ) ≤ (10 : ℝ) ^ 19 := by norm_num
      have hZE : (10 : ℝ) ^ 19 ≤ Real.exp 100 :=
        le_trans he44 (Real.exp_le_exp.mpr (by norm_num))
      have hLZ43 : 43 ≤ Real.log ((10 : ℝ) ^ 19) := by
        rw [Real.le_log_iff_exp_le hZ0]; exact he43
      have hLx44 : Real.log x ≤ 44 := by
        rw [Real.log_le_iff_le_exp hx0]; exact le_trans hA he44
      have hsplitI : I = (∫ t in x..(10 : ℝ) ^ 19, (GoldbachMertensSum.theta t - t) *
            ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) +
          (∫ t in (10 : ℝ) ^ 19..Real.exp 100, (GoldbachMertensSum.theta t - t) *
            ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) +
          (∫ t in Real.exp 100..Real.exp 200, (GoldbachMertensSum.theta t - t) *
            ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) := by
        rw [hIdef, intervalIntegral.integral_add_adjacent_intervals (hFint x _ h2x hA)
            (hFint _ _ h2Z hZE),
          intervalIntegral.integral_add_adjacent_intervals (hFint x _ h2x (le_trans hA hZE))
            (hFint _ _ h2E hEX1)]
      -- Buethe on [x, 10^19]
      have hbu : ∀ t ∈ Set.Icc x ((10 : ℝ) ^ 19), GoldbachMertensSum.theta t - t ≤ 0 ∧
          -(1.95 * √t) ≤ GoldbachMertensSum.theta t - t := by
        intro t ht
        have ht12 : (10 : ℝ) ^ (12 : ℕ) ≤ t := le_trans hx.le ht.1
        obtain ⟨hlo, hhi⟩ := h₄ t ht12 ht.2
        have hs0 : 0 ≤ 0.05 * √t := by positivity
        rw [hθeq t]
        constructor <;> linarith
      have hI1a := hIneg x _ h2x hA (fun t ht => (hbu t ht).1)
      have hI1b := hIsqrt x _ (28 / (27 * Real.log x)) h2x hA
        (div_nonneg (by norm_num) (by linarith)) (hκ3 x _ hx0 hL27) (fun t ht => (hbu t ht).2)
      have hI2b := hIabs _ _ 2e-8 (238 / 10000) h2Z hZE (by linarith) (by norm_num)
          (hκ2 _ _ le_rfl) (hθmid _ le_rfl)
      have hI3b := hIabs _ _ 4e-12 (101 / 10000) h2E hEX1 (by rw [hlogE100]; norm_num)
          (by norm_num) (hκ1 _ _ le_rfl) (hθhigh _ le_rfl)
      rw [hlogE100, hlogX1] at hI3b
      rw [hlogE100] at hI2b
      set I1 := ∫ t in x..(10 : ℝ) ^ 19, (GoldbachMertensSum.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) with hI1def
      set I2 := ∫ t in (10 : ℝ) ^ 19..Real.exp 100, (GoldbachMertensSum.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) with hI2def
      set I3 := ∫ t in Real.exp 100..Real.exp 200, (GoldbachMertensSum.theta t - t) *
          ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) with hI3def
      have hI2c : |I2| ≤ 2e-8 * (238 / 10000) * 57 := by
        have : 2e-8 * (238 / 10000) * (100 - Real.log ((10 : ℝ) ^ 19)) ≤
            (2e-8 : ℝ) * (238 / 10000) * 57 :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        linarith
      have hI3c : |I3| ≤ 4e-12 * (101 / 10000) * 100 := by
        have e : (200 : ℝ) - 100 = 100 := by norm_num
        rw [e] at hI3b; exact hI3b
      have hI2' := abs_le.mp hI2c
      have hI3' := abs_le.mp hI3c
      -- the endpoint at x
      obtain ⟨hylo, hyhi⟩ := h₄ x hx.le hA
      rw [← hθeq x] at hylo hyhi
      have hs0 : 0 < √x := Real.sqrt_pos.mpr hx0
      have hss : √x * √x = x := Real.mul_self_sqrt hx0.le
      have hsne : √x ≠ 0 := hs0.ne'
      have hs6 : (1e6 : ℝ) ≤ √x := by
        apply Real.le_sqrt_of_sq_le
        have : ((1e6 : ℝ)) ^ 2 = (10 : ℝ) ^ (12 : ℕ) := by norm_num
        linarith
      have hTyneg : Ty ≤ 0 := by
        rw [hTydef]
        apply mul_nonpos_of_nonpos_of_nonneg
        · have : (0 : ℝ) ≤ 0.05 * √x := by positivity
          linarith
        · positivity
      have hTyL : -Ty * Real.log x ≤ 1.95 / √x := by
        have e : -Ty * Real.log x = (x - GoldbachMertensSum.theta x) / x := by
          rw [hTydef]; field_simp; ring
        rw [e, div_le_div_iff₀ hx0 hs0]
        have h1 := mul_le_mul_of_nonneg_right hyhi hs0.le
        have h2 : 1.95 * √x * √x = 1.95 * x := by rw [mul_assoc, hss]
        linarith
      have hTyL0 : 0 ≤ -Ty * Real.log x := mul_nonneg (by linarith) hL0.le
      -- products with log x
      have p1a : I1 * Real.log x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hI1a hL0.le
      have p1b : -I1 * Real.log x ≤ 1.95 * (28 / 27) * (2 / √x) := by
        have h := mul_le_mul_of_nonneg_right
          (by linarith : -I1 ≤ 1.95 * (28 / (27 * Real.log x)) * (2 / √x)) hL0.le
        have e : 1.95 * (28 / (27 * Real.log x)) * (2 / √x) * Real.log x =
            1.95 * (28 / 27) * (2 / √x) := by
          field_simp
        linarith
      have p2a : I2 * Real.log x ≤ 2e-8 * (238 / 10000) * 57 * Real.log x :=
        mul_le_mul_of_nonneg_right hI2'.2 hL0.le
      have p2b : -I2 * Real.log x ≤ 2e-8 * (238 / 10000) * 57 * Real.log x :=
        mul_le_mul_of_nonneg_right (by linarith [hI2'.1]) hL0.le
      have p3a : I3 * Real.log x ≤ 4e-12 * (101 / 10000) * 100 * Real.log x :=
        mul_le_mul_of_nonneg_right hI3'.2 hL0.le
      have p3b : -I3 * Real.log x ≤ 4e-12 * (101 / 10000) * 100 * Real.log x :=
        mul_le_mul_of_nonneg_right (by linarith [hI3'.1]) hL0.le
      have hexp1 : (TX - Ty + I) * Real.log x = TX * Real.log x + -Ty * Real.log x +
          I1 * Real.log x + I2 * Real.log x + I3 * Real.log x := by
        rw [hsplitI]; ring
      have hexp2 : -(TX - Ty + I) * Real.log x = -TX * Real.log x - (-Ty * Real.log x) +
          -I1 * Real.log x + -I2 * Real.log x + -I3 * Real.log x := by
        rw [hsplitI]; ring
      have hsinv : 1 / √x ≤ 1e-6 := by
        rw [div_le_iff₀ hs0]; linarith
      have e2s : 2 / √x = 2 * (1 / √x) := by ring
      have e195 : 1.95 / √x = 1.95 * (1 / √x) := by ring
      constructor
      · rw [hexp1]
        rcases le_or_gt (Real.log x) 29 with h29 | h29
        · linarith
        · have hx29 : Real.exp 29 ≤ x := by
            rw [← Real.exp_log hx0]; exact Real.exp_le_exp.mpr h29.le
          have hs19 : (19e5 : ℝ) ≤ √x := by
            apply Real.le_sqrt_of_sq_le
            have : ((19e5 : ℝ)) ^ 2 ≤ 39e11 := by norm_num
            linarith
          have hsinv2 : 1 / √x ≤ 1 / 19e5 := by
            rw [div_le_div_iff₀ hs0 (by norm_num)]; linarith
          linarith
      · rw [hexp2]
        linarith
    · rcases le_or_gt x (Real.exp 100) with hB | hC
      · -- case 10^19 < x <= e^100: pieces [x, e^100], [e^100, e^200]
        have hLx100 : Real.log x ≤ 100 := by
          rw [← hlogE100]; exact Real.log_le_log hx0 hB
        have hsplitI : I = (∫ t in x..Real.exp 100, (GoldbachMertensSum.theta t - t) *
              ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) +
            (∫ t in Real.exp 100..Real.exp 200, (GoldbachMertensSum.theta t - t) *
              ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) := by
          rw [hIdef, intervalIntegral.integral_add_adjacent_intervals (hFint x _ h2x hB)
            (hFint _ _ h2E hEX1)]
        have hI2b := hIabs x _ 2e-8 (238 / 10000) h2x hB hL0 (by norm_num)
            (hκ2 x _ hBC.le) (hθmid x hBC.le)
        have hI3b := hIabs _ _ 4e-12 (101 / 10000) h2E hEX1 (by rw [hlogE100]; norm_num)
            (by norm_num) (hκ1 _ _ le_rfl) (hθhigh _ le_rfl)
        rw [hlogE100, hlogX1] at hI3b
        rw [hlogE100] at hI2b
        set I2 := ∫ t in x..Real.exp 100, (GoldbachMertensSum.theta t - t) *
            ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) with hI2def
        set I3 := ∫ t in Real.exp 100..Real.exp 200, (GoldbachMertensSum.theta t - t) *
            ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) with hI3def
        have hI2' := abs_le.mp hI2b
        have hI3' := abs_le.mp hI3b
        have hθx := hθmid x hBC.le x ⟨le_rfl, hB⟩
        have hTyb := abs_le.mp (hend x 2e-8 hx0 hL0 hθx)
        have e8 : 2e-8 / Real.log x * Real.log x = 2e-8 := by field_simp
        have pya : -Ty * Real.log x ≤ 2e-8 := by
          have h := mul_le_mul_of_nonneg_right (by linarith [hTyb.1] : -Ty ≤ 2e-8 / Real.log x)
            hL0.le
          linarith
        have pyb : Ty * Real.log x ≤ 2e-8 := by
          have h := mul_le_mul_of_nonneg_right hTyb.2 hL0.le
          linarith
        have hq : (100 - Real.log x) * Real.log x ≤ 2500 := by
          nlinarith [sq_nonneg (Real.log x - 50)]
        have p2a : I2 * Real.log x ≤ 2e-8 * (238 / 10000) * ((100 - Real.log x) * Real.log x) := by
          have := mul_le_mul_of_nonneg_right hI2'.2 hL0.le
          linarith
        have p2b : -I2 * Real.log x ≤ 2e-8 * (238 / 10000) * ((100 - Real.log x) * Real.log x) := by
          have := mul_le_mul_of_nonneg_right (by linarith [hI2'.1] :
            -I2 ≤ 2e-8 * (238 / 10000) * (100 - Real.log x)) hL0.le
          linarith
        have p3a : I3 * Real.log x ≤ 4e-12 * (101 / 10000) * (200 - 100) * Real.log x :=
          mul_le_mul_of_nonneg_right hI3'.2 hL0.le
        have p3b : -I3 * Real.log x ≤ 4e-12 * (101 / 10000) * (200 - 100) * Real.log x :=
          mul_le_mul_of_nonneg_right (by linarith [hI3'.1]) hL0.le
        have hexp1 : (TX - Ty + I) * Real.log x = TX * Real.log x + -Ty * Real.log x +
            I2 * Real.log x + I3 * Real.log x := by
          rw [hsplitI]; ring
        have hexp2 : -(TX - Ty + I) * Real.log x = -TX * Real.log x + Ty * Real.log x +
            -I2 * Real.log x + -I3 * Real.log x := by
          rw [hsplitI]; ring
        constructor
        · rw [hexp1]; linarith
        · rw [hexp2]; linarith
      · -- case e^100 < x: one piece [x, e^200]
        have hIb := hIabs x _ 4e-12 (101 / 10000) h2x hxX1 hL0 (by norm_num)
            (hκ1 x _ hC.le) (hθhigh x hC.le)
        rw [hlogX1] at hIb
        have hI' := abs_le.mp hIb
        have hLx100 : 100 ≤ Real.log x := by
          rw [Real.le_log_iff_exp_le hx0]; exact hC.le
        have hθx := hθhigh x hC.le x ⟨le_rfl, hxX1⟩
        have hTyb := abs_le.mp (hend x 4e-12 hx0 hL0 hθx)
        have e12 : 4e-12 / Real.log x * Real.log x = 4e-12 := by field_simp
        have pya : -Ty * Real.log x ≤ 4e-12 := by
          have h := mul_le_mul_of_nonneg_right (by linarith [hTyb.1] : -Ty ≤ 4e-12 / Real.log x)
            hL0.le
          linarith
        have pyb : Ty * Real.log x ≤ 4e-12 := by
          have h := mul_le_mul_of_nonneg_right hTyb.2 hL0.le
          linarith
        have pIa : I * Real.log x ≤ 4e-12 * (101 / 10000) * 100 * Real.log x := by
          have h1 := mul_le_mul_of_nonneg_right hI'.2 hL0.le
          have h2 : 4e-12 * (101 / 10000) * (200 - Real.log x) * Real.log x ≤
              4e-12 * (101 / 10000) * 100 * Real.log x :=
            mul_le_mul_of_nonneg_right (by linarith) hL0.le
          linarith
        have pIb : -I * Real.log x ≤ 4e-12 * (101 / 10000) * 100 * Real.log x := by
          have h1 := mul_le_mul_of_nonneg_right (by linarith [hI'.1] :
            -I ≤ 4e-12 * (101 / 10000) * (200 - Real.log x)) hL0.le
          have h2 : 4e-12 * (101 / 10000) * (200 - Real.log x) * Real.log x ≤
              4e-12 * (101 / 10000) * 100 * Real.log x :=
            mul_le_mul_of_nonneg_right (by linarith) hL0.le
          linarith
        have hexp1 : (TX - Ty + I) * Real.log x = TX * Real.log x + -Ty * Real.log x +
            I * Real.log x := by ring
        have hexp2 : -(TX - Ty + I) * Real.log x = -TX * Real.log x + Ty * Real.log x +
            -I * Real.log x := by ring
        constructor
        · rw [hexp1]; linarith
        · rw [hexp2]; linarith
  -- the core two-sided estimate at x, for the primes up to x
  have hRlo : TX - Ty + I ≤ 2963e-9 / Real.log x - 6368e-12 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hL0]
    linarith [hR.1]
  have hRhi : -(TX - Ty + I) ≤ 6836e-9 / Real.log x - 6368e-12 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hL0]
    linarith [hR.2]
  have hcoreL : Real.log (Real.log x) + B - 2963e-9 / Real.log x ≤
      ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    linarith [hAX.1, hsp, hab, hEA]
  have hcoreU : ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log x) + B + 6836e-9 / Real.log x := by
    linarith [hAX.2, hsp, hab, hEA]
  -- primes below x against primes up to x
  have hceil : Finset.range ⌈x⌉₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
    intro p hp
    simp only [Finset.mem_range] at hp ⊢
    have := Nat.ceil_le_floor_add_one x
    omega
  have hTS : ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hceil)
    intro p _ _
    positivity
  have hfloor : Finset.range ⌊x⌋₊ ⊆ Finset.range ⌈x⌉₊ :=
    Finset.range_subset_range.mpr (Nat.floor_le_ceil x)
  have hS1 : ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ Finset.range ⌊x⌋₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) +
        (if Nat.Prime ⌊x⌋₊ then (1 : ℝ) / (⌊x⌋₊ : ℝ) else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
  have hS2 : ∑ p ∈ Finset.range ⌊x⌋₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hfloor)
    intro p _ _
    positivity
  have hfl : (10 : ℝ) ^ (12 : ℕ) ≤ (⌊x⌋₊ : ℝ) := by
    have h : (10 : ℕ) ^ 12 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast h
  have hS3 : (if Nat.Prime ⌊x⌋₊ then (1 : ℝ) / (⌊x⌋₊ : ℝ) else 0) ≤ 1e-12 := by
    split_ifs
    · have hpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := lt_of_lt_of_le (by norm_num) hfl
      rw [div_le_iff₀ hpos]
      have : (1 : ℝ) ≤ 1e-12 * (10 : ℝ) ^ (12 : ℕ) := by norm_num
      linarith
    · norm_num
  have hsmall : (1e-12 : ℝ) ≤ 1e-9 / Real.log x := by
    rw [le_div_iff₀ hL0]; linarith
  have hfin : 2963e-9 / Real.log x + 1e-9 / Real.log x = 2964e-9 / Real.log x := by
    rw [← add_div]; norm_num
  constructor
  · linarith
  · linarith
