import Mathlib
import Conjectures.Goldbach.MertensAbelBridge

open Finset hiding tsum_subtype
open MeasureTheory

/-! Two-sided Mertens bound above e^100 from Axler's Proposition 7 and one row of BKLNW Table 8.

S(y) is the sum of 1/p over p <= y and M is the Meissel-Mertens constant.  The parent sum over
p < ceil(x) lies between S(x) - 1/floor(x) and S(x).

* Upper side: child 1 is the right inequality of Axler, New estimates for some functions defined over
  primes, Integers 18 (2018), A52, Proposition 7 (an existing node, x > 10^15):
  S(x) <= log log x + M + 1/(20 L^3) + 3/(16 L^4), L = log x, and 1/(20 L^2) + 3/(16 L^3) < 6.836e-6
  once L >= 100.
* Lower side, L > 150: child 2 is the left inequality of the same proposition (an existing node,
  x > e^100); 1/(20 L^2) + 3/(16 L^3) <= 2.23e-6 and L/floor(x) <= 4/sqrt(x), inside 2.964e-6.
* Lower side, 100 < L <= 150: here Axler's error is too large.  Child 3 is Broadbent-Kadiri-Lumley-
  Ng-Wilk, Sharper bounds for the Chebyshev function theta(x), Math. Comp. 90 (2021), 2281-2315,
  Appendix B.1, Table 8, row b = 100: |psi(x) - x| < 2.45299e-12 x on [e^100, e^200].  Abel summation
  (Conjectures.Goldbach.MertensAbelBridge) from x to X = e^200 gives
    S(x) - log log x - M = (S(X) - log log X - M) - (theta(X) - X) w(X) + (theta(x) - x) w(x)
                           - int_x^X (theta(t) - t) g(t) dt.
  Child 2 at X costs 6.37e-9; theta <= psi bounds the integral by 2.45299e-12 times
  int_x^X t g(t) dt <= 1.01; psi - theta <= 2 sqrt(x) log x (Mathlib) handles theta(x).  The total
  is below 6.5e-9 < 2.964e-6/150. -/

-- child 1 zh: Axler（2018，INTEGERS 18，A52，命题 7）右半不等式（原文对 x ≥ 46909074 成立）在 x > 10^15 上的特例：素数倒数和（p ≤ x）不超过 log log x + B 加上 1/(20 log^3 x) + 3/(16 log^4 x)。
-- child 1 en: Axler (2018, INTEGERS 18, A52, Prop. 7), right inequality (stated for x >= 46909074), specialised to x > 10^15: the sum of 1/p over p <= x is at most log log x + B + 1/(20 log^3 x) + 3/(16 log^4 x).
-- child 2 zh: Axler（2018，INTEGERS 18，A52，命题 7）左半不等式在 x > e^100 上的特例：素数倒数和（p ≤ x）至少为 log log x + B 减去 1/(20 log^3 x) + 3/(16 log^4 x)。
-- child 2 en: Axler (2018, INTEGERS 18, A52, Prop. 7), left inequality, specialised to x > e^100: the sum of 1/p over p <= x is at least log log x + B - (1/(20 log^3 x) + 3/(16 log^4 x)).
-- child 3 zh: Broadbent–Kadiri–Lumley–Ng–Wilk（2021，Math. Comp. 90，2281–2315）附录 B.1 表 8 的 b = 100 行：对 e^100 ≤ x ≤ e^200，|ψ(x) − x| < 2.45299e-12 x。
-- child 3 en: Broadbent-Kadiri-Lumley-Ng-Wilk (2021, Math. Comp. 90, 2281-2315), Appendix B.1, Table 8, row b = 100: for e^100 <= x <= e^200, |psi(x) - x| < 2.45299e-12 x.

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cutdd3b274003b2b1fb9686a751
    (hAxU : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)))))
    (hAxL : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log (Real.log x2) + x1 - ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) ≤ ∑ x5 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
    (hRow : ∀ x : ℝ, Real.exp 100 ≤ x → x ≤ Real.exp 200 →
      |Chebyshev.psi x - x| < (2.45299e-12 : ℝ) * x) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ∧ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) := by
  dsimp only at hAxU hAxL
  intro x hx0 hxE
  have he2 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hE100 : (10 : ℝ) ^ 43 ≤ Real.exp 100 := by
    have h : (2.7182818283 : ℝ) ^ 100 ≤ Real.exp 1 ^ 100 :=
      pow_le_pow_left₀ (by norm_num) he2.le 100
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact le_trans (by norm_num) h
  have hx43 : (10 : ℝ) ^ 43 ≤ x := hE100.trans hxE.le
  have hL100 : 100 < Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos 100) hxE
    rwa [Real.log_exp] at h
  have hL0 : 0 < Real.log x := by linarith
  have hsx : (10 : ℝ) ^ 21 ≤ √x := by
    rw [show (10 : ℝ) ^ 21 = √(((10 : ℝ) ^ 21) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) hx43)
  have hss : √x * √x = x := Real.mul_self_sqrt hx0.le
  -- the sums
  have hsubU : ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.range_mono (Nat.ceil_le_floor_add_one x)))
      (fun i _ _ => by positivity)
  have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  have hflpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith [show (2 : ℝ) ≤ 10 ^ 43 by norm_num]
  have hsubL : ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) + 1 / (⌊x⌋₊ : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]
    have h1 : ∑ p ∈ Finset.range ⌊x⌋₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.range_mono (Nat.floor_le_ceil x)))
        (fun i _ _ => by positivity)
    have h2 : (if Nat.Prime ⌊x⌋₊ then (1 : ℝ) / (⌊x⌋₊ : ℝ) else 0) ≤ 1 / (⌊x⌋₊ : ℝ) := by
      split_ifs
      · exact le_rfl
      · positivity
    linarith
  -- the endpoint loss 1/floor(x) is negligible against 1/log x
  have hlogsq : Real.log x ≤ 2 * √x := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    rw [Real.log_sqrt hx0.le] at h
    linarith
  have hend : 1 / (⌊x⌋₊ : ℝ) ≤ 1e-20 / Real.log x := by
    rw [div_le_div_iff₀ hflpos hL0]
    have h1 : (10 : ℝ) ^ 21 * √x ≤ √x * √x := mul_le_mul_of_nonneg_right hsx (Real.sqrt_nonneg x)
    have h2 : (0 : ℝ) ≤ √x := Real.sqrt_nonneg x
    linarith
  constructor
  · -- lower side
    by_cases hbig : 150 < Real.log x
    · have hA := hAxL x hxE
      have herr : (1 : ℝ) / ((20 : ℝ) * Real.log x ^ (3 : ℕ)) +
          (3 : ℝ) / ((16 : ℝ) * Real.log x ^ (4 : ℕ)) ≤ 2.3e-6 / Real.log x := by
        set L := Real.log x with hLdef
        have hL2 : (150 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hbig.le 2
        have hL3' : (150 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hbig.le 3
        have hL3 : (22500 : ℝ) * L ≤ L ^ 3 := by
          have h := mul_le_mul_of_nonneg_left hL2 hL0.le
          have e : L ^ 3 = L * L ^ 2 := by ring
          rw [e]; norm_num at h; linarith
        have hL4 : (3375000 : ℝ) * L ≤ L ^ 4 := by
          have h := mul_le_mul_of_nonneg_left hL3' hL0.le
          have e : L ^ 4 = L * L ^ 3 := by ring
          rw [e]; norm_num at h; linarith
        have e1 : (1 : ℝ) / ((20 : ℝ) * L ^ 3) ≤ (1 / 450000) / L := by
          rw [div_le_div_iff₀ (by positivity) hL0]
          linarith
        have e2 : (3 : ℝ) / ((16 : ℝ) * L ^ 4) ≤ (3 / 54000000) / L := by
          rw [div_le_div_iff₀ (by positivity) hL0]
          linarith
        have e3 : (1 / 450000 : ℝ) / L + (3 / 54000000) / L ≤ 2.3e-6 / L := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) hL0.le
        linarith
      have herr' : (1 : ℝ) / ((20 : ℝ) * Real.log x ^ (3 : ℕ)) +
          (3 : ℝ) / ((16 : ℝ) * Real.log x ^ (4 : ℕ)) ≤ 2.3e-6 * (Real.log x)⁻¹ := by
        rw [← div_eq_mul_inv]; exact herr
      have hend' : 1 / (⌊x⌋₊ : ℝ) ≤ 1e-20 * (Real.log x)⁻¹ := by
        rw [← div_eq_mul_inv]; exact hend
      rw [div_eq_mul_inv (2964e-9 : ℝ) (Real.log x)]
      have hu : 0 < (Real.log x)⁻¹ := inv_pos.mpr hL0
      linarith
    · push Not at hbig
      -- Abel summation between x and X = e^200
      set X1 : ℝ := Real.exp 200 with hX1def
      have hxX1 : x ≤ X1 := by
        rw [hX1def, ← Real.exp_log hx0]
        exact Real.exp_le_exp.mpr (by linarith)
      have hx2 : (2 : ℝ) ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ 43 by norm_num]
      have hlX1 : Real.log X1 = 200 := Real.log_exp 200
      have hX1pos : 0 < X1 := Real.exp_pos 200
      let θ := GoldbachMertensSum.theta
      let w := GoldbachMertensSum.w
      let g := GoldbachMertensSum.g
      have hθ (t : ℝ) : θ t = Chebyshev.theta t := by
        have hset : Icc 1 ⌊t⌋₊ = Ioc 0 ⌊t⌋₊ := by
          ext p
          simp only [mem_Icc, mem_Ioc]
          omega
        simp only [θ, GoldbachMertensSum.theta, Chebyshev.theta, hset]
      have hupT (t : ℝ) (h1 : x ≤ t) (h2 : t ≤ X1) : θ t - t ≤ 2.45299e-12 * t := by
        have h := hRow t (hxE.le.trans h1) h2
        have h' := le_abs_self (Chebyshev.psi t - t)
        have h'' := Chebyshev.theta_le_psi t
        rw [hθ]
        linarith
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
          Real.log (Real.log X1) - Real.log (Real.log x) :=
        GoldbachMertensSmooth.baseline hx2 hxX1
      have hThetaInt : IntervalIntegrable (fun t => θ t * g t) volume x X1 :=
        GoldbachMertensSum.theta_mul_g_integrable hx2 hxX1
      have hIdInt : IntervalIntegrable (fun t : ℝ => t * g t) volume x X1 :=
        GoldbachMertensSmooth.baseline_integrable hx2 hxX1
      have hSub : (∫ t in x..X1, (θ t - t) * g t) =
          (∫ t in x..X1, θ t * g t) - ∫ t in x..X1, t * g t := by
        simp only [sub_mul]
        exact intervalIntegral.integral_sub hThetaInt hIdInt
      have hDeltaInt : IntervalIntegrable (fun t => (θ t - t) * g t) volume x X1 := by
        simpa only [sub_mul] using hThetaInt.sub hIdInt
      -- the integral: theta(t) - t <= eps t
      have hI : (∫ t in x..X1, (θ t - t) * g t) ≤ ∫ t in x..X1, (2.45299e-12 : ℝ) * (t * g t) := by
        apply intervalIntegral.integral_mono_on hxX1 hDeltaInt (hIdInt.const_mul _)
        intro t ht
        have hg : 0 ≤ g t := by
          have h0 : 0 < t := by linarith [ht.1]
          have hl : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          change 0 ≤ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)
          positivity
        have := mul_le_mul_of_nonneg_right (hupT t ht.1 ht.2) hg
        linarith [show (2.45299e-12 : ℝ) * t * g t = 2.45299e-12 * (t * g t) by ring]
      rw [intervalIntegral.integral_const_mul] at hI
      -- int t g = log log X - log log x - X w(X) + x w(x) <= 1.01
      have hwX : X1 * w X1 = 1 / 200 := by
        change X1 * (1 / (X1 * Real.log X1)) = _
        rw [hlX1]
        field_simp
      have hwx : x * w x = 1 / Real.log x := by
        change x * (1 / (x * Real.log x)) = _
        field_simp
      have hll : Real.log (Real.log X1) - Real.log (Real.log x) ≤ 1 := by
        rw [hlX1, ← Real.log_div (by norm_num) hL0.ne']
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 200 / Real.log x by positivity)
        have h2 : 200 / Real.log x ≤ 2 := by
          rw [div_le_iff₀ hL0]
          linarith
        linarith
      have hinvL : 1 / Real.log x ≤ 1 / 100 :=
        one_div_le_one_div_of_le (by norm_num) hL100.le
      have htg : (∫ t in x..X1, t * g t) ≤ 1.02 := by
        linarith
      -- endpoint at X: theta(X) - X <= eps X
      have hEndX : (θ X1 - X1) * w X1 ≤ 2.45299e-12 / 200 := by
        have h := hupT X1 hxX1 le_rfl
        have hw : w X1 = 1 / (X1 * 200) := by
          change 1 / (X1 * Real.log X1) = _
          rw [hlX1]
        rw [hw, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      -- theta(x) - x >= -(eps x + 2 sqrt x log x)
      have hLowx : -(1e-13 : ℝ) ≤ (θ x - x) * w x := by
        have h := hRow x hxE.le hxX1
        have h' := neg_abs_le (Chebyshev.psi x - x)
        have h'' := Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ x by linarith)
        have hw : w x = 1 / (x * Real.log x) := rfl
        rw [hw, hθ, mul_one_div, le_div_iff₀ (by positivity)]
        have key : -(2.45299e-12 * x) - 2 * √x * Real.log x ≤ Chebyshev.theta x - x := by linarith
        have h2 : 2 * √x * Real.log x ≤ 2e-21 * (x * Real.log x) := by
          have h3 : (10 : ℝ) ^ 21 * √x ≤ √x * √x :=
            mul_le_mul_of_nonneg_right hsx (Real.sqrt_nonneg x)
          have h4 := mul_le_mul_of_nonneg_right h3 hL0.le
          rw [hss] at h4
          norm_num at h4
          linarith
        have h5 : 2.45299e-12 * x ≤ 2.5e-14 * (x * Real.log x) := by
          have := mul_le_mul_of_nonneg_left hL100.le hx0.le
          linarith
        have h6 : 0 ≤ x * Real.log x := by positivity
        linarith
      -- Axler at X
      have hAX := hAxL X1 (by rw [hX1def]; exact Real.exp_lt_exp.mpr (by norm_num))
      have hErrA : (1 : ℝ) / ((20 : ℝ) * Real.log X1 ^ (3 : ℕ)) +
          (3 : ℝ) / ((16 : ℝ) * Real.log X1 ^ (4 : ℕ)) ≤ 6.4e-9 := by
        rw [hlX1]; norm_num
      have hbudget : (6.6e-9 : ℝ) ≤ 2964e-9 / Real.log x := by
        rw [le_div_iff₀ hL0]
        linarith
      simp only [sub_mul] at hEndX hLowx
      have hend' : 1 / (⌊x⌋₊ : ℝ) ≤ 1e-22 := by
        rw [div_le_iff₀ hflpos]
        linarith [show (1 : ℝ) + 1e22 ≤ 10 ^ 43 by norm_num]
      linarith
  · -- upper side
    have hA := hAxU x (lt_of_lt_of_le (by norm_num) hx43)
    have herr : (1 : ℝ) / ((20 : ℝ) * Real.log x ^ (3 : ℕ)) +
        (3 : ℝ) / ((16 : ℝ) * Real.log x ^ (4 : ℕ)) ≤ 6836e-9 / Real.log x := by
      set L := Real.log x with hLdef
      have hL2 : (100 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL100.le 2
      have hL3' : (100 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL100.le 3
      have hL3 : (10000 : ℝ) * L ≤ L ^ 3 := by
        have h := mul_le_mul_of_nonneg_left hL2 hL0.le
        have e : L ^ 3 = L * L ^ 2 := by ring
        rw [e]; norm_num at h; linarith
      have hL4 : (1000000 : ℝ) * L ≤ L ^ 4 := by
        have h := mul_le_mul_of_nonneg_left hL3' hL0.le
        have e : L ^ 4 = L * L ^ 3 := by ring
        rw [e]; norm_num at h; linarith
      have e1 : (1 : ℝ) / ((20 : ℝ) * L ^ 3) ≤ (1 / 200000) / L := by
        rw [div_le_div_iff₀ (by positivity) hL0]
        linarith
      have e2 : (3 : ℝ) / ((16 : ℝ) * L ^ 4) ≤ (3 / 16000000) / L := by
        rw [div_le_div_iff₀ (by positivity) hL0]
        linarith
      have e3 : (1 / 200000 : ℝ) / L + (3 / 16000000) / L ≤ 6836e-9 / L := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hL0.le
      linarith
    linarith
