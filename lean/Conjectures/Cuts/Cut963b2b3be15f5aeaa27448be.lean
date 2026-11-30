import Mathlib
import Conjectures.Goldbach.MertensAbelBridge

-- child 1 zh: 端点锚定：在 x = exp 100 处，小于等于该端点的素数倒数和不超过 log 100 加 Meissel-Mertens 常数再加 1e-8。
-- child 1 en: Endpoint anchor at exp 100: the inclusive prime-reciprocal sum up to floor(exp 100) exceeds log 100 plus the Meissel-Mertens constant by at most 1e-8.
-- child 2 zh: Büthe 有限区间切比雪夫下界（Math. Comp. 87, 2018, 定理 2）：在 10^12 ≤ t ≤ 10^19 上 0 ≤ t - θ(t) ≤ 2√t。
-- child 2 en: Buethe finite-range Chebyshev theta bound (Math. Comp. 87, 2018, Theorem 2): on 10^12 <= t <= 10^19, 0 <= t - theta(t) <= 2 sqrt(t).
-- child 3 zh: BKLNW 过渡段切比雪夫显式误差界（Math. Comp. 90, 2021, 表 14）：在 10^19 ≤ t ≤ exp 100 上 |θ(t) - t| ≤ 9e-7 t / log t。
-- child 3 en: BKLNW transition-range explicit Chebyshev theta bound (Math. Comp. 90, 2021, Table 14): on 10^19 <= t <= exp 100, |theta(t) - t| <= 9e-7 t / log t.

set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Cut963b2b3be15f5aeaa27448be
    (hAnchor :
      (∑ p ∈ (Finset.Ioc 0 ⌊Real.exp (100 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (100 : ℝ) +
          (Real.eulerMascheroniConstant +
            ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) +
          (1e-8 : ℝ))
    (hButhe : ∀ t : ℝ, (10 : ℝ) ^ (12 : ℕ) ≤ t → t ≤ (10 : ℝ) ^ (19 : ℕ) →
      0 ≤ t - Chebyshev.theta t ∧ t - Chebyshev.theta t ≤ 2 * Real.sqrt t)
    (hBklnw : ∀ t : ℝ, (10 : ℝ) ^ (19 : ℕ) ≤ t → t ≤ Real.exp (100 : ℝ) →
      |Chebyshev.theta t - t| ≤ (9e-7 : ℝ) * t / Real.log t) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  let theta := GoldbachMertensSum.theta
  let w := GoldbachMertensSum.w
  let g := GoldbachMertensSum.g

  have theta_eq_chebyshev (x : ℝ) : theta x = Chebyshev.theta x := by
    unfold theta GoldbachMertensSum.theta Chebyshev.theta
    have hs : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hs]

  let sumInclusive (x : ℝ) : ℝ :=
    ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

  let sumStrict (x : ℝ) : ℝ :=
    ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

  let constant : ℝ :=
    Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))

  let err (x : ℝ) : ℝ := sumInclusive x - Real.log (Real.log x) - constant
  let edge (x : ℝ) : ℝ := (theta x - x) * w x
  let density (x : ℝ) : ℝ := (x - theta x) * g x

  have w_pos {t : ℝ} (ht : 2 ≤ t) : 0 < w t := by
    have hlog := Real.log_pos (show 1 < t by linarith)
    unfold w GoldbachMertensSum.w
    positivity

  have g_nonneg {t : ℝ} (ht : 2 ≤ t) : 0 ≤ g t := by
    have hlog := Real.log_pos (show 1 < t by linarith)
    unfold g GoldbachMertensSum.g
    positivity

  have density_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable density MeasureTheory.volume a b := by
    unfold density
    simp only [sub_mul]
    exact (GoldbachMertensSmooth.baseline_integrable ha hab).sub
      (GoldbachMertensSum.theta_mul_g_integrable ha hab)

  have err_eq_edge_add_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      err a = err b + edge a - edge b + ∫ t in a..b, density t := by
    have hIncl :
        sumInclusive b - sumInclusive a =
          ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      unfold sumInclusive
      have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
      have hu : (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪
          (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime = (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime := by
        ext p
        by_cases hp : Nat.Prime p
        · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, hp, and_true]
          omega
        · simp [hp]
      have hd : Disjoint ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime)
          ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp hq
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp hq
        omega
      rw [← hu, Finset.sum_union hd]
      ring
    have haForm := GoldbachMertensSum.abel_reciprocal_sum ha hab
    have hbase := GoldbachMertensSmooth.baseline ha hab
    change b * w b - a * w a + (∫ t in a..b, t * g t) =
      Real.log (Real.log b) - Real.log (Real.log a) at hbase
    rw [← hIncl] at haForm
    unfold density edge err
    simp only [sub_mul]
    have hid : IntervalIntegrable (fun t => t * g t) MeasureTheory.volume a b :=
      GoldbachMertensSmooth.baseline_integrable ha hab
    have htheta : IntervalIntegrable (fun t => theta t * g t) MeasureTheory.volume a b :=
      GoldbachMertensSum.theta_mul_g_integrable ha hab
    rw [intervalIntegral.integral_sub hid htheta]
    change sumInclusive b - sumInclusive a =
      theta b * w b - theta a * w a + ∫ t in a..b, theta t * g t at haForm
    linarith

  let start : ℝ := (10 : ℝ) ^ (12 : ℕ)
  let split : ℝ := (10 : ℝ) ^ (19 : ℕ)
  let top : ℝ := Real.exp (100 : ℝ)

  have two_le_start : 2 ≤ start := by norm_num [start]
  have start_le_split : start ≤ split := by norm_num [start, split]

  have split_le_top : split ≤ top := by
    have h4 : (4 : ℝ) ≤ Real.exp 3 :=
      (by norm_num : (4 : ℝ) ≤ 3 + 1).trans (Real.add_one_le_exp 3)
    have hpow : (4 : ℝ) ^ (33 : ℕ) ≤ Real.exp 3 ^ (33 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h4 33
    have hexp99 : Real.exp 3 ^ (33 : ℕ) = Real.exp 99 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h99 : Real.exp 99 ≤ top := Real.exp_le_exp.mpr (by norm_num)
    have hnum : split ≤ (4 : ℝ) ^ (33 : ℕ) := by norm_num [split]
    exact hnum.trans (hpow.trans (hexp99.le.trans h99))

  have log_ge_24 {x : ℝ} (hx : start ≤ x) : 24 ≤ Real.log x := by
    have h2 : (2 : ℝ) ^ (36 : ℕ) ≤ x := (by norm_num [start] : (2 : ℝ) ^ (36 : ℕ) ≤ start).trans hx
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (36 : ℕ)) h2
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]

  have log_le_100 {x : ℝ} (hx : start ≤ x) (hxTop : x ≤ top) : Real.log x ≤ 100 := by
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num [start]) hx
    have h := Real.log_le_log hxpos hxTop
    simpa [top] using h

  have inv_log_le {x : ℝ} (hx : start ≤ x) : 1 / Real.log x ≤ 1 / 24 :=
    one_div_le_one_div_of_le (by norm_num) (log_ge_24 hx)

  have inv_sqrt_le {x : ℝ} (hx : start ≤ x) : (Real.sqrt x)⁻¹ ≤ (1e-6 : ℝ) := by
    have hs : (1000000 : ℝ) ≤ Real.sqrt x := by
      have h := Real.sqrt_le_sqrt hx
      rw [show start = (1000000 : ℝ) ^ (2 : ℕ) by norm_num [start],
        Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)] at h
      exact h
    rw [inv_eq_one_div]
    calc
      1 / Real.sqrt x ≤ 1 / (1000000 : ℝ) := one_div_le_one_div_of_le (by norm_num) hs
      _ = (1e-6 : ℝ) := by norm_num

  let tailKernel (t : ℝ) : ℝ := 1 / (t * Real.log t ^ 2)
  let midKernel (t : ℝ) : ℝ := 1 / (2 * t * Real.sqrt t)

  have tailKernel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tailKernel t := by
    unfold tailKernel
    positivity

  have midKernel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ midKernel t := by
    unfold midKernel
    positivity

  have tailKernel_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      (∫ t in a..b, tailKernel t) ≤ 1 / Real.log a := by
    have hpos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t ∧ 0 < Real.log t := by
      rw [Set.uIcc_of_le hab] at ht
      have ht₂ := ha.trans ht.1
      exact ⟨by linarith, Real.log_pos (by linarith)⟩
    have hInt : IntervalIntegrable tailKernel MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      obtain ⟨ht₀, hl⟩ := hpos t ht
      unfold tailKernel
      have hd : ContinuousAt (fun y : ℝ => y * Real.log y ^ 2) t :=
        continuousAt_id.mul ((Real.continuousAt_log ht₀.ne').pow 2)
      exact (continuousAt_const.div hd
        (mul_ne_zero ht₀.ne' (pow_ne_zero _ hl.ne'))).continuousWithinAt
    have hDeriv (t : ℝ) (ht : t ∈ Set.uIcc a b) :
        HasDerivAt (fun s => -(Real.log s)⁻¹) (tailKernel t) t := by
      obtain ⟨ht₀, hl⟩ := hpos t ht
      convert ((Real.hasDerivAt_log ht₀.ne').inv hl.ne').neg using 1
      unfold tailKernel
      field_simp [ht₀.ne', hl.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
    have hb : 2 ≤ b := ha.trans hab
    have hlog := Real.log_pos (show 1 < b by linarith)
    simp only [one_div]
    linarith [inv_nonneg.mpr hlog.le]

  have midKernel_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      (∫ t in a..b, midKernel t) ≤ (Real.sqrt a)⁻¹ := by
    have hpos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t := by
      rw [Set.uIcc_of_le hab] at ht
      linarith [ha.trans ht.1]
    have hInt : IntervalIntegrable midKernel MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have ht₀ := hpos t ht
      have hs := Real.sqrt_pos.2 ht₀
      unfold midKernel
      have hd : ContinuousAt (fun y : ℝ => 2 * y * Real.sqrt y) t :=
        ((continuousAt_const (y := (2 : ℝ))).mul continuousAt_id).mul
          Real.continuous_sqrt.continuousAt
      exact (continuousAt_const.div hd
        (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ht₀.ne') hs.ne')).continuousWithinAt
    have hDeriv (t : ℝ) (ht : t ∈ Set.uIcc a b) :
        HasDerivAt (fun s => -(Real.sqrt s)⁻¹) (midKernel t) t := by
      have ht₀ := hpos t ht
      have hs := Real.sqrt_pos.2 ht₀
      have hs2 := Real.sq_sqrt ht₀.le
      convert ((Real.hasDerivAt_sqrt ht₀.ne').inv hs.ne').neg using 1
      unfold midKernel
      field_simp [ht₀.ne', hs.ne']
      nlinarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
    linarith [inv_nonneg.mpr (Real.sqrt_nonneg b)]

  have large_edge {t : ℝ} (ht : split ≤ t) (htTop : t ≤ top) :
      |edge t| ≤ (9e-7 : ℝ) / Real.log t ^ 2 := by
    have ht₂ := two_le_start.trans (start_le_split.trans ht)
    have ht₀ : 0 < t := by linarith
    have hl := Real.log_pos (show 1 < t by linarith)
    unfold edge
    rw [abs_mul, abs_of_nonneg (w_pos ht₂).le]
    calc
      |theta t - t| * w t ≤ (9e-7 : ℝ) * t / Real.log t * w t :=
        mul_le_mul_of_nonneg_right (by simpa only [theta_eq_chebyshev] using hBklnw t ht htTop)
          (w_pos ht₂).le
      _ = (9e-7 : ℝ) / Real.log t ^ 2 := by
        unfold w GoldbachMertensSum.w
        field_simp [ht₀.ne', hl.ne']

  have edge_upper {a : ℝ} (ha : start ≤ a) (haTop : a ≤ top) :
      edge a ≤ (5e-8 : ℝ) / Real.log a := by
    have ha₂ := two_le_start.trans ha
    have hla : 0 < Real.log a := Real.log_pos (by linarith)
    by_cases hsplit : a ≤ split
    · have hB := (hButhe a ha hsplit).1
      rw [← theta_eq_chebyshev] at hB
      have hneg : edge a ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (w_pos ha₂).le
      exact hneg.trans (by positivity)
    · have hUpper : (9e-7 : ℝ) / Real.log a ^ 2 ≤ (5e-8 : ℝ) / Real.log a := by
        rw [div_le_div_iff₀ (by positivity) hla]
        have h := mul_nonneg hla.le (sub_nonneg.mpr (log_ge_24 ha))
        nlinarith
      exact (le_abs_self _).trans ((large_edge (le_of_not_ge hsplit) haTop).trans hUpper)

  have neg_edge_top {a : ℝ} (ha : start ≤ a) (haTop : a ≤ top) :
      -edge top ≤ (1e-8 : ℝ) / Real.log a := by
    have hla : 0 < Real.log a := Real.log_pos (by linarith [two_le_start.trans ha])
    have hla100 := log_le_100 ha haTop
    have htop : |edge top| ≤ (9e-7 : ℝ) / (100 : ℝ) ^ 2 := by
      simpa [top] using large_edge split_le_top le_rfl
    have habs : -edge top ≤ (1e-10 : ℝ) := by
      have h1 := neg_le_abs (edge top)
      have h2 : (9e-7 : ℝ) / (100 : ℝ) ^ 2 ≤ (1e-10 : ℝ) := by norm_num
      linarith
    have hbound : (1e-10 : ℝ) ≤ (1e-8 : ℝ) / Real.log a := by
      rw [le_div_iff₀ hla]
      linarith
    exact habs.trans hbound

  have err_top_upper {a : ℝ} (ha : start ≤ a) (haTop : a ≤ top) :
      err top ≤ (1e-6 : ℝ) / Real.log a := by
    have hla : 0 < Real.log a := Real.log_pos (by linarith [two_le_start.trans ha])
    have hla100 := log_le_100 ha haTop
    have hlogtop : Real.log (Real.log top) = Real.log (100 : ℝ) := by
      simp [top]
    have herr : err top ≤ (1e-8 : ℝ) := by
      unfold err sumInclusive constant
      rw [hlogtop]
      linarith [hAnchor]
    have hbound : (1e-8 : ℝ) ≤ (1e-6 : ℝ) / Real.log a := by
      rw [le_div_iff₀ hla]
      linarith
    exact herr.trans hbound

  have tail_density {t : ℝ} (ht : split ≤ t) (htTop : t ≤ top) :
      |density t| ≤ (9.5e-7 : ℝ) * tailKernel t := by
    have htStart := start_le_split.trans ht
    have ht₂ := two_le_start.trans htStart
    have ht₀ : 0 < t := by linarith
    have hl := Real.log_pos (show 1 < t by linarith)
    unfold density
    rw [abs_mul, abs_of_nonneg (g_nonneg ht₂), abs_sub_comm]
    calc
      |theta t - t| * g t ≤ (9e-7 : ℝ) * t / Real.log t * g t :=
        mul_le_mul_of_nonneg_right (by simpa only [theta_eq_chebyshev] using hBklnw t ht htTop)
          (g_nonneg ht₂)
      _ = ((9e-7 : ℝ) * (1 + 1 / Real.log t)) * tailKernel t := by
        unfold g GoldbachMertensSum.g tailKernel
        field_simp [ht₀.ne', hl.ne']
      _ ≤ (9.5e-7 : ℝ) * tailKernel t :=
        mul_le_mul_of_nonneg_right (by linarith [inv_log_le htStart])
          (tailKernel_nonneg ht₀.le)

  have mid_density {a t : ℝ} (ha : start ≤ a) (hat : a ≤ t) (ht : t ≤ split) :
      density t ≤ (4.2 : ℝ) / Real.log a * midKernel t := by
    have htStart := ha.trans hat
    have ht₂ := two_le_start.trans htStart
    have ht₀ : 0 < t := by linarith
    have ha₀ : 0 < a := by linarith [two_le_start.trans ha]
    have hal := Real.log_pos (show 1 < a by linarith [two_le_start.trans ha])
    have hl := Real.log_pos (show 1 < t by linarith)
    have hs := Real.sqrt_pos.2 ht₀
    have hs2 := Real.sq_sqrt ht₀.le
    have hlogMono := Real.log_le_log ha₀ hat
    have he := (hButhe t htStart ht).2
    rw [← theta_eq_chebyshev] at he
    calc
      density t ≤ (2 * Real.sqrt t) * g t :=
        mul_le_mul_of_nonneg_right he (g_nonneg ht₂)
      _ = ((4 * (1 + 1 / Real.log t)) / Real.log t) * midKernel t := by
        unfold g GoldbachMertensSum.g midKernel
        field_simp [ht₀.ne', hs.ne', hl.ne']
        linear_combination 4 * hs2
      _ ≤ (4.2 : ℝ) / Real.log a * midKernel t := by
        apply mul_le_mul_of_nonneg_right _ (midKernel_nonneg ht₀.le)
        calc
          (4 * (1 + 1 / Real.log t)) / Real.log t ≤ (4.2 : ℝ) / Real.log t :=
            div_le_div_of_nonneg_right (by linarith [inv_log_le htStart]) hl.le
          _ ≤ (4.2 : ℝ) / Real.log a :=
            div_le_div_of_nonneg_left (by norm_num) hal hlogMono

  have tail_integral {a b : ℝ} (ha : split ≤ a) (hab : a ≤ b) (hb : b ≤ top) :
      (∫ t in a..b, density t) ≤ (9.5e-7 : ℝ) / Real.log a := by
    have ha₂ := two_le_start.trans (start_le_split.trans ha)
    have hInt : IntervalIntegrable (fun t => (9.5e-7 : ℝ) * tailKernel t) MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro t ht
      have ht₂ := ha₂.trans ht.1
      have ht₀ : t ≠ 0 := by linarith
      have hl := (Real.log_pos (show 1 < t by linarith)).ne'
      unfold tailKernel
      exact (show ContinuousAt (fun t : ℝ => (9.5e-7 : ℝ) *
          (1 / (t * Real.log t ^ 2))) t by
        fun_prop (disch := positivity)).continuousWithinAt
    have habs : |∫ t in a..b, density t| ≤ (9.5e-7 : ℝ) / Real.log a := by
      calc
        |∫ t in a..b, density t| ≤ ∫ t in a..b, (9.5e-7 : ℝ) * tailKernel t := by
          rw [← Real.norm_eq_abs]
          apply intervalIntegral.norm_integral_le_of_norm_le hab _ hInt
          refine Filter.Eventually.of_forall ?_
          intro t ht
          simpa only [Real.norm_eq_abs] using tail_density (ha.trans ht.1.le) (ht.2.trans hb)
        _ ≤ (9.5e-7 : ℝ) / Real.log a := by
          rw [intervalIntegral.integral_const_mul, ← mul_one_div]
          exact mul_le_mul_of_nonneg_left (tailKernel_integral ha₂ hab) (by norm_num)
    exact (le_abs_self _).trans habs

  have mid_integral {a b : ℝ} (ha : start ≤ a) (hab : a ≤ b) (hb : b ≤ split) :
      (∫ t in a..b, density t) ≤ (4.2e-6 : ℝ) / Real.log a := by
    have ha₂ := two_le_start.trans ha
    have hla : 0 < Real.log a := Real.log_pos (by linarith)
    have hInt : IntervalIntegrable (fun t => (4.2 : ℝ) / Real.log a * midKernel t) MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro t ht
      have ht₂ := ha₂.trans ht.1
      have ht₀ : 0 < t := by linarith
      have hs := Real.sqrt_pos.2 ht₀
      unfold midKernel
      exact (show ContinuousAt (fun t : ℝ => (4.2 : ℝ) / Real.log a *
        (1 / (2 * t * Real.sqrt t))) t by
        fun_prop (disch := positivity)).continuousWithinAt
    calc
      (∫ t in a..b, density t) ≤ ∫ t in a..b, (4.2 : ℝ) / Real.log a * midKernel t :=
        intervalIntegral.integral_mono_on hab (density_integrable ha₂ hab) hInt
          (fun _ ht => mid_density ha ht.1 (ht.2.trans hb))
      _ ≤ (4.2 : ℝ) / Real.log a * (Real.sqrt a)⁻¹ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (midKernel_integral ha₂ hab) (by positivity)
      _ ≤ (4.2 : ℝ) / Real.log a * (1e-6 : ℝ) :=
        mul_le_mul_of_nonneg_left (inv_sqrt_le ha) (by positivity)
      _ = (4.2e-6 : ℝ) / Real.log a := by ring

  have density_integral_upper {a : ℝ} (ha : start ≤ a) (haTop : a ≤ top) :
      (∫ t in a..top, density t) ≤ (5.15e-6 : ℝ) / Real.log a := by
    have ha₂ := two_le_start.trans ha
    have hla : 0 < Real.log a := Real.log_pos (by linarith)
    by_cases hsplit : a ≤ split
    · have hlog := Real.log_le_log (show 0 < a by linarith) hsplit
      have hmono : (9.5e-7 : ℝ) / Real.log split ≤ (9.5e-7 : ℝ) / Real.log a :=
        div_le_div_of_nonneg_left (by norm_num) hla hlog
      have htail := (tail_integral le_rfl split_le_top le_rfl).trans hmono
      have hmid := mid_integral ha hsplit le_rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (density_integrable ha₂ hsplit)
            (density_integrable (two_le_start.trans start_le_split) split_le_top)]
      simp only [div_eq_mul_inv] at hmid htail ⊢
      linarith
    · exact (tail_integral (le_of_not_ge hsplit) haTop le_rfl).trans
        (div_le_div_of_nonneg_right (by norm_num) hla.le)

  have inclusive_upper (a : ℝ) (ha : start ≤ a) (haTop : a ≤ top) :
      sumInclusive a ≤ Real.log (Real.log a) + constant + 6836e-9 / Real.log a := by
    have ha₂ := two_le_start.trans ha
    have hla : 0 < Real.log a := Real.log_pos (by linarith)
    have hid := err_eq_edge_add_integral ha₂ haTop
    have h1 := err_top_upper ha haTop
    have h2 := edge_upper ha haTop
    have h3 := neg_edge_top ha haTop
    have h4 := density_integral_upper ha haTop
    have herr : err a ≤ (6.21e-6 : ℝ) / Real.log a := by
      simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
      linarith
    have hslack : (6.21e-6 : ℝ) / Real.log a ≤ 6836e-9 / Real.log a :=
      div_le_div_of_nonneg_right (by norm_num) hla.le
    have herr' := herr.trans hslack
    unfold err at herr'
    linarith

  have sumInclusive_eventually_eq_sumStrict {x : ℝ} (hx : 1 < x) :
      ∀ᶠ t in nhdsWithin x (Set.Iio x), sumInclusive t = sumStrict x := by
    let n := ⌈x⌉₊
    have hn : 0 < n := Nat.ceil_pos.mpr (by linarith)
    have hpred : ((n - 1 : ℕ) : ℝ) < x :=
      Nat.lt_ceil.mp (by omega : n - 1 < ⌈x⌉₊)
    have hevent : ∀ᶠ t in nhdsWithin x (Set.Iio x), ((n - 1 : ℕ) : ℝ) < t :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hpred)
    have hleft : ∀ᶠ t in nhdsWithin x (Set.Iio x), t ∈ Set.Iio x := self_mem_nhdsWithin
    filter_upwards [hevent, hleft] with t ht ht'
    have hfloor : ⌊t⌋₊ = n - 1 := by
      have hlo : n - 1 ≤ ⌊t⌋₊ :=
        (Nat.le_floor_iff (by linarith [show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by positivity])).2 ht.le
      have hup : ⌊t⌋₊ < n := by
        apply (Nat.floor_lt (by linarith [show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by positivity])).2
        exact lt_of_lt_of_le ht' (Nat.le_ceil x)
      omega
    unfold sumInclusive sumStrict
    congr 1
    ext p
    by_cases hp : Nat.Prime p
    · have hp₀ := hp.pos
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range, hfloor, hp, and_true]
      change (0 < p ∧ p ≤ n - 1) ↔ p < n
      omega
    · simp [hp]

  intro x1 hx1 hxTop
  have hx1_gt1 : 1 < x1 := lt_trans (by norm_num) hx1
  have hne : x1 ≠ 0 := by linarith
  have hl := Real.log_pos hx1_gt1
  have hlog : ContinuousAt Real.log x1 := Real.continuousAt_log hne
  have hloglog : ContinuousAt (fun t => Real.log (Real.log t)) x1 :=
    (Real.continuousAt_log hl.ne').comp hlog
  have hupp : ContinuousAt (fun t : ℝ => Real.log (Real.log t) + constant +
        6836e-9 / Real.log t) x1 :=
    (hloglog.add continuousAt_const).add (continuousAt_const.div hlog hl.ne')
  have heLo : ∀ᶠ t in nhdsWithin x1 (Set.Iio x1), start < t :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hx1)
  have heHi : ∀ᶠ t in nhdsWithin x1 (Set.Iio x1), t ∈ Set.Iio x1 := self_mem_nhdsWithin
  have hnebot : (nhdsWithin x1 (Set.Iio x1)).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨(0 : ℝ), by linarith⟩
  have hsEq := sumInclusive_eventually_eq_sumStrict hx1_gt1
  refine le_of_tendsto_of_tendsto (b := nhdsWithin x1 (Set.Iio x1)) tendsto_const_nhds
    (hupp.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [heLo, heHi, hsEq] with t htLo htHi hEq
  have htTop : t ≤ top := le_of_lt (lt_of_lt_of_le htHi hxTop)
  exact hEq.symm.trans_le (inclusive_upper t htLo.le htTop)
