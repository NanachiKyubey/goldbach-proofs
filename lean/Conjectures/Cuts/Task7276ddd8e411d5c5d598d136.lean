import Mathlib

namespace Task7276Aux

open Finset

/-- Primes in `(A, A+M]` divide `choose (A+M) M`, and a Chernoff-type bound for the binomial. -/
lemma prime_window (A M : ℕ) (hMA : M ≤ A) (y : ℝ) (hy : 0 < y) :
    ∑ p ∈ Ioc A (A + M) with p.Prime, Real.log p ≤ M * Real.log (1 / y) + y * (A + M) := by
  set T := (Ioc A (A + M)).filter Nat.Prime with hT
  have hdvd : (∏ p ∈ T, p) ∣ (A + M).choose M := by
    refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
    · exact (Finset.mem_filter.mp hp).2.prime
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hA, hAM⟩ := Finset.mem_Ioc.mp hp1
      have h1 : p ∣ (A + M).choose M * A.factorial * M.factorial := by
        rw [Nat.add_choose_mul_factorial_mul_factorial]
        exact (Nat.Prime.dvd_factorial hp2).2 (by omega)
      rcases (Nat.Prime.dvd_mul hp2).1 h1 with h | h
      · rcases (Nat.Prime.dvd_mul hp2).1 h with h | h
        · exact h
        · exact absurd ((Nat.Prime.dvd_factorial hp2).1 h) (by omega)
      · exact absurd ((Nat.Prime.dvd_factorial hp2).1 h) (by omega)
  have hCpos : 0 < (A + M).choose M := Nat.choose_pos (by omega)
  have hle : (∏ p ∈ T, p) ≤ (A + M).choose M := Nat.le_of_dvd hCpos hdvd
  have hlog : ∑ p ∈ T, Real.log p ≤ Real.log ((A + M).choose M : ℝ) := by
    rw [← Real.log_prod (fun p hp => by
      have := (Finset.mem_filter.mp hp).2.pos
      positivity)]
    apply Real.log_le_log
    · exact Finset.prod_pos (fun p hp => by
        have := (Finset.mem_filter.mp hp).2.pos
        positivity)
    · rw [← Nat.cast_prod]
      exact_mod_cast hle
  have hbin : y ^ M * ((A + M).choose M : ℝ) ≤ (1 + y) ^ (A + M) := by
    have h := add_pow y 1 (A + M)
    rw [add_comm 1 y, h]
    have h2 := Finset.single_le_sum
      (f := fun m => y ^ m * 1 ^ (A + M - m) * ((A + M).choose m : ℝ))
      (s := Finset.range (A + M + 1)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (show M < A + M + 1 by omega))
    simpa using h2
  have hC' : (0 : ℝ) < ((A + M).choose M : ℝ) := by exact_mod_cast hCpos
  have h3 := Real.log_le_log (by positivity) hbin
  rw [Real.log_mul (by positivity) hC'.ne', Real.log_pow, Real.log_pow] at h3
  have h4 : Real.log (1 + y) ≤ y := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)
    linarith
  have h5 : Real.log (1 / y) = - Real.log y := by rw [one_div, Real.log_inv]
  have h6 : ((A + M : ℕ) : ℝ) * Real.log (1 + y) ≤ ((A + M : ℕ) : ℝ) * y :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [h5]
  push_cast at h3 h6
  linarith

lemma theta_window (a b d : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (1 + d) * a)
    (hd : 0 < d) (hd' : d ≤ 1 / 10 ^ 13) :
    Chebyshev.theta b - Chebyshev.theta a ≤ 14 * (1 + d * a) + 1 / 10 ^ 6 * b := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hfl
  have hA1 : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha)
  have hA1' : (1 : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast hA1
  have hfa : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
  have hfb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hMr : (⌊b⌋₊ : ℝ) = ⌊a⌋₊ + M := by exact_mod_cast hM
  have hMd : (M : ℝ) < d * a + 1 := by nlinarith
  have hMA : M ≤ ⌊a⌋₊ := by
    have : (M : ℝ) < ⌊a⌋₊ + 1 := by
      have : d * a ≤ 1 / 10 ^ 13 * a := mul_le_mul_of_nonneg_right hd' (by linarith)
      norm_num at this
      linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hy : (0 : ℝ) < Real.exp (-14) := Real.exp_pos _
  have h := prime_window ⌊a⌋₊ M hMA (Real.exp (-14)) hy
  have hl : Real.log (1 / Real.exp (-14)) = 14 := by
    rw [one_div, Real.log_inv, Real.log_exp]; norm_num
  have hexp : Real.exp (-14) ≤ 1 / 10 ^ 6 := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    have h1 : Real.exp 14 = Real.exp 1 ^ 14 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc (10 : ℝ) ^ 6 ≤ 2.718 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := by
        have := Real.exp_one_gt_d9
        gcongr
        linarith
  have hdiff : Chebyshev.theta b - Chebyshev.theta a
      = ∑ p ∈ Ioc ⌊a⌋₊ (⌊a⌋₊ + M) with p.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [hM, sub_eq_iff_eq_add, add_comm (∑ p ∈ Ioc ⌊a⌋₊ (⌊a⌋₊ + M) with p.Prime, Real.log p), Finset.sum_filter, Finset.sum_filter,
      Finset.sum_filter]
    exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (by omega)).symm
  rw [hdiff]
  rw [hl] at h
  have hy2 : Real.exp (-14) * (⌊a⌋₊ + M) ≤ 1 / 10 ^ 6 * b := by
    rw [← hMr]
    exact mul_le_mul hexp hfb (by positivity) (by positivity)
  linarith

/-- `psi - theta`. -/
noncomputable def g (x : ℝ) : ℝ := Chebyshev.psi x - Chebyshev.theta x

lemma g_eq {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊Real.log x / Real.log 2⌋₊ ≤ N) (hN1 : 1 ≤ N) :
    g x = ∑ n ∈ Ioc 1 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
  unfold g
  rw [Chebyshev.psi_eq_sum_theta' hx hN, ← Finset.add_sum_Ioc_eq_sum_Icc hN1]
  simp

lemma g_eq_of_le {x Y : ℝ} (hx : 1 ≤ x) (hxY : x ≤ Y) {N : ℕ}
    (hN : ⌊Real.log Y / Real.log 2⌋₊ ≤ N) (hN1 : 1 ≤ N) :
    g x = ∑ n ∈ Ioc 1 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
  refine g_eq (by linarith) (le_trans (Nat.floor_mono ?_) hN) hN1
  have := Real.log_le_log (by linarith) hxY
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  gcongr

lemma g_nonneg (x : ℝ) : 0 ≤ g x := sub_nonneg.mpr (Chebyshev.theta_le_psi x)

lemma g_mono {x Y : ℝ} (hx : 1 ≤ x) (hxY : x ≤ Y) : g x ≤ g Y := by
  set N := max 1 ⌊Real.log Y / Real.log 2⌋₊
  rw [g_eq_of_le hx hxY (le_max_right 1 _) (le_max_left _ _),
    g_eq_of_le (hx.trans hxY) le_rfl (le_max_right 1 _) (le_max_left _ _)]
  refine Finset.sum_le_sum fun n hn => Chebyshev.theta_mono ?_
  exact Real.rpow_le_rpow (by linarith) hxY (by positivity)

lemma g_meas : Measurable g :=
  Chebyshev.psi_mono.measurable.sub Chebyshev.theta_mono.measurable

lemma g_int (a b : ℝ) : IntervalIntegrable g MeasureTheory.volume a b :=
  (Chebyshev.psi_mono.intervalIntegrable).sub (Chebyshev.theta_mono.intervalIntegrable)

lemma g_comp_int (c a b : ℝ) (hc : 0 ≤ c) :
    IntervalIntegrable (fun t => g (c * t)) MeasureTheory.volume a b := by
  have hm : Monotone (fun t : ℝ => c * t) := fun s t h => mul_le_mul_of_nonneg_left h hc
  exact ((Chebyshev.psi_mono.comp hm).intervalIntegrable).sub
    ((Chebyshev.theta_mono.comp hm).intervalIntegrable)

/-- Telescoping bound for the first moment. -/
lemma first_moment (d X : ℝ) (hd : 0 < d) (hX : 1 ≤ X) :
    ∫ t in (1 : ℝ)..X, (g ((1 + d) * t) - g t) ≤ d * X * g ((1 + d) * X) := by
  have hXY : X ≤ (1 + d) * X := by nlinarith
  rw [intervalIntegral.integral_sub (g_comp_int _ _ _ (by linarith)) (g_int _ _),
    intervalIntegral.integral_comp_mul_left g (show (1 + d) ≠ 0 by linarith), mul_one, smul_eq_mul]
  have hI0 : 0 ≤ ∫ t in (1 + d)..((1 + d) * X), g t :=
    intervalIntegral.integral_nonneg (by nlinarith) (fun t _ => g_nonneg t)
  have h1 : (1 + d)⁻¹ * ∫ t in (1 + d)..((1 + d) * X), g t ≤ ∫ t in (1 + d)..((1 + d) * X), g t := by
    have : (1 + d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  have h2 : 0 ≤ ∫ t in (1 : ℝ)..(1 + d), g t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => g_nonneg t)
  have e1 := intervalIntegral.integral_add_adjacent_intervals (g_int 1 (1 + d))
    (g_int (1 + d) ((1 + d) * X))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (g_int 1 X) (g_int X ((1 + d) * X))
  have h3 : ∫ t in X..((1 + d) * X), g t ≤ ∫ t in X..((1 + d) * X), g ((1 + d) * X) := by
    refine intervalIntegral.integral_mono_on hXY (g_int _ _) (by simp) (fun t ht => ?_)
    exact g_mono (hX.trans ht.1) ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  have : (1 + d) * X - X = d * X := by ring
  rw [this] at h3
  linarith

lemma sum_split (F : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (B2 B3 : ℝ) (h2 : F 2 ≤ B2) (hB3 : 0 ≤ B3)
    (h3 : ∀ n, 3 ≤ n → F n ≤ B3) : ∑ n ∈ Ioc 1 N, F n ≤ B2 + N * B3 := by
  rw [← Finset.sum_Ioc_consecutive F (show 1 ≤ 2 by norm_num) hN]
  have e : Ioc 1 2 = ({2} : Finset ℕ) := by decide
  rw [e, Finset.sum_singleton]
  have h := Finset.sum_le_card_nsmul (Ioc 2 N) F B3
    (fun n hn => h3 n (by have := (Finset.mem_Ioc.mp hn).1; omega))
  rw [Nat.card_Ioc, nsmul_eq_mul] at h
  have : ((N - 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 2
  nlinarith

lemma second_moment (d X S : ℝ) (hd : 0 < d) (hX : 1 ≤ X) (hS : 0 ≤ S)
    (h : ∀ t, 1 ≤ t → t ≤ X → g ((1 + d) * t) - g t ≤ S) :
    ∫ t in (1 : ℝ)..X, (g ((1 + d) * t) - g t) ^ 2 ≤ S * (d * X * g ((1 + d) * X)) := by
  have hint : IntervalIntegrable (fun t => g ((1 + d) * t) - g t) MeasureTheory.volume 1 X :=
    (g_comp_int _ _ _ (by linarith)).sub (g_int _ _)
  have hnn : ∀ t, 1 ≤ t → 0 ≤ g ((1 + d) * t) - g t := fun t ht =>
    sub_nonneg.mpr (g_mono ht (by nlinarith))
  have hmeas : Measurable (fun t => (g ((1 + d) * t) - g t) ^ 2) :=
    ((g_meas.comp (measurable_const_mul (1 + d))).sub g_meas).pow_const 2
  have hpt : ∀ t, 1 ≤ t → t ≤ X →
      (g ((1 + d) * t) - g t) ^ 2 ≤ S * (g ((1 + d) * t) - g t) := fun t h1 h2 => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h t h1 h2) (hnn t h1)
  have hint2 : IntervalIntegrable (fun t => (g ((1 + d) * t) - g t) ^ 2)
      MeasureTheory.volume 1 X := by
    refine (hint.const_mul S).mono_fun' hmeas.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    rw [Set.uIoc_of_le hX] at ht
    show ‖(g ((1 + d) * t) - g t) ^ 2‖ ≤ S * (g ((1 + d) * t) - g t)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt t ht.1.le ht.2
  calc ∫ t in (1 : ℝ)..X, (g ((1 + d) * t) - g t) ^ 2
      ≤ ∫ t in (1 : ℝ)..X, S * (g ((1 + d) * t) - g t) :=
        intervalIntegral.integral_mono_on hX hint2 (hint.const_mul S)
          (fun t ht => hpt t ht.1 ht.2)
    _ = S * ∫ t in (1 : ℝ)..X, (g ((1 + d) * t) - g t) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (first_moment d X hd hX) hS

/-- `log X` is at most `X^(1/6) / 29` beyond `10^19`. -/
lemma log_bound (z : ℝ) (hz : 1467 ≤ z) : Real.log (z ^ 6) ≤ z / 29 := by
  have hz0 : 0 < z := by linarith
  have h1 : Real.log z = Real.log 1467 + Real.log (z / 1467) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  have h2 : Real.log (z / 1467) ≤ z / 1467 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : Real.log 1467 ≤ 7.63 := by
    have h : Real.log 1467 ≤ Real.log (2 ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    have := Real.log_two_lt_d9
    push_cast at h
    linarith
  rw [Real.log_pow]
  push_cast
  linarith

theorem main (X d : ℝ) (hX : (10 : ℝ) ^ 19 ≤ X) (hd : 0 < d) (hd' : d ≤ 1 / 10 ^ 13) :
    ∫ t in (1 : ℝ)..X, (g ((1 + d) * t) - g t) ^ 2 ≤ 1 / 100000 * d * X ^ 2 := by
  have hX1 : (1 : ℝ) ≤ X := le_trans (by norm_num) hX
  have hX0 : (0 : ℝ) < X := by linarith
  obtain ⟨z, hz0, hzX⟩ : ∃ z : ℝ, 0 < z ∧ z ^ 6 = X := by
    refine ⟨X ^ ((1 : ℝ) / 6), by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hz : 1467 ≤ z := by
    by_contra hc
    rw [not_le] at hc
    have : z ^ 6 < 1467 ^ 6 := pow_lt_pow_left₀ hc hz0.le (by norm_num)
    rw [hzX] at this
    norm_num at this hX
    linarith
  have hlog := log_bound z hz
  rw [hzX] at hlog
  set Y := (1 + d) * X with hY
  have hXY : X ≤ Y := by rw [hY]; nlinarith
  have hY1 : 1 ≤ Y := hX1.trans hXY
  have hd1 : d ≤ 1 / 1000 := hd'.trans (by norm_num)
  set N := ⌊Real.log Y / Real.log 2⌋₊ with hNdef
  have hl2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlY : Real.log Y ≤ z / 29 + 1 / 1000 := by
    rw [hY, Real.log_mul (by linarith) hX0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + d by linarith)
    linarith
  have hN2 : 2 ≤ N := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by linarith)]
    have : Real.log (2 ^ 2) ≤ Real.log Y := by
      apply Real.log_le_log (by norm_num)
      refine le_trans ?_ (hX.trans hXY)
      norm_num
    rw [Real.log_pow] at this
    exact_mod_cast this
  have hNz : (N : ℝ) ≤ z / 20 := by
    have h1 : (N : ℝ) ≤ Real.log Y / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hY1) (by linarith))
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- root bounds
  have root2 : ∀ t, 1 ≤ t → t ≤ X → t ^ ((1 : ℝ) / (2 : ℕ)) ≤ z ^ 3 := by
    intro t h1 h2
    calc t ^ ((1 : ℝ) / (2 : ℕ)) ≤ (z ^ 6) ^ ((1 : ℝ) / (2 : ℕ)) :=
          Real.rpow_le_rpow (by linarith) (by rw [hzX]; exact h2) (by positivity)
      _ = z ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le, ← Real.rpow_natCast]; norm_num
  have root3 : ∀ t, 1 ≤ t → t ≤ X → ∀ n : ℕ, 3 ≤ n → t ^ ((1 : ℝ) / n) ≤ z ^ 2 := by
    intro t h1 h2 n hn
    calc t ^ ((1 : ℝ) / n) ≤ t ^ ((1 : ℝ) / (3 : ℕ)) := by
          apply Real.rpow_le_rpow_of_exponent_le h1
          have : (3 : ℝ) ≤ n := by exact_mod_cast hn
          push_cast
          gcongr
      _ ≤ (z ^ 6) ^ ((1 : ℝ) / (3 : ℕ)) :=
          Real.rpow_le_rpow (by linarith) (by rw [hzX]; exact h2) (by positivity)
      _ = z ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le, ← Real.rpow_natCast]; norm_num
  have rootd : ∀ t, 1 ≤ t → ∀ n : ℕ, 1 ≤ n →
      ((1 + d) * t) ^ ((1 : ℝ) / n) ≤ (1 + d) * t ^ ((1 : ℝ) / n) := by
    intro t h1 n hn
    rw [Real.mul_rpow (by linarith) (by linarith)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (1 + d) ^ ((1 : ℝ) / n) ≤ (1 + d) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          rw [div_le_one (by linarith)]
          exact this
      _ = 1 + d := Real.rpow_one _
  -- pointwise bound for the increment
  have hS : ∀ t, 1 ≤ t → t ≤ X → g ((1 + d) * t) - g t ≤
      (14 * (1 + d * z ^ 3) + 1 / 10 ^ 6 * ((1 + d) * z ^ 3)) +
        N * (14 * (1 + d * z ^ 2) + 1 / 10 ^ 6 * ((1 + d) * z ^ 2)) := by
    intro t h1 h2
    have htY : (1 + d) * t ≤ Y := by rw [hY]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    have htt : t ≤ (1 + d) * t := by nlinarith
    rw [g_eq_of_le (h1.trans htt) htY (le_refl N) (by omega),
      g_eq_of_le h1 (htt.trans htY) (le_refl N) (by omega), ← Finset.sum_sub_distrib]
    have key : ∀ n : ℕ, 1 ≤ n → ∀ w : ℝ, t ^ ((1 : ℝ) / n) ≤ w →
        Chebyshev.theta (((1 + d) * t) ^ ((1 : ℝ) / n)) - Chebyshev.theta (t ^ ((1 : ℝ) / n))
          ≤ 14 * (1 + d * w) + 1 / 10 ^ 6 * ((1 + d) * w) := by
      intro n hn w hw
      have h := theta_window (t ^ ((1 : ℝ) / n)) (((1 + d) * t) ^ ((1 : ℝ) / n)) d
        (Real.one_le_rpow h1 (by positivity))
        (Real.rpow_le_rpow (by linarith) htt (by positivity)) (rootd t h1 n hn) hd hd'
      refine h.trans ?_
      have h3 := (rootd t h1 n hn).trans (mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ 1 + d))
      gcongr
    exact sum_split _ N hN2 _ _ (key 2 (by norm_num) _ (root2 t h1 h2)) (by positivity)
      (fun n hn => key n (by omega) _ (root3 t h1 h2 n hn))
  -- size of g at the right endpoint
  have hG : g Y ≤ 1.46 * z ^ 3 := by
    have hlog4 : Real.log 4 ≤ 1.3863 := by
      have e : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [e, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    rw [g_eq_of_le hY1 le_rfl (le_refl N) (by omega)]
    have key : ∀ n : ℕ, 1 ≤ n → ∀ w : ℝ, X ^ ((1 : ℝ) / n) ≤ w →
        Chebyshev.theta (Y ^ ((1 : ℝ) / n)) ≤ 1.3863 * (1.00001 * w) := by
      intro n hn w hw
      refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
      refine mul_le_mul hlog4 ?_ (by positivity) (by norm_num)
      refine (rootd X hX1 n hn).trans ?_
      refine mul_le_mul ?_ hw (by positivity) (by norm_num)
      have := hd'.trans (show (1 : ℝ) / 10 ^ 13 ≤ 0.00001 by norm_num)
      linarith
    refine (sum_split _ N hN2 _ _ (key 2 (by norm_num) _ (root2 X hX1 le_rfl)) (by positivity)
      (fun n hn => key n (by omega) _ (root3 X hX1 le_rfl n hn))).trans ?_
    have : (N : ℝ) * z ^ 2 ≤ z / 20 * z ^ 2 := mul_le_mul_of_nonneg_right hNz (by positivity)
    nlinarith [pow_pos hz0 3]
  set S := (14 * (1 + d * z ^ 3) + 1 / 10 ^ 6 * ((1 + d) * z ^ 3)) +
        N * (14 * (1 + d * z ^ 2) + 1 / 10 ^ 6 * ((1 + d) * z ^ 2)) with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hSz : S ≤ 3 / 10 ^ 6 * z ^ 3 := by
    have a1 : N * (14 * (1 + d * z ^ 2) + 1 / 10 ^ 6 * ((1 + d) * z ^ 2)) ≤
        z / 20 * (14 * (1 + d * z ^ 2) + 1 / 10 ^ 6 * ((1 + d) * z ^ 2)) :=
      mul_le_mul_of_nonneg_right hNz (by positivity)
    have a2 : d * z ^ 3 ≤ 1 / 10 ^ 13 * z ^ 3 := mul_le_mul_of_nonneg_right hd' (by positivity)
    have a3 : (1467 : ℝ) ^ 2 * z ≤ z ^ 3 := by
      have : (1467 : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) hz 2
      nlinarith
    have a4 : z / 20 * (14 * (1 + d * z ^ 2) + 1 / 10 ^ 6 * ((1 + d) * z ^ 2)) =
        14 / 20 * z + (14 / 20) * (d * z ^ 3) + 1 / 20 / 10 ^ 6 * z ^ 3
          + 1 / 20 / 10 ^ 6 * (d * z ^ 3) := by ring
    have a5 : (14 * (1 + d * z ^ 3) + 1 / 10 ^ 6 * ((1 + d) * z ^ 3)) =
        14 + 14 * (d * z ^ 3) + 1 / 10 ^ 6 * z ^ 3 + 1 / 10 ^ 6 * (d * z ^ 3) := by ring
    rw [hSdef, a5]
    rw [a4] at a1
    norm_num at a1 a2 a3 ⊢
    linarith
  have h := second_moment d X S hd hX1 hS0 hS
  refine h.trans ?_
  have hmul : S * g Y ≤ (3 / 10 ^ 6 * z ^ 3) * (1.46 * z ^ 3) :=
    mul_le_mul hSz hG (g_nonneg _) (by positivity)
  have hfin : S * g Y ≤ 1 / 100000 * X := by
    refine hmul.trans ?_
    rw [← hzX]
    have : 0 < z ^ 6 := by positivity
    nlinarith
  calc S * (d * X * g Y) = d * X * (S * g Y) := by ring
    _ ≤ d * X * (1 / 100000 * X) := mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 1 / 100000 * d * X ^ 2 := by ring

end Task7276Aux

theorem Conjectures.Cuts.Task7276ddd8e411d5c5d598d136 : (∀ (x1 x2 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (0 : ℝ) < x2 → x2 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x2 * x1 → ∫ (x8 : ℝ) in (1 : ℝ)..x1, (Chebyshev.psi (((1 : ℝ) + x2) * x8) - Chebyshev.theta (((1 : ℝ) + x2) * x8) - (Chebyshev.psi x8 - Chebyshev.theta x8)) ^ (2 : ℕ) ≤ (1 / 100000 : ℝ) * x2 * x1 ^ (2 : ℕ)) := by
  intro x1 x2 _ hX hd hd' _
  exact Task7276Aux.main x1 x2 hX hd hd'
