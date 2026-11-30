import Mathlib

namespace Taske1f7Aux

open Finset

/-- A short window contains at most one integer, so theta grows by at most `log b`. -/
lemma theta_window (a b d : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (1 + d) * a)
    (hd' : d * a < 1) : Chebyshev.theta b - Chebyshev.theta a ≤ Real.log b := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hfl
  have hfa : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
  have hfb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hMr : (⌊b⌋₊ : ℝ) = ⌊a⌋₊ + M := by exact_mod_cast hM
  have hM1 : M ≤ 1 := by
    have : (M : ℝ) < 2 := by nlinarith
    have : M < 2 := by exact_mod_cast this
    omega
  have hdiff : Chebyshev.theta b - Chebyshev.theta a
      = ∑ p ∈ Ioc ⌊a⌋₊ (⌊a⌋₊ + M) with p.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [hM, sub_eq_iff_eq_add, add_comm (∑ p ∈ Ioc ⌊a⌋₊ (⌊a⌋₊ + M) with p.Prime, Real.log p),
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (by omega)).symm
  rw [hdiff]
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have h := Finset.sum_le_card_nsmul ((Ioc ⌊a⌋₊ (⌊a⌋₊ + M)).filter Nat.Prime)
    (fun p => Real.log (p : ℝ)) (Real.log b) (fun p hp => by
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      have hle := (Finset.mem_Ioc.mp hp1).2
      have hle' : (p : ℝ) ≤ ⌊a⌋₊ + M := by exact_mod_cast hle
      exact Real.log_le_log (by exact_mod_cast hp2.pos) (by linarith))
  refine h.trans ?_
  have hc : ((Ioc ⌊a⌋₊ (⌊a⌋₊ + M)).filter Nat.Prime).card ≤ 1 :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  have hc' : (((Ioc ⌊a⌋₊ (⌊a⌋₊ + M)).filter Nat.Prime).card : ℝ) ≤ 1 := by exact_mod_cast hc
  rw [nsmul_eq_mul]
  nlinarith

/-- Prime squares. -/
noncomputable def h2 (x : ℝ) : ℝ := Chebyshev.theta (Real.sqrt x)

/-- Prime powers with exponent at least three. -/
noncomputable def h3 (x : ℝ) : ℝ := Chebyshev.psi x - Chebyshev.theta x - h2 x

lemma h2_monotone : Monotone h2 := fun _ _ h => Chebyshev.theta_mono (Real.sqrt_le_sqrt h)

lemma h3_eq_of_le {x Y : ℝ} (hx : 1 ≤ x) (hxY : x ≤ Y) {N : ℕ}
    (hN : ⌊Real.log Y / Real.log 2⌋₊ ≤ N) (hN2 : 2 ≤ N) :
    h3 x = ∑ n ∈ Ioc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
  have hN' : ⌊Real.log x / Real.log 2⌋₊ ≤ N := by
    refine le_trans (Nat.floor_mono ?_) hN
    have := Real.log_le_log (by linarith) hxY
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    gcongr
  unfold h3 h2
  rw [Chebyshev.psi_eq_sum_theta' (by linarith) hN',
    ← Finset.add_sum_Ioc_eq_sum_Icc (show 1 ≤ N by omega),
    ← Finset.sum_Ioc_consecutive _ (show 1 ≤ 2 by norm_num) hN2]
  have e : Ioc 1 2 = ({2} : Finset ℕ) := by decide
  rw [e, Finset.sum_singleton, Real.sqrt_eq_rpow]
  simp

lemma h2_nonneg (x : ℝ) : 0 ≤ h2 x := Chebyshev.theta_nonneg _

lemma h3_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ h3 x := by
  rw [h3_eq_of_le hx le_rfl (le_max_right 2 ⌊Real.log x / Real.log 2⌋₊) (le_max_left _ _)]
  exact Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _

lemma h3_mono {x Y : ℝ} (hx : 1 ≤ x) (hxY : x ≤ Y) : h3 x ≤ h3 Y := by
  set N := max 2 ⌊Real.log Y / Real.log 2⌋₊
  rw [h3_eq_of_le hx hxY (le_max_right 2 _) (le_max_left _ _),
    h3_eq_of_le (hx.trans hxY) le_rfl (le_max_right 2 _) (le_max_left _ _)]
  refine Finset.sum_le_sum fun n hn => Chebyshev.theta_mono ?_
  exact Real.rpow_le_rpow (by linarith) hxY (by positivity)

lemma h2_meas : Measurable h2 := h2_monotone.measurable

lemma h3_meas : Measurable h3 :=
  (Chebyshev.psi_mono.measurable.sub Chebyshev.theta_mono.measurable).sub h2_meas

lemma h2_comp_int (c a b : ℝ) (hc : 0 ≤ c) :
    IntervalIntegrable (fun t => h2 (c * t)) MeasureTheory.volume a b := by
  have hm : Monotone (fun t : ℝ => c * t) := fun s t h => mul_le_mul_of_nonneg_left h hc
  exact (h2_monotone.comp hm).intervalIntegrable

lemma h3_comp_int (c a b : ℝ) (hc : 0 ≤ c) :
    IntervalIntegrable (fun t => h3 (c * t)) MeasureTheory.volume a b := by
  have hm : Monotone (fun t : ℝ => c * t) := fun s t h => mul_le_mul_of_nonneg_left h hc
  exact (((Chebyshev.psi_mono.comp hm).intervalIntegrable).sub
    ((Chebyshev.theta_mono.comp hm).intervalIntegrable)).sub (h2_comp_int c a b hc)

/-- Telescoping bound for the first moment of an increment. -/
lemma first_moment (g : ℝ → ℝ) (g_nonneg : ∀ x, 1 ≤ x → 0 ≤ g x)
    (g_mono : ∀ x y, 1 ≤ x → x ≤ y → g x ≤ g y)
    (g_comp : ∀ c a b : ℝ, 0 ≤ c →
      IntervalIntegrable (fun t => g (c * t)) MeasureTheory.volume a b)
    (d X : ℝ) (hd : 0 < d) (hX : 1 ≤ X) :
    ∫ t in (1 : ℝ)..X, (g ((1 + d) * t) - g t) ≤ d * X * g ((1 + d) * X) := by
  have hXY : X ≤ (1 + d) * X := by nlinarith
  have g_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := fun a b => by
    simpa using g_comp 1 a b zero_le_one
  rw [intervalIntegral.integral_sub (g_comp _ _ _ (by linarith)) (g_int _ _),
    intervalIntegral.integral_comp_mul_left g (show (1 + d) ≠ 0 by linarith), mul_one, smul_eq_mul]
  have hI0 : 0 ≤ ∫ t in (1 + d)..((1 + d) * X), g t :=
    intervalIntegral.integral_nonneg (by nlinarith)
      (fun t ht => g_nonneg t (by linarith [ht.1]))
  have h1 : (1 + d)⁻¹ * ∫ t in (1 + d)..((1 + d) * X), g t ≤ ∫ t in (1 + d)..((1 + d) * X), g t := by
    have : (1 + d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  have h2 : 0 ≤ ∫ t in (1 : ℝ)..(1 + d), g t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t ht => g_nonneg t ht.1)
  have e1 := intervalIntegral.integral_add_adjacent_intervals (g_int 1 (1 + d))
    (g_int (1 + d) ((1 + d) * X))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (g_int 1 X) (g_int X ((1 + d) * X))
  have h3 : ∫ t in X..((1 + d) * X), g t ≤ ∫ t in X..((1 + d) * X), g ((1 + d) * X) := by
    refine intervalIntegral.integral_mono_on hXY (g_int _ _) (by simp) (fun t ht => ?_)
    exact g_mono _ _ (hX.trans ht.1) ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  have : (1 + d) * X - X = d * X := by ring
  rw [this] at h3
  linarith

lemma second_moment (d X S2 S3 : ℝ) (hd : 0 < d) (hX : 1 ≤ X) (hS2 : 0 ≤ S2) (hS3 : 0 ≤ S3)
    (b2 : ∀ t, 1 ≤ t → t ≤ X → h2 ((1 + d) * t) - h2 t ≤ S2)
    (b3 : ∀ t, 1 ≤ t → t ≤ X → h3 ((1 + d) * t) - h3 t ≤ S3) :
    ∫ t in (1 : ℝ)..X, ((h2 ((1 + d) * t) - h2 t) + (h3 ((1 + d) * t) - h3 t)) ^ 2 ≤
      S2 * (d * X * h2 ((1 + d) * X)) + (2 * S2 + S3) * (d * X * h3 ((1 + d) * X)) := by
  have i2 : IntervalIntegrable (fun t => h2 ((1 + d) * t) - h2 t) MeasureTheory.volume 1 X :=
    (h2_comp_int _ _ _ (by linarith)).sub (by simpa using h2_comp_int 1 1 X zero_le_one)
  have i3 : IntervalIntegrable (fun t => h3 ((1 + d) * t) - h3 t) MeasureTheory.volume 1 X :=
    (h3_comp_int _ _ _ (by linarith)).sub (by simpa using h3_comp_int 1 1 X zero_le_one)
  have hmeas : Measurable
      (fun t => ((h2 ((1 + d) * t) - h2 t) + (h3 ((1 + d) * t) - h3 t)) ^ 2) :=
    (((h2_meas.comp (measurable_const_mul (1 + d))).sub h2_meas).add
      ((h3_meas.comp (measurable_const_mul (1 + d))).sub h3_meas)).pow_const 2
  have hpt : ∀ t, 1 ≤ t → t ≤ X →
      ((h2 ((1 + d) * t) - h2 t) + (h3 ((1 + d) * t) - h3 t)) ^ 2 ≤
        S2 * (h2 ((1 + d) * t) - h2 t) + (2 * S2 + S3) * (h3 ((1 + d) * t) - h3 t) := by
    intro t h1 hh
    have n2 : 0 ≤ h2 ((1 + d) * t) - h2 t := sub_nonneg.mpr (h2_monotone (by nlinarith))
    have n3 : 0 ≤ h3 ((1 + d) * t) - h3 t := sub_nonneg.mpr (h3_mono h1 (by nlinarith))
    have c2 := b2 t h1 hh
    have c3 := b3 t h1 hh
    nlinarith [mul_le_mul_of_nonneg_right c2 n2, mul_le_mul_of_nonneg_right c2 n3,
      mul_le_mul_of_nonneg_right c3 n3]
  have iR := (i2.const_mul S2).add (i3.const_mul (2 * S2 + S3))
  have hint2 : IntervalIntegrable
      (fun t => ((h2 ((1 + d) * t) - h2 t) + (h3 ((1 + d) * t) - h3 t)) ^ 2)
      MeasureTheory.volume 1 X := by
    refine iR.mono_fun' hmeas.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    rw [Set.uIoc_of_le hX] at ht
    show ‖((h2 ((1 + d) * t) - h2 t) + (h3 ((1 + d) * t) - h3 t)) ^ 2‖ ≤
      S2 * (h2 ((1 + d) * t) - h2 t) + (2 * S2 + S3) * (h3 ((1 + d) * t) - h3 t)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt t ht.1.le ht.2
  have m2 := first_moment h2 (fun x _ => h2_nonneg x) (fun _ _ _ h => h2_monotone h) h2_comp_int
    d X hd hX
  have m3 := first_moment h3 (fun _ h => h3_nonneg h) (fun _ _ h h' => h3_mono h h') h3_comp_int
    d X hd hX
  calc ∫ t in (1 : ℝ)..X, ((h2 ((1 + d) * t) - h2 t) + (h3 ((1 + d) * t) - h3 t)) ^ 2
      ≤ ∫ t in (1 : ℝ)..X, (S2 * (h2 ((1 + d) * t) - h2 t)
          + (2 * S2 + S3) * (h3 ((1 + d) * t) - h3 t)) :=
        intervalIntegral.integral_mono_on hX hint2 iR (fun t ht => hpt t ht.1 ht.2)
    _ = S2 * (∫ t in (1 : ℝ)..X, (h2 ((1 + d) * t) - h2 t))
          + (2 * S2 + S3) * ∫ t in (1 : ℝ)..X, (h3 ((1 + d) * t) - h3 t) := by
        rw [intervalIntegral.integral_add (i2.const_mul S2) (i3.const_mul (2 * S2 + S3)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left m2 hS2)
        (mul_le_mul_of_nonneg_left m3 (by linarith))

lemma log_bound (z : ℝ) (hz : 0 < z) : Real.log z ≤ z / 148.4 + 4 := by
  have h1 : Real.log (z / 148.4) ≤ z / 148.4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hz.ne' (by norm_num)] at h1
  have h3 : Real.log 148.4 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (148.4 : ℝ) ≤ 2.71828 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by
        have := Real.exp_one_gt_d9
        gcongr
        linarith
  linarith

theorem main (X d : ℝ) (hX : (10 : ℝ) ^ 13 ≤ X) (hX' : X ≤ (10 : ℝ) ^ 16) (hd : 0 < d)
    (hd' : d ≤ 1 / 10 ^ 13) :
    ∫ t in (1 : ℝ)..X, ((h2 ((1 + d) * t) - h2 t) + (h3 ((1 + d) * t) - h3 t)) ^ 2
      ≤ 1 / 100000 * d * X ^ 2 := by
  have hX1 : (1 : ℝ) ≤ X := le_trans (by norm_num) hX
  have hX0 : (0 : ℝ) < X := by linarith
  obtain ⟨z, hz0, hzX⟩ : ∃ z : ℝ, 0 < z ∧ z ^ 6 = X := by
    refine ⟨X ^ ((1 : ℝ) / 6), by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hz : 146.7 ≤ z := by
    by_contra hc
    rw [not_le] at hc
    have : z ^ 6 < 146.7 ^ 6 := pow_lt_pow_left₀ hc hz0.le (by norm_num)
    rw [hzX] at this
    norm_num at this hX
    linarith
  have hlog := log_bound z hz0
  set Y := (1 + d) * X with hY
  have hXY : X ≤ Y := by rw [hY]; nlinarith
  have hY1 : 1 ≤ Y := hX1.trans hXY
  have hd1 : d ≤ 1 / 100000 := hd'.trans (by norm_num)
  set N := ⌊Real.log Y / Real.log 2⌋₊ with hNdef
  have hl2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlY : Real.log Y ≤ 6 * (z / 148.4 + 4) + 1 / 100000 := by
    rw [hY, Real.log_mul (by linarith) hX0.ne', ← hzX, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + d by linarith)
    push_cast
    linarith
  have hlYz : Real.log Y ≤ 0.20406 * z := by
    norm_num at hlY hz ⊢
    linarith
  have hlY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hN5 : 5 ≤ N := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by linarith)]
    have : Real.log (2 ^ 5) ≤ Real.log Y := by
      apply Real.log_le_log (by norm_num)
      refine le_trans ?_ (hX.trans hXY)
      norm_num
    rw [Real.log_pow] at this
    exact_mod_cast this
  have hNz : (N : ℝ) ≤ 0.2945 * z := by
    have h1 : (N : ℝ) ≤ Real.log Y / Real.log 2 :=
      Nat.floor_le (div_nonneg hlY0 (by linarith))
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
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
  have rootX : ∀ t, 1 ≤ t → t ≤ X → ∀ n m : ℕ, 1 ≤ m → m ≤ n → ∀ w : ℝ,
      X ^ ((1 : ℝ) / m) ≤ w → t ^ ((1 : ℝ) / n) ≤ w := by
    intro t h1 h2 n m hm hn w hw
    refine le_trans ?_ hw
    calc t ^ ((1 : ℝ) / n) ≤ t ^ ((1 : ℝ) / m) := by
          apply Real.rpow_le_rpow_of_exponent_le h1
          have h0 : (0 : ℝ) < m := by exact_mod_cast hm
          have : (m : ℝ) ≤ n := by exact_mod_cast hn
          gcongr
      _ ≤ X ^ ((1 : ℝ) / m) := Real.rpow_le_rpow (by linarith) h2 (by positivity)
  have r2 : X ^ ((1 : ℝ) / (2 : ℕ)) = z ^ 3 := by
    rw [← hzX, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le, ← Real.rpow_natCast]; norm_num
  have r3 : X ^ ((1 : ℝ) / (3 : ℕ)) = z ^ 2 := by
    rw [← hzX, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le, ← Real.rpow_natCast]; norm_num
  have r6 : X ^ ((1 : ℝ) / (6 : ℕ)) = z := by
    rw [← hzX, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  have r4 : X ^ ((1 : ℝ) / (4 : ℕ)) ≤ z ^ 2 / 12.1 := by
    have hr : 0 ≤ X ^ ((1 : ℝ) / (4 : ℕ)) := by positivity
    have hsq : (X ^ ((1 : ℝ) / (4 : ℕ))) ^ 2 = z ^ 3 := by
      rw [← r2, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    have : (X ^ ((1 : ℝ) / (4 : ℕ))) ^ 2 ≤ (z ^ 2 / 12.1) ^ 2 := by
      rw [hsq]
      have hz3 : 0 < z ^ 3 := by positivity
      have e : (z ^ 2 / 12.1) ^ 2 = z ^ 3 * (z / 146.41) := by ring
      rw [e]
      have : 1 ≤ z / 146.41 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith
    exact le_of_sq_le_sq this (by positivity)
  have hz3up : z ^ 3 ≤ 10 ^ 8 := by
    have : (z ^ 3) ^ 2 ≤ (10 ^ 8) ^ 2 := by
      rw [← pow_mul, hzX]; norm_num at hX' ⊢; linarith
    exact le_of_sq_le_sq this (by positivity)
  -- each exponent contributes at most one logarithm
  have inc : ∀ t, 1 ≤ t → t ≤ X → ∀ n : ℕ, 2 ≤ n →
      Chebyshev.theta (((1 + d) * t) ^ ((1 : ℝ) / n)) - Chebyshev.theta (t ^ ((1 : ℝ) / n))
        ≤ Real.log Y / n := by
    intro t h1 h2 n hn
    have htt : t ≤ (1 + d) * t := by nlinarith
    have hw := rootX t h1 h2 n 2 (by norm_num) hn (z ^ 3) r2.le
    have hsmall : d * t ^ ((1 : ℝ) / n) < 1 := by
      have : d * t ^ ((1 : ℝ) / n) ≤ 1 / 10 ^ 13 * 10 ^ 8 :=
        mul_le_mul hd' (hw.trans hz3up) (by positivity) (by positivity)
      norm_num at this ⊢
      linarith
    refine (theta_window _ _ d (Real.one_le_rpow h1 (by positivity))
      (Real.rpow_le_rpow (by linarith) htt (by positivity)) (rootd t h1 n (by omega))
      hsmall).trans ?_
    rw [Real.log_rpow (by linarith), one_div, inv_mul_eq_div]
    have : Real.log ((1 + d) * t) ≤ Real.log Y := by
      apply Real.log_le_log (by linarith)
      rw [hY]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    gcongr
  have hS2 : ∀ t, 1 ≤ t → t ≤ X → h2 ((1 + d) * t) - h2 t ≤ 0.10203 * z := by
    intro t h1 hh
    have h := inc t h1 hh 2 le_rfl
    unfold h2
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    push_cast at h
    norm_num at h hlYz ⊢
    linarith
  have hS3 : ∀ t, 1 ≤ t → t ≤ X → h3 ((1 + d) * t) - h3 t ≤ 0.02004 * z ^ 2 := by
    intro t h1 hh
    have htY : (1 + d) * t ≤ Y := by rw [hY]; exact mul_le_mul_of_nonneg_left hh (by linarith)
    have htt : t ≤ (1 + d) * t := by nlinarith
    rw [h3_eq_of_le (h1.trans htt) htY (le_refl N) (by omega),
      h3_eq_of_le h1 (htt.trans htY) (le_refl N) (by omega), ← Finset.sum_sub_distrib]
    have h := Finset.sum_le_card_nsmul (Ioc 2 N) (fun n : ℕ =>
      Chebyshev.theta (((1 + d) * t) ^ ((1 : ℝ) / n)) - Chebyshev.theta (t ^ ((1 : ℝ) / n)))
      (Real.log Y / 3) (fun n hn => by
        have hn3 := (Finset.mem_Ioc.mp hn).1
        refine (inc t h1 hh n (by omega)).trans ?_
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        gcongr)
    rw [Nat.card_Ioc, nsmul_eq_mul] at h
    refine h.trans ?_
    have hc : ((N - 2 : ℕ) : ℝ) ≤ 0.2945 * z := by
      refine le_trans ?_ hNz
      exact_mod_cast Nat.sub_le N 2
    calc ((N - 2 : ℕ) : ℝ) * (Real.log Y / 3) ≤ (0.2945 * z) * (0.20406 * z / 3) := by
          gcongr
      _ ≤ 0.02004 * z ^ 2 := by nlinarith [sq_nonneg z]
  have hlog4 : Real.log 4 ≤ 1.38630 := by
    have e : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [e, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have key : ∀ n m : ℕ, 1 ≤ m → m ≤ n → ∀ w : ℝ, X ^ ((1 : ℝ) / m) ≤ w →
      Chebyshev.theta (Y ^ ((1 : ℝ) / n)) ≤ 1.38632 * w := by
    intro n m hm hmn w hw
    refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
    have hw' := rootX X hX1 le_rfl n m hm hmn w hw
    have hw0 : 0 ≤ w := le_trans (by positivity) hw'
    have h1 : Y ^ ((1 : ℝ) / n) ≤ (1 + 1 / 100000) * w :=
      (rootd X hX1 n (by omega)).trans (mul_le_mul (by linarith) hw' (by positivity) (by norm_num))
    calc Real.log 4 * Y ^ ((1 : ℝ) / n) ≤ 1.38630 * ((1 + 1 / 100000) * w) :=
          mul_le_mul hlog4 h1 (by positivity) (by norm_num)
      _ ≤ 1.38632 * w := by nlinarith
  have hG2 : h2 Y ≤ 1.38632 * z ^ 3 := by
    have h := key 2 2 (by norm_num) le_rfl _ r2.le
    unfold h2
    rw [Real.sqrt_eq_rpow]
    push_cast at h
    exact h
  have hG3 : h3 Y ≤ 2.025 * z ^ 2 := by
    rw [h3_eq_of_le hY1 le_rfl (le_refl N) (by omega),
      ← Finset.sum_Ioc_consecutive _ (show 2 ≤ 5 by norm_num) hN5]
    have e : Ioc 2 5 = ({3, 4, 5} : Finset ℕ) := by decide
    rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have k3 := key 3 3 (by norm_num) le_rfl _ r3.le
    have k4 := key 4 4 (by norm_num) le_rfl _ r4
    have k5 := key 5 4 (by norm_num) (by norm_num) _ r4
    have h := Finset.sum_le_card_nsmul (Ioc 5 N) (fun n : ℕ =>
      Chebyshev.theta (Y ^ ((1 : ℝ) / n))) (1.38632 * z) (fun n hn => by
        have hn6 := (Finset.mem_Ioc.mp hn).1
        exact key n 6 (by norm_num) (by omega) z r6.le)
    rw [Nat.card_Ioc, nsmul_eq_mul] at h
    have hc : ((N - 5 : ℕ) : ℝ) ≤ 0.2945 * z := by
      refine le_trans ?_ hNz
      exact_mod_cast Nat.sub_le N 5
    have h' : ((N - 5 : ℕ) : ℝ) * (1.38632 * z) ≤ 0.2945 * z * (1.38632 * z) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have hzz : 0 < z ^ 2 := by positivity
    have e2 : 0.2945 * z * (1.38632 * z) = 0.2945 * 1.38632 * z ^ 2 := by ring
    rw [e2] at h'
    norm_num at h h' k3 k4 k5 ⊢
    linarith
  have h := second_moment d X _ _ hd hX1 (by positivity) (by positivity) hS2 hS3
  refine h.trans ?_
  have hG30 : 0 ≤ h3 Y := h3_nonneg hY1
  have hfin : 0.10203 * z * h2 Y + (2 * (0.10203 * z) + 0.02004 * z ^ 2) * h3 Y
      ≤ 1 / 100000 * X := by
    have p1 : 0.10203 * z * h2 Y ≤ 0.10203 * z * (1.38632 * z ^ 3) :=
      mul_le_mul_of_nonneg_left hG2 (by positivity)
    have p2 : (2 * (0.10203 * z) + 0.02004 * z ^ 2) * h3 Y ≤
        (2 * (0.10203 * z) + 0.02004 * z ^ 2) * (2.025 * z ^ 2) :=
      mul_le_mul_of_nonneg_left hG3 (by positivity)
    rw [← hzX]
    have q1 : z ^ 4 * 21520 ≤ z ^ 6 := by
      have : (146.7 : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) hz 2
      have h4 : 0 < z ^ 4 := by positivity
      have e : z ^ 6 = z ^ 4 * z ^ 2 := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ h4.le
      norm_num at this
      linarith
    have q2 : z ^ 3 * 146.7 ≤ z ^ 4 := by
      have h3 : 0 < z ^ 3 := by positivity
      have e : z ^ 4 = z ^ 3 * z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hz h3.le
    have e1 : 0.10203 * z * (1.38632 * z ^ 3) = 0.10203 * 1.38632 * z ^ 4 := by ring
    have e2 : (2 * (0.10203 * z) + 0.02004 * z ^ 2) * (2.025 * z ^ 2) =
        2 * 0.10203 * 2.025 * z ^ 3 + 0.02004 * 2.025 * z ^ 4 := by ring
    rw [e1] at p1
    rw [e2] at p2
    have h3 : 0 < z ^ 3 := by positivity
    norm_num at p1 p2 q1 q2 ⊢
    linarith
  calc _ = d * X * (0.10203 * z * h2 Y + (2 * (0.10203 * z) + 0.02004 * z ^ 2) * h3 Y) := by
        rw [hY]; ring
    _ ≤ d * X * (1 / 100000 * X) := mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 1 / 100000 * d * X ^ 2 := by ring

end Taske1f7Aux

theorem Conjectures.Cuts.Taske1f7f4a6a88de0f31b2ee0cb : (∀ (x1 x2 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → (0 : ℝ) < x2 → x2 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x2 * x1 → ∫ (x8 : ℝ) in (1 : ℝ)..x1, (Chebyshev.psi (((1 : ℝ) + x2) * x8) - Chebyshev.theta (((1 : ℝ) + x2) * x8) - (Chebyshev.psi x8 - Chebyshev.theta x8)) ^ (2 : ℕ) ≤ (1 / 100000 : ℝ) * x2 * x1 ^ (2 : ℕ)) := by
  intro x1 x2 hX hX' hd hd' _
  refine le_trans (le_of_eq ?_) (Taske1f7Aux.main x1 x2 hX hX' hd hd')
  congr 1
  funext t
  unfold Taske1f7Aux.h3
  ring
