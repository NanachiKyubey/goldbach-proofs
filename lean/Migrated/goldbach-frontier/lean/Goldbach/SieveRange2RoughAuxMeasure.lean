import Goldbach.SieveRange2RoughAuxArithmetic
import GRHPrimeWindows

/-! Quantitative Chebyshev estimates, the continuous cofactor count, and
partial summation for removing the logarithmic weight. -/

namespace Goldbach.SieveRange2Rough

open Finset Filter MeasureTheory
open scoped Classical Interval Topology

noncomputable section

private lemma eventually_theta_error (H : DirichletLZerosOnLine) :
    ∀ᶠ u : ℝ in atTop, |Chebyshev.theta u - u| ≤ u ^ (3 / 4 : ℝ) := by
  obtain ⟨K, hK, hprog⟩ := GoldbachBridge.RoughReflection.grh_progression_theta_bound H
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_left (4 * K)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsmall] with u hu hs
  have hu₀ : 0 < u := by linarith
  have hθ : GoldbachBridge.RoughReflection.progressionTheta 1 0 u = Chebyshev.theta u := by
    rw [GoldbachBridge.RoughReflection.progressionTheta, Chebyshev.theta_eq_sum_primesLE]
    have he : (Nat.primesLE ⌊u⌋₊).filter (fun p => p ≡ 0 [MOD 1]) =
        Nat.primesLE ⌊u⌋₊ := filter_true_of_mem fun p _ => by simp [Nat.ModEq, Nat.mod_one]
    rw [he]
  have h := hprog 1 0 Nat.one_pos (Nat.coprime_one_right 0) u hu
  rw [hθ] at h
  norm_num at h
  have hlog : Real.log (2 * u) ≤ 2 * Real.log u := by
    rw [Real.log_mul (by norm_num) hu₀.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu]
  have hlog₀ : 0 ≤ Real.log (2 * u) := Real.log_nonneg (by linarith)
  change ‖4 * K * Real.log u ^ (2 : ℝ)‖ ≤ 1 * ‖u ^ (1 / 4 : ℝ)‖ at hs
  rw [Real.rpow_two, Real.norm_of_nonneg (by positivity), one_mul,
    Real.norm_of_nonneg (by positivity)] at hs
  calc
    _ ≤ K * Real.sqrt u * Real.log (2 * u) ^ 2 := h
    _ ≤ K * Real.sqrt u * (2 * Real.log u) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hlog _) (by positivity)
    _ = Real.sqrt u * (4 * K * Real.log u ^ 2) := by ring
    _ ≤ Real.sqrt u * u ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu₀]; norm_num

/-- The left endpoint is closed, represented by the predecessor of its ceiling. -/
private lemma thetaWindow_eq {z U : ℝ} (hz : 2 ≤ z) (hU : z ≤ U) :
    thetaWindow z U = Chebyshev.theta U - Chebyshev.theta (↑(⌈z⌉₊ - 1 : ℕ)) := by
  have hz₀ : 0 ≤ z := by linarith
  have hU₀ := hz₀.trans hU
  have hc : 1 ≤ ⌈z⌉₊ := Nat.one_le_cast.mp ((by linarith : (1 : ℝ) ≤ z).trans (Nat.le_ceil _))
  have hcast : (↑(⌈z⌉₊ - 1 : ℕ) : ℝ) = (⌈z⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc, Nat.cast_one]
  have hpre : (↑(⌈z⌉₊ - 1 : ℕ) : ℝ) ≤ U := by
    rw [hcast]
    linarith only [Nat.ceil_lt_add_one hz₀, hU]
  have hle : ⌈z⌉₊ - 1 ≤ ⌊U⌋₊ := (Nat.le_floor_iff hU₀).mpr hpre
  have hset : Nat.primesLE ⌊U⌋₊ \ Nat.primesLE (⌈z⌉₊ - 1) = primeWindow z U := by
    ext p
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, mem_primeWindow hU₀,
      ← Nat.le_floor_iff hU₀, ← Nat.ceil_le]
    constructor
    · rintro ⟨⟨hhi, hp⟩, hnot⟩
      have hnot' : ¬ p ≤ ⌈z⌉₊ - 1 := fun hlo => hnot ⟨hlo, hp⟩
      exact ⟨hp, by omega, hhi⟩
    · rintro ⟨hp, hlo, hhi⟩
      exact ⟨⟨hhi, hp⟩, fun h => by have := h.1; omega⟩
  rw [thetaWindow, Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast,
    ← sum_sdiff_eq_sub (Nat.primesLE_mono hle), hset]

structure CutoffBounds (z : ℝ) : Prop where
  two_le : 2 ≤ z
  one_le_log : 1 ≤ Real.log z
  log_sq_le : Real.log z ^ 2 ≤ z
  theta_error : ∀ U ≥ z, |thetaWindow z U - (U - z)| ≤ 3 * U / Real.log z ^ 2

/-- The prime-log window has an error uniform over all upper endpoints above the cutoff. -/
lemma eventually_cutoff (H : DirichletLZerosOnLine) :
    ∀ᶠ z : ℝ in atTop, CutoffBounds z := by
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (eventually_theta_error H)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (U₀ + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hsmall] with z hz hbase hlog hs
  have hz₀ : 0 < z := by linarith
  change ‖Real.log z ^ (2 : ℝ)‖ ≤ 1 * ‖z ^ (1 / 4 : ℝ)‖ at hs
  rw [Real.rpow_two, Real.norm_of_nonneg (by positivity), one_mul,
    Real.norm_of_nonneg (by positivity)] at hs
  refine ⟨hz, hlog, hs.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
    (Real.rpow_one z)), ?_⟩
  intro U hU
  let w : ℝ := (↑(⌈z⌉₊ - 1 : ℕ) : ℝ)
  have hc : 1 ≤ ⌈z⌉₊ := Nat.one_le_cast.mp ((by linarith : (1 : ℝ) ≤ z).trans (Nat.le_ceil _))
  have hw : z - 1 ≤ w ∧ w ≤ z := by
    dsimp [w]
    rw [Nat.cast_sub hc, Nat.cast_one]
    constructor
    · linarith only [Nat.le_ceil z]
    · linarith only [Nat.ceil_lt_add_one hz₀.le]
  have hW₀ : 0 ≤ w := Nat.cast_nonneg _
  have hU₁ : 1 ≤ U := by linarith
  have hUe := hU₀ U (by linarith)
  have hWe := hU₀ w (by linarith [hw.1])
  rw [thetaWindow_eq hz hU]
  change |Chebyshev.theta U - Chebyshev.theta w - (U - z)| ≤ _
  calc
    _ = |(Chebyshev.theta U - U - (Chebyshev.theta w - w)) + (z - w)| := by
      congr 1
      ring
    _ ≤ |Chebyshev.theta U - U| + |Chebyshev.theta w - w| + |z - w| := by
      refine (abs_add_le ..).trans (add_le_add ?_ le_rfl)
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (Chebyshev.theta U - U) 0 (Chebyshev.theta w - w)
    _ ≤ U ^ (3 / 4 : ℝ) + U ^ (3 / 4 : ℝ) + U ^ (3 / 4 : ℝ) := by
      have hpow : 1 ≤ U ^ (3 / 4 : ℝ) := Real.one_le_rpow hU₁ (by norm_num)
      have habs : |z - w| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hw.2)]; linarith [hw.1]
      exact add_le_add (add_le_add hUe (hWe.trans
        (Real.rpow_le_rpow hW₀ (hw.2.trans hU) (by norm_num)))) (habs.trans hpow)
    _ ≤ _ := by
      have hpow := hs.trans (Real.rpow_le_rpow hz₀.le hU (by norm_num : (0 : ℝ) ≤ 1 / 4))
      have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ U ^ (3 / 4 : ℝ))
      rw [← Real.rpow_add (hz₀.trans_le hU), show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hm
      apply (le_div_iff₀ (by positivity : 0 < Real.log z ^ 2)).mpr
      nlinarith only [hm]

lemma count_mono (z : ℝ) (j : ℕ) : Monotone fun T => count z T j := by
  intro S T h
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨hi, hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
    (mem_Icc.mp hi).2.trans (Nat.floor_mono h)⟩, hp⟩

lemma cofactor_integrable {z T a : ℝ} (hz : 0 < z) (hT : 0 ≤ T) (ha : z ≤ a) (j : ℕ) :
    IntervalIntegrable (fun v => count z (T / v) j) volume z a := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le ha]
  intro v hv w _ hvw
  exact count_mono z j (div_le_div_of_nonneg_left hT (hz.trans_le hv.1) hvw)

/-- Swapping the finite cofactor sum with the ordinary integral amounts to
integrating the indicator of the interval below each actual upper endpoint. -/
lemma cofactor_integral {z T a : ℝ} (hz : 0 < z) (hT : 0 ≤ T) (ha : z ≤ a) (j : ℕ)
    (hupper : ∀ m ∈ layerSet z (T / z) j, T / (m : ℝ) ≤ a) :
    (∫ v in z..a, count z (T / v) j) =
      ∑ m ∈ layerSet z (T / z) j, (T / (m : ℝ) - z) := by
  let S := layerSet z (T / z) j
  let F (m : ℕ) := (Set.Iic (T / (m : ℝ))).indicator (fun _ : ℝ => (1 : ℝ))
  have hTz : 0 ≤ T / z := div_nonneg hT hz.le
  have hpoint : ∀ v ∈ Set.uIcc z a, count z (T / v) j = ∑ m ∈ S, F m v := by
    intro v hv
    rw [Set.uIcc_of_le ha] at hv
    have hv₀ := hz.trans_le hv.1
    have hTv : 0 ≤ T / v := div_nonneg hT hv₀.le
    have hset : layerSet z (T / v) j = S.filter (fun m : ℕ => v ≤ T / (m : ℝ)) := by
      ext m
      rw [mem_filter, mem_layerSet hTv, show m ∈ S ↔ _ from mem_layerSet hTz]
      constructor
      · rintro ⟨hm, hmv, hj⟩
        have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm.1
        exact ⟨⟨hm, hmv.trans (div_le_div_of_nonneg_left hT hz hv.1), hj⟩,
          (le_div_iff₀ hm₀).mpr (by rw [mul_comm]; exact (le_div_iff₀ hv₀).mp hmv)⟩
      · rintro ⟨⟨hm, _, hj⟩, hvm⟩
        have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm.1
        exact ⟨hm, (le_div_iff₀ hv₀).mpr (by rw [mul_comm]; exact (le_div_iff₀ hm₀).mp hvm), hj⟩
    simp only [count, hset, F, Set.indicator_apply, Set.mem_Iic, ← sum_filter,
      sum_const, nsmul_eq_mul, mul_one]
  have hFi (m : ℕ) : IntervalIntegrable (F m) volume z a := by
    apply AntitoneOn.intervalIntegrable
    intro v _ w _ hvw
    by_cases hw : w ≤ T / (m : ℝ)
    · simp [F, hw, hvw.trans hw]
    · by_cases hv : v ≤ T / (m : ℝ) <;> simp [F, hw, hv]
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_finsetSum (fun m _ => hFi m)]
  apply sum_congr rfl
  intro m hm
  obtain ⟨hmR, hmT, _⟩ := (mem_layerSet hTz).mp hm
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hmR.1
  have hmlo : z ≤ T / (m : ℝ) :=
    (le_div_iff₀ hm₀).mpr (by rw [mul_comm]; exact (le_div_iff₀ hz).mp hmT)
  change (∫ v in z..a, ({v : ℝ | v ≤ T / (m : ℝ)}).indicator (fun _ => (1 : ℝ)) v) = _
  rw [intervalIntegral.integral_indicator ⟨hmlo, hupper m hm⟩]
  simp

/-- The difference between the endpoint log weight and the actual log
weight is exactly the integral of the prefix count against `dv/v`. -/
lemma logWeight_partialSummation {z T : ℝ} (hT : 1 ≤ T) (j : ℕ) :
    IntervalIntegrable (fun v => v⁻¹ * count z v j) volume 1 T ∧
      Real.log T * count z T j - logWeight z T j =
        ∫ v in (1 : ℝ)..T, v⁻¹ * count z v j := by
  let c (n : ℕ) : ℝ := if Rough z n ∧ n.primeFactorsList.length = j then 1 else 0
  have he (f : ℕ → ℝ) (v : ℝ) :
      (∑ k ∈ Icc 0 ⌊v⌋₊, f k * c k) = ∑ k ∈ layerSet z v j, f k := by
    have hset : (Icc 0 ⌊v⌋₊).filter (fun n => Rough z n ∧ n.primeFactorsList.length = j) =
        layerSet z v j := by
      ext n
      rw [layerSet, mem_filter, mem_filter, mem_Icc, mem_Icc]
      exact ⟨fun ⟨⟨_, h⟩, hr, hj⟩ => ⟨⟨hr.1, h⟩, hr, hj⟩,
        fun ⟨⟨_, h⟩, hr, hj⟩ => ⟨⟨Nat.zero_le _, h⟩, hr, hj⟩⟩
    simp only [c, mul_ite, mul_one, mul_zero, ← sum_filter, hset]
  have hsum (v : ℝ) : (∑ k ∈ Icc 0 ⌊v⌋₊, c k) = count z v j := by
    simpa only [one_mul, count, sum_const, nsmul_eq_mul, mul_one] using he (fun _ => 1) v
  have hd (v : ℝ) (hv : v ∈ Set.Icc (1 : ℝ) T) : HasDerivAt Real.log v⁻¹ v :=
    Real.hasDerivAt_log (zero_lt_one.trans_le hv.1).ne'
  have hi' : IntegrableOn (fun v : ℝ => v⁻¹) (Set.Icc (1 : ℝ) T) := by
    apply ContinuousOn.integrableOn_Icc
    intro v hv
    have hv₀ := (zero_lt_one.trans_le hv.1).ne'
    fun_prop
  have hi : IntegrableOn (deriv Real.log) (Set.Icc (1 : ℝ) T) := by
    rw [show deriv Real.log = (fun v : ℝ => v⁻¹) from funext Real.deriv_log]
    exact hi'
  have hcountInt : IntervalIntegrable (fun v => v⁻¹ * count z v j) volume 1 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    simpa only [hsum] using (integrableOn_mul_sum_Icc (m := 0) c (by norm_num) hi')
  refine ⟨hcountInt, ?_⟩
  have ha := sum_mul_eq_sub_integral_mul₀ (f := Real.log) c (by simp [c, Rough]) T
    (fun v hv => (hd v hv).differentiableAt) hi
  rw [he (fun k => Real.log k) T, hsum, ← intervalIntegral.integral_of_le hT] at ha
  simp only [Real.deriv_log, hsum] at ha
  change logWeight z T j = _ at ha
  linarith only [ha]

end
end Goldbach.SieveRange2Rough
