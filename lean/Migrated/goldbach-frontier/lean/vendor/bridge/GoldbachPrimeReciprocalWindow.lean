import ShortPrimeIntervals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.AbelSummation

namespace GoldbachBridge.RoughReflection

open Finset Filter MeasureTheory
open scoped Classical Topology Interval

/-- Ordinary primes in the half-open power window (Y^α,Y^β]. -/
noncomputable def primeReciprocalWindow (Y : ℕ) (α β : ℝ) : Finset ℕ :=
  (Ioc ⌊(Y:ℝ)^α⌋₊ ⌊(Y:ℝ)^β⌋₊).filter Nat.Prime

/-- Those window primes which remain units of the prescribed modulus. -/
noncomputable def unitPrimeReciprocalWindow (Y : ℕ) (α β : ℝ) : Finset ℕ :=
  (primeReciprocalWindow Y α β).filter (fun p => p.Coprime Y)

theorem mem_primeReciprocalWindow {Y p : ℕ} {α β : ℝ} :
    p ∈ primeReciprocalWindow Y α β ↔ (Y:ℝ)^α < p ∧ (p:ℝ) ≤ (Y:ℝ)^β ∧ p.Prime := by
  simp only [primeReciprocalWindow,mem_filter,mem_Ioc,
    Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _),and_assoc]

theorem mem_unitPrimeReciprocalWindow {Y p : ℕ} {α β : ℝ} :
    p ∈ unitPrimeReciprocalWindow Y α β ↔
      (Y:ℝ)^α < p ∧ (p:ℝ) ≤ (Y:ℝ)^β ∧ p.Prime ∧ p.Coprime Y := by
  simp only [unitPrimeReciprocalWindow,mem_filter,mem_primeReciprocalWindow,and_assoc]

private noncomputable def primePi (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

private theorem pi_log_div_tendsto :
    Tendsto (fun x : ℝ => primePi x*Real.log x/x) atTop (𝓝 1) := by
  have h := pnt_theta_div_tendsto.add Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hx' : 0<x := by linarith
  have hl := Real.log_pos (by linarith : 1<x)
  dsimp only [Pi.add_apply,primePi]
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  field_simp

private theorem pi_div_tendsto_zero : Tendsto (fun x : ℝ => primePi x/x) atTop (𝓝 0) := by
  have h := pi_log_div_tendsto.mul Real.tendsto_log_atTop.inv_tendsto_atTop
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  change (primePi x*Real.log x/x)*(Real.log x)⁻¹ = _
  field_simp [(Real.log_pos hx).ne']

private def primeIndex (n : ℕ) : ℝ := if n.Prime then 1 else 0

private theorem sum_primeIndex (x : ℝ) : (∑ n ∈ Icc 0 ⌊x⌋₊,primeIndex n) = primePi x := by
  rw [primePi,← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_Icc_zero,card_filter]
  simp only [primeIndex,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

private theorem inv_sq_integrable {a b : ℝ} (ha : 0<a) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have h := ha.trans_le ht.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

private theorem pi_integrable {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun t => primePi t/t^2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simpa only [sum_primeIndex,div_eq_mul_inv,mul_comm] using
    (integrableOn_mul_sum_Icc (m:=0) primeIndex ha.le (inv_sq_integrable (b:=b) ha))

private theorem window_abel {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p:ℝ)) =
      primePi b/b-primePi a/a + ∫ t in a..b, primePi t/t^2 := by
  have hd : ∀ t∈Set.Icc a b, DifferentiableAt ℝ (fun s : ℝ => s⁻¹) t :=
    fun t ht => differentiableAt_inv (ha.trans_le ht.1).ne'
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv']
    exact (inv_sq_integrable ha).neg
  have h := sum_mul_eq_sub_sub_integral_mul primeIndex ha.le hab hd hi
  simp_rw [sum_primeIndex,deriv_inv,neg_mul] at h
  rw [integral_neg,sub_neg_eq_add,← intervalIntegral.integral_of_le hab] at h
  rw [sum_filter]
  calc
    _ = ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (p:ℝ)⁻¹*primeIndex p := by
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [primeIndex,hp,one_div]
    _ = _ := by simpa only [div_eq_mul_inv,mul_comm] using h

private theorem kernel_integrable {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    IntervalIntegrable (fun t : ℝ => t⁻¹/Real.log t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have h := ha.trans_le ht.1
  have h₀ := zero_lt_one.trans h
  have hl := Real.log_pos h
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

private theorem comparison_integral {a b δ : ℝ} (ha : 1<a) (hab : a≤b)
    (herr : ∀ t∈Set.Icc a b, |primePi t*Real.log t/t-1|≤δ) :
    |(∫ t in a..b, primePi t/t^2) - (Real.log (Real.log b)-Real.log (Real.log a))| ≤
      δ*(Real.log (Real.log b)-Real.log (Real.log a)) := by
  have hi := pi_integrable (zero_lt_one.trans ha) hab
  have hk := kernel_integrable ha hab
  have hmain := integral_inv_div_log ha (ha.trans_le hab)
  rw [← hmain,← intervalIntegral.integral_sub hi hk]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  calc
    _ ≤ ∫ t in a..b, δ*(t⁻¹/Real.log t) := by
      apply intervalIntegral.integral_mono_on hab (hi.sub hk).abs (hk.const_mul _)
      intro t ht
      have ht₁ := ha.trans_le ht.1
      have ht₀ := zero_lt_one.trans ht₁
      have hl := Real.log_pos ht₁
      have hk₀ : 0 ≤ t⁻¹/Real.log t := by positivity
      rw [show primePi t/t^2-t⁻¹/Real.log t = (primePi t*Real.log t/t-1)*(t⁻¹/Real.log t) by field_simp,
        abs_mul,abs_of_nonneg hk₀]
      exact mul_le_mul_of_nonneg_right (herr t ht) hk₀
    _ = _ := intervalIntegral.integral_const_mul ..

private theorem integral_power_window {α β : ℝ} (hα : 0<α) (hab : α<β) :
    Tendsto (fun Y : ℕ => ∫ t in (Y:ℝ)^α..(Y:ℝ)^β, primePi t/t^2) atTop (𝓝 (Real.log (β/α))) := by
  let Q := Real.log (β/α)
  have hQ : 0<Q := Real.log_pos ((one_lt_div hα).mpr hab)
  have hpow := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(Q+1)
  have hδ : 0<δ := div_pos hε (by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp pi_log_div_tendsto δ hδ)
  filter_upwards [hpow.eventually_ge_atTop T,eventually_ge_atTop (2:ℕ)] with Y hYT hY
  have hy : 1<(Y:ℝ) := by exact_mod_cast (show 1<Y by omega)
  have hy₀ := zero_lt_one.trans hy
  have hlog := Real.log_pos hy
  have hpa := Real.one_lt_rpow hy hα
  have hpab := Real.rpow_le_rpow_of_exponent_le hy.le hab.le
  have hbounds (t : ℝ) (ht : t ∈ Set.Icc ((Y:ℝ)^α) ((Y:ℝ)^β)) :
      |primePi t*Real.log t/t-1| ≤ δ := by
    simpa only [Real.dist_eq] using (hT t (hYT.trans ht.1)).le
  have h := comparison_integral hpa hpab hbounds
  have hmain : Real.log (Real.log ((Y:ℝ)^β))-Real.log (Real.log ((Y:ℝ)^α)) = Q := by
    rw [Real.log_rpow hy₀,Real.log_rpow hy₀,Real.log_mul (hα.trans hab).ne' hlog.ne',
      Real.log_mul hα.ne' hlog.ne']
    dsimp only [Q]
    rw [Real.log_div (hα.trans hab).ne' hα.ne']
    ring
  rw [hmain] at h
  apply (show |(∫ t in (Y:ℝ)^α..(Y:ℝ)^β, primePi t/t^2)-Q| ≤ δ*Q from h).trans_lt
  have hscale : δ*(Q+1)=ε := div_mul_cancel₀ _ (by linarith)
  linarith only [hscale,hδ]

/-- The prime reciprocal mass on a fixed power window tends to the logarithm
of its ratio of exponents. The only analytic number-theoretic input is ordinary PNT. -/
theorem prime_reciprocal_window_tendsto {α β : ℝ} (hα : 0<α) (hab : α<β) :
    Tendsto (fun Y : ℕ => ∑ p ∈ primeReciprocalWindow Y α β, 1/(p:ℝ))
      atTop (𝓝 (Real.log (β/α))) := by
  have ha := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hb := (tendsto_rpow_atTop (hα.trans hab)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ((pi_div_tendsto_zero.comp hb).sub (pi_div_tendsto_zero.comp ha)).add (integral_power_window hα hab)
  rw [sub_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with Y hY
  have hy : 1<(Y:ℝ) := by exact_mod_cast (show 1<Y by omega)
  exact (window_abel (Real.rpow_pos_of_pos (zero_lt_one.trans hy) _)
    (Real.rpow_le_rpow_of_exponent_le hy.le hab.le)).symm

/-- Even when β=1, the number of primes in the window is little-o of the target. -/
theorem prime_reciprocal_window_card_div_tendsto {α β : ℝ} (hβ : β≤1) :
    Tendsto (fun Y : ℕ => ((primeReciprocalWindow Y α β).card:ℝ)/Y) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun Y : ℕ => primePi Y/Y)
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with Y hY
    have hy : 1≤(Y:ℝ) := by exact_mod_cast hY
    have hle : (Y:ℝ)^β ≤ Y := (Real.rpow_le_rpow_of_exponent_le hy hβ).trans_eq (Real.rpow_one _)
    have hsub : primeReciprocalWindow Y α β ⊆ Nat.primesLE Y := by
      intro p hp
      obtain ⟨_,hw,hp⟩ := mem_primeReciprocalWindow.mp hp
      exact Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp (hw.trans hle),hp⟩
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [primePi,Nat.floor_natCast,Nat.primesLE_card_eq_primeCounting] using
      (Nat.cast_le.mpr (card_le_card hsub) : ((primeReciprocalWindow Y α β).card:ℝ)≤_)
  · exact pi_div_tendsto_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

/-- Every discarded prime contributes more than α log Y to the logarithm of
the product of the prime divisors of Y. Thus at most 1/α such primes occur. -/
theorem prime_reciprocal_window_nonunit_card_le {Y : ℕ} (hY : 1<Y) {α β : ℝ} (hα : 0<α) :
    (((primeReciprocalWindow Y α β).filter (fun p => ¬p.Coprime Y)).card:ℝ) ≤ 1/α := by
  let B := (primeReciprocalWindow Y α β).filter (fun p => ¬p.Coprime Y)
  have hy : (1:ℝ)<Y := by exact_mod_cast hY
  have hy₀ := zero_lt_one.trans hy
  have hl := Real.log_pos hy
  have hsub : B ⊆ Y.primeFactors := by
    intro p hp
    obtain ⟨hw,hc⟩ := mem_filter.mp hp
    have hprime := (mem_primeReciprocalWindow.mp hw).2.2
    exact Nat.mem_primeFactors.mpr ⟨hprime,by simpa only [hprime.coprime_iff_not_dvd,not_not] using hc,by omega⟩
  have hlog : (B.card:ℝ)*(α*Real.log Y) ≤ Real.log Y := calc
    _ = ∑ _p ∈ B, α*Real.log Y := by simp
    _ ≤ ∑ p ∈ B, Real.log p := by
      apply sum_le_sum
      intro p hp
      rw [← Real.log_rpow hy₀]
      exact Real.log_le_log (Real.rpow_pos_of_pos hy₀ _) (mem_primeReciprocalWindow.mp (mem_filter.mp hp).1).1.le
    _ ≤ ∑ p ∈ Y.primeFactors, Real.log p := sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log ((∏ p ∈ Y.primeFactors,p : ℕ):ℝ) := by
      rw [Nat.cast_prod,Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    _ ≤ _ := Real.log_le_log (Nat.cast_pos.mpr (prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)))
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) Y.prod_primeFactors_dvd))
  apply (le_div_iff₀ hα).mpr
  apply le_of_mul_le_mul_right (a:=Real.log Y) _ hl
  simpa only [mul_assoc,one_mul] using hlog

/-- Relative to the full window, coprimality with the moving target costs at most
1/(α Y^α) in absolute reciprocal mass. -/
theorem prime_reciprocal_window_nonunit_mass_le {Y : ℕ} (hY : 1<Y) {α β : ℝ} (hα : 0<α) :
    let s := ∑ p ∈ primeReciprocalWindow Y α β, 1/(p:ℝ)
    let u := ∑ p ∈ unitPrimeReciprocalWindow Y α β, 1/(p:ℝ)
    0≤s-u ∧ s-u≤1/(α*(Y:ℝ)^α) := by
  intro s u
  let W := primeReciprocalWindow Y α β
  let B := W.filter (fun p => ¬p.Coprime Y)
  have hsplit := sum_filter_add_sum_filter_not (s:=W) (p:=fun p => p.Coprime Y) (f:=fun p => 1/(p:ℝ))
  change u + (∑ p ∈ B, 1/(p:ℝ)) = s at hsplit
  have difference : s-u = ∑ p ∈ B, 1/(p:ℝ) := by linarith only [hsplit]
  rw [difference]
  have hy : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have hpw := Real.rpow_pos_of_pos hy α
  refine ⟨sum_nonneg (fun p _ => by positivity),?_⟩
  calc
    _ ≤ ∑ _p ∈ B, 1/(Y:ℝ)^α := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hpw (mem_primeReciprocalWindow.mp (mem_filter.mp hp).1).1.le
    _ = (B.card:ℝ)*(1/(Y:ℝ)^α) := by simp
    _ ≤ (1/α)*(1/(Y:ℝ)^α) := mul_le_mul_of_nonneg_right (prime_reciprocal_window_nonunit_card_le hY hα)
      (one_div_nonneg.mpr hpw.le)
    _ = _ := by ring

/-- Requiring coprimality with Y preserves the sharp reciprocal mass at every
fixed power window, including a window whose upper exponent equals one. -/
theorem unit_prime_reciprocal_window_tendsto {α β : ℝ} (hα : 0<α) (hab : α<β) :
    Tendsto (fun Y : ℕ => ∑ p ∈ unitPrimeReciprocalWindow Y α β, 1/(p:ℝ))
      atTop (𝓝 (Real.log (β/α))) := by
  let s (Y : ℕ) := ∑ p ∈ primeReciprocalWindow Y α β, 1/(p:ℝ)
  let u (Y : ℕ) := ∑ p ∈ unitPrimeReciprocalWindow Y α β, 1/(p:ℝ)
  have hlim : Tendsto (fun Y : ℕ => 1/(α*(Y:ℝ)^α)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop.const_mul α⁻¹
    simpa only [Pi.inv_apply,Function.comp_apply,mul_zero,one_div,mul_inv] using h
  have hdiff : Tendsto (fun Y : ℕ => s Y-u Y) atTop (𝓝 0) := by
    apply squeeze_zero' (g:=fun Y : ℕ => 1/(α*(Y:ℝ)^α)) _ _ hlim
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with Y hY using (prime_reciprocal_window_nonunit_mass_le hY hα).1
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with Y hY using (prime_reciprocal_window_nonunit_mass_le hY hα).2
  have h := (prime_reciprocal_window_tendsto hα hab).sub hdiff
  rw [sub_zero] at h
  exact h.congr (fun Y => sub_sub_cancel (s Y) (u Y))

theorem unit_prime_reciprocal_window_eventually_lower {α β ε : ℝ} (hα : 0<α) (hab : α<β) (hε : 0<ε) :
    ∀ᶠ Y : ℕ in atTop, Real.log (β/α)-ε < ∑ p ∈ unitPrimeReciprocalWindow Y α β, 1/(p:ℝ) :=
  (unit_prime_reciprocal_window_tendsto hα hab).eventually_const_lt (sub_lt_self _ hε)

theorem unit_prime_reciprocal_window_card_div_tendsto {α β : ℝ} (hβ : β≤1) :
    Tendsto (fun Y : ℕ => ((unitPrimeReciprocalWindow Y α β).card:ℝ)/Y) atTop (𝓝 0) := by
  apply squeeze_zero' (g:=fun Y : ℕ => ((primeReciprocalWindow Y α β).card:ℝ)/Y) _ _
    (prime_reciprocal_window_card_div_tendsto hβ)
  · exact Eventually.of_forall (fun _ => by positivity)
  · exact Eventually.of_forall (fun Y => div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..))
      (Nat.cast_nonneg Y))

theorem unit_prime_reciprocal_window_eventually_card_le {α β ε : ℝ} (hβ : β≤1) (hε : 0<ε) :
    ∀ᶠ Y : ℕ in atTop, ((unitPrimeReciprocalWindow Y α β).card:ℝ) ≤ ε*Y := by
  have h := (unit_prime_reciprocal_window_card_div_tendsto (α:=α) hβ).eventually_lt_const hε
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with Y hcount hY
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hY : (0:ℝ)<Y)).mp hcount).le

end GoldbachBridge.RoughReflection
