import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log

namespace GoldbachChebyshevEndpoint

open Finset

noncomputable def frozenBound : Prop :=
  ∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 →
    |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, Real.log (↑x3 : ℝ) - (↑x1 : ℝ)| ≤
      (↑x1 : ℝ) / ((100000 : ℝ) * Real.log (↑x1 : ℝ))

theorem frozen_theta_lower (h : frozenBound) (n : ℕ) (hn : 1000000000000 ≤ n) :
    (n : ℝ) - (n : ℝ) / (100000 * Real.log (n : ℝ)) ≤ Chebyshev.theta n := by
  have hb := h n (by norm_num; exact hn)
  change |(∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) - (n : ℝ)| ≤ _ at hb
  rw [show (∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) =
      Chebyshev.theta n by
    unfold Chebyshev.theta
    simp only [Nat.floor_natCast, Finset.sum_filter]
    have hg : range (n + 1) = insert 0 (Ioc 0 n) := by
      ext k
      simp only [mem_range, mem_insert, mem_Ioc]
      omega
    rw [hg, sum_insert (by simp)]
    simp] at hb
  linarith only [(abs_le.mp hb).1]

private theorem exp_pow_rat (a b : ℕ) (hb : b ≠ 0) :
    Real.exp ((a : ℝ) / b) ^ b = Real.exp 1 ^ a := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  field_simp

private theorem exp_rat_le (a b : ℕ) (hb : b ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (hh : (2.7182818286 : ℝ) ^ a ≤ t ^ b) : Real.exp ((a : ℝ) / b) ≤ t := by
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le ht hb).mp
  rw [exp_pow_rat a b hb]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le a).trans hh

private theorem le_exp_rat (a b : ℕ) (hb : b ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (hh : t ^ b ≤ (2.7182818283 : ℝ) ^ a) : t ≤ Real.exp ((a : ℝ) / b) := by
  apply (pow_le_pow_iff_left₀ ht (Real.exp_pos _).le hb).mp
  rw [exp_pow_rat a b hb]
  exact hh.trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le a)

set_option maxRecDepth 3000 in
private theorem window_exp_lower : (1000000000000 : ℝ) ≤ Real.exp (553 / 20) := by
  apply le_exp_rat 553 20 (by decide) _ (by positivity)
  rw [show (2.7182818283 : ℝ) = (27182818283 : ℝ) / 10000000000 by norm_num,
    div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast
    (show (1000000000000 : ℕ) ^ 20 * 10000000000 ^ 553 ≤ 27182818283 ^ 553 by decide +kernel)

set_option maxRecDepth 3000 in
private theorem exp_27_le : Real.exp 27 ≤ (1000000000000 : ℝ) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
    exp_rat_le 27 1 (by decide) 1000000000000 (by positivity) (by norm_num1)

set_option maxRecDepth 3000 in
private theorem exp_57_div_2_le : Real.exp (57 / 2) ≤ (1550000 : ℝ) ^ 2 := by
  apply exp_rat_le 57 2 (by decide) _ (by positivity)
  norm_num1

set_option maxRecDepth 3000 in
private theorem exp_577_div_20_le : Real.exp (577 / 20) ≤ (1850000 : ℝ) ^ 2 := by
  apply exp_rat_le 577 20 (by decide) _ (by positivity)
  rw [show (2.7182818286 : ℝ) = (27182818286 : ℝ) / 10000000000 by norm_num,
    div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast
    (show (27182818286 : ℕ) ^ 577 ≤ (1850000 ^ 2) ^ 20 * 10000000000 ^ 577 by decide +kernel)

set_option maxRecDepth 3000 in
private theorem exp_227_div_8_le : Real.exp (227 / 8) ≤ (1500000 : ℝ) ^ 2 := by
  apply exp_rat_le 227 8 (by decide) _ (by positivity)
  norm_num1

set_option maxRecDepth 3000 in
private theorem lower_exp_57_div_2 : (2300000000000 : ℝ) ≤ Real.exp (57 / 2) := by
  apply le_exp_rat 57 2 (by decide) _ (by positivity)
  norm_num1

set_option maxRecDepth 3000 in
private theorem exp_142_div_5_le : Real.exp (142 / 5) ≤ (2300000000000 : ℝ) := by
  apply exp_rat_le 142 5 (by decide) _ (by positivity)
  norm_num1

private theorem psi_gap_floor (h : frozenBound) {x ℓ : ℝ}
    (hx : (1000000000000 : ℝ) ≤ x) (hl : 0 < ℓ) (hlx : ℓ ≤ Real.log (⌊x⌋₊ : ℝ)) :
    (69 / 100 : ℝ) * Real.sqrt x - x / (100000 * ℓ) - 2 ≤ Chebyshev.psi x - x := by
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 1000000000000).trans hx
  have hfloor : 1000000000000 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hθ := frozen_theta_lower h _ hfloor
  rw [← Chebyshev.theta_eq_theta_coe_floor x] at hθ
  have hfloorle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfrac : (⌊x⌋₊ : ℝ) / (100000 * Real.log (⌊x⌋₊ : ℝ)) ≤ x / (100000 * ℓ) := by
    exact div_le_div₀ hx0 hfloorle (by positivity)
      (mul_le_mul_of_nonneg_left hlx (by norm_num))
  have hs : 1000000 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000000)]
    refine Real.sqrt_le_sqrt ?_
    norm_num
    exact hx
  have hsf : 7 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor ((by norm_num : (7 : ℝ) ≤ 1000000).trans hs)
  have hψ := Chebyshev.psi_ge_of_seven_le hsf
  rw [← Chebyshev.psi_eq_psi_coe_floor (Real.sqrt x)] at hψ
  have hψ' : (⌊Real.sqrt x⌋₊ : ℝ) * (69 / 100) ≤ Chebyshev.psi (Real.sqrt x) :=
    (mul_le_mul_of_nonneg_left
      (Real.log_two_gt_d9.le.trans' (by norm_num)) (Nat.cast_nonneg _)).trans hψ
  have hC := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx0
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hC
  have h3 := Chebyshev.psi_nonneg (x ^ ((3 : ℝ)⁻¹))
  have h7 := Chebyshev.psi_nonneg (x ^ ((7 : ℝ)⁻¹))
  linarith only [hθ, hC, h3, h7, hψ', hfrac, Nat.lt_floor_add_one x,
    Nat.lt_floor_add_one (Real.sqrt x)]

private theorem log_floor_ge_27 {x : ℝ} (hx : 1000000000000 ≤ x) :
    (27 : ℝ) ≤ Real.log (⌊x⌋₊ : ℝ) := by
  have hf : 1000000000000 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hn : (1000000000000 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hf
  exact (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < (⌊x⌋₊ : ℝ))).2 (exp_27_le.trans hn)

private theorem log_floor_ge_142_div_5 {u : ℝ} (hu : 57 / 2 ≤ u) :
    (142 / 5 : ℝ) ≤ Real.log (⌊Real.exp u⌋₊ : ℝ) := by
  have hf : 2300000000000 ≤ ⌊Real.exp u⌋₊ :=
    Nat.le_floor (lower_exp_57_div_2.trans (Real.exp_le_exp.mpr hu))
  have hn : (2300000000000 : ℝ) ≤ (⌊Real.exp u⌋₊ : ℝ) := by exact_mod_cast hf
  exact (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < (⌊Real.exp u⌋₊ : ℝ))).2
    (exp_142_div_5_le.trans hn)

private theorem scaled_gap (h : frozenBound) {x ℓ rMax a : ℝ}
    (hx : (1000000000000 : ℝ) ≤ x) (hl : 0 < ℓ) (hlx : ℓ ≤ Real.log (⌊x⌋₊ : ℝ))
    (hr : 0 ≤ rMax) (hxmax : x ≤ rMax ^ 2)
    (ha : 0 ≤ (69 / 100 : ℝ) - rMax / (100000 * ℓ))
    (han : a ≤ ((69 / 100 : ℝ) - rMax / (100000 * ℓ)) * 1000000 - 2) :
    a ≤ Chebyshev.psi x - x := by
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 1000000000000).trans hx
  have hs := Real.sqrt_nonneg x
  have hsq := Real.sq_sqrt hx0
  have hsmax : Real.sqrt x ≤ rMax := (pow_le_pow_iff_left₀ hs hr (by decide : (2 : ℕ) ≠ 0)).mp
    (by rw [hsq]; exact hxmax)
  have hsmin : 1000000 ≤ Real.sqrt x := (pow_le_pow_iff_left₀ (by norm_num) hs
    (by decide : (2 : ℕ) ≠ 0)).mp (by rw [hsq]; norm_num; exact hx)
  have hmul := mul_le_mul_of_nonneg_right hsmax hs
  have hfrac := (div_le_div_iff_of_pos_right
    (show 0 < 100000 * ℓ by positivity)).2 hmul
  rw [← pow_two, hsq, mul_comm rMax, mul_div_assoc] at hfrac
  have hcoeff := mul_le_mul_of_nonneg_left hsmin ha
  have hpsi := psi_gap_floor h hx hl hlx
  calc
    a ≤ ((69 / 100 : ℝ) - rMax / (100000 * ℓ)) * 1000000 - 2 := han
    _ ≤ ((69 / 100 : ℝ) - rMax / (100000 * ℓ)) * Real.sqrt x - 2 :=
      sub_le_sub_right hcoeff _
    _ ≤ (69 / 100 : ℝ) * Real.sqrt x - x / (100000 * ℓ) - 2 := by
      rw [sub_mul, mul_comm (rMax / (100000 * ℓ))]
      linarith only [hfrac]
    _ ≤ Chebyshev.psi x - x := hpsi

theorem nonneg_on_window (h : frozenBound) {u : ℝ} (hu : 553 / 20 ≤ u) (hv : u ≤ 577 / 20) :
    0 ≤ Chebyshev.psi (Real.exp u) - Real.exp u := by
  have hx := window_exp_lower.trans (Real.exp_le_exp.mpr hu)
  by_cases hsplit : u ≤ 57 / 2
  · refine scaled_gap h (ℓ := 27) (rMax := 1550000) hx (by norm_num)
      (log_floor_ge_27 hx) (by norm_num) ?_ (by norm_num) (by norm_num)
    exact (Real.exp_le_exp.mpr hsplit).trans exp_57_div_2_le
  · refine scaled_gap h (ℓ := 142 / 5) (rMax := 1850000) hx (by norm_num)
      (log_floor_ge_142_div_5 (le_of_not_ge hsplit)) (by norm_num) ?_ (by norm_num) (by norm_num)
    exact (Real.exp_le_exp.mpr hv).trans exp_577_div_20_le

theorem positive_on_center (h : frozenBound) {u : ℝ} (hu : 225 / 8 ≤ u) (hv : u ≤ 227 / 8) :
    (130000 : ℝ) ≤ Chebyshev.psi (Real.exp u) - Real.exp u := by
  have hx := window_exp_lower.trans (Real.exp_le_exp.mpr ((by norm_num : (553 : ℝ) / 20 ≤ 225 / 8).trans hu))
  refine scaled_gap h (ℓ := 27) (rMax := 1500000) hx (by norm_num)
    (log_floor_ge_27 hx) (by norm_num) ?_ (by norm_num) (by norm_num)
  exact (Real.exp_le_exp.mpr hv).trans exp_227_div_8_le

end GoldbachChebyshevEndpoint

open Set MeasureTheory Finset Asymptotics Filter

namespace GoldbachChebyshevEndpoint

noncomputable def discrepancy (u : ℝ) : ℝ :=
  Chebyshev.psi (Real.exp u) - Real.exp u

noncomputable def spectral (s : ℂ) : ℂ :=
  -deriv riemannZeta s / (s * riemannZeta s) - 1 / (s - 1)

private theorem chebyshev_mellin_raw (s : ℂ) (hs : 1 < s.re) :
    (∫ u in Ioi (0 : ℝ), (Chebyshev.psi (Real.exp u) : ℂ) * Complex.exp (-s * u)) =
      -deriv riemannZeta s / (s * riemannZeta s) := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let g : ℝ → ℂ := fun t => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hSn : LSeriesSummable f s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hSum (t : ℝ) : (∑ n ∈ Icc 1 ⌊t⌋₊, f n) = (Chebyshev.psi t : ℂ) := by
    have hsIc : Finset.Icc 1 ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    unfold Chebyshev.psi f
    simp only [Complex.ofReal_sum, hsIc]
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, f k) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine isBigO_of_le' (c := Real.log 4 + 4) atTop fun n => ?_
    have hn := hSum (n : ℝ)
    rw [Nat.floor_natCast] at hn
    dsimp
    rw [hn]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _),
      Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (n : ℝ))]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
  have hv := LSeries_eq_mul_integral f (r := 1) (by norm_num) hs hSn hO
  simp_rw [hSum] at hv
  change LSeries f s = s * ∫ t in Ioi (1 : ℝ), g t at hv
  have hs0 : s ≠ 0 := fun he => by
    rw [he, Complex.zero_re] at hs
    linarith
  have ht : (∫ u in Ioi (0 : ℝ), (Chebyshev.psi (Real.exp u) : ℂ) * Complex.exp (-s * u)) =
      ∫ t in Ioi (1 : ℝ), g t := by
    rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    dsimp [g]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    rw [Complex.ofReal_exp]
    rw [show (u : ℂ) * (-(s + 1)) = -s * u - u by ring, Complex.exp_sub]
    field_simp [Complex.exp_ne_zero]
  rw [ht]
  have he : (∫ t in Ioi (1 : ℝ), g t) = LSeries f s / s := by
    apply (eq_div_iff hs0).2
    rw [mul_comm, hv]
  rw [he, show LSeries f s = -deriv riemannZeta s / riemannZeta s from
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  ring

theorem integrable_chebyshev_weight (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => (Chebyshev.psi (Real.exp u) : ℂ) * Complex.exp (-s * u))
      (Ioi (0 : ℝ)) := by
  have hb : IntegrableOn (fun u : ℝ => (Real.log 4 + 4) * Real.exp ((1 - s.re) * u))
      (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).const_mul _
  refine hb.mono' ?_ ?_
  · have hm : Measurable (fun u : ℝ => Chebyshev.psi (Real.exp u)) :=
      Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable
    exact (((Complex.continuous_ofReal.measurable.comp hm).mul
      (by fun_prop : Measurable (fun u : ℝ => Complex.exp (-s * u))))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
      Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hp := Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le
    calc
      _ ≤ (Real.log 4 + 4) * Real.exp u * Real.exp (-s.re * u) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem integrable_discrepancy_weight (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => (discrepancy u : ℂ) * Complex.exp (-s * u)) (Ioi (0 : ℝ)) := by
  have hb := integrableOn_exp_mul_complex_Ioi (a := 1 - s) (by simp; linarith : (1 - s).re < 0) 0
  convert (integrable_chebyshev_weight s hs).sub hb using 1
  ext u
  simp only [discrepancy, Complex.ofReal_sub, Complex.ofReal_exp]
  rw [sub_mul, ← Complex.exp_add]
  congr 2
  ring

theorem mellin_discrepancy (s : ℂ) (hs : 1 < s.re) :
    (∫ u in Ioi (0 : ℝ), (discrepancy u : ℂ) * Complex.exp (-s * u)) = spectral s := by
  have hb := integrableOn_exp_mul_complex_Ioi (a := 1 - s) (by simp; linarith : (1 - s).re < 0) 0
  have hf : ∀ u : ℝ, (discrepancy u : ℂ) * Complex.exp (-s * u) =
      (Chebyshev.psi (Real.exp u) : ℂ) * Complex.exp (-s * u) - Complex.exp ((1 - s) * u) := by
    intro u
    simp only [discrepancy, Complex.ofReal_sub, Complex.ofReal_exp]
    rw [sub_mul, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hf]
  rw [integral_sub (integrable_chebyshev_weight s hs) hb, chebyshev_mellin_raw s hs,
    integral_exp_mul_complex_Ioi (a := 1 - s) (by simp; linarith : (1 - s).re < 0)]
  simp only [spectral, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg]
  ring

end GoldbachChebyshevEndpoint

open Finset

namespace GoldbachChebyshevEndpoint

noncomputable def carrier (v : ℝ) : ℂ := Complex.exp (Complex.I * ((v / 10 : ℝ) : ℂ))

noncomputable def periodAverage (v : ℝ) : ℂ :=
  (∑ j ∈ range 84, (carrier v) ^ j) / 84

noncomputable def periodKernel (v : ℝ) : ℝ := ‖periodAverage v‖ ^ (24 : ℕ)

private theorem carrier_norm (v : ℝ) : ‖carrier v‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem carrier_pow (v : ℝ) (j : ℕ) :
    carrier v ^ j = Complex.exp (Complex.I * (((j : ℝ) * (v / 10)) : ℂ)) := by
  unfold carrier
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem periodKernel_nonneg (v : ℝ) : 0 ≤ periodKernel v := by
  unfold periodKernel
  positivity

theorem periodKernel_le_one (v : ℝ) : periodKernel v ≤ 1 := by
  have h : ‖periodAverage v‖ ≤ 1 := by
    unfold periodAverage
    rw [norm_div, show ‖(84 : ℂ)‖ = (84 : ℝ) by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 84)).2
    calc
      _ ≤ ∑ j ∈ range 84, ‖carrier v ^ j‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow, carrier_norm]
  unfold periodKernel
  exact pow_le_one₀ (norm_nonneg _) h

set_option maxHeartbeats 800000 in
private theorem kernel_bound_of_sin (v : ℝ) {r : ℝ}
    (hr : 0 < r) (hv : r ≤ |Real.sin (v / 20)|) :
    periodKernel v ≤ (1 / (84 * r)) ^ (24 : ℕ) := by
  let z := carrier v
  have hg := congrArg (fun a : ℂ => ‖a‖) (geom_sum_mul z 84)
  have hDen : ‖z - 1‖ = 2 * |Real.sin (v / 20)| := by
    change ‖Complex.exp (Complex.I * ((v / 10 : ℝ) : ℂ)) - 1‖ = _
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show v / 10 / 2 = v / 20 by ring]
  rw [norm_mul, hDen] at hg
  have hNum : ‖z ^ (84 : ℕ) - 1‖ ≤ 2 := by
    have hz : ‖z‖ = 1 := carrier_norm v
    calc
      _ ≤ ‖z ^ (84 : ℕ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  have hsum : ‖∑ j ∈ range 84, z ^ j‖ * r ≤ 1 := by
    let A := ‖∑ j ∈ range 84, z ^ j‖
    change A * r ≤ 1
    calc
      A * r ≤ A * |Real.sin (v / 20)| :=
        mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = A * (2 * |Real.sin (v / 20)|) / 2 := by ring
      _ ≤ 2 / 2 := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2 (hg.trans_le hNum)
      _ = 1 := by norm_num
  unfold periodKernel
  apply pow_le_pow_left₀ (norm_nonneg _) _ 24
  unfold periodAverage
  rw [norm_div, show ‖(84 : ℂ)‖ = (84 : ℝ) by norm_num]
  calc
    _ ≤ (1 / r) / 84 := div_le_div_of_nonneg_right ((le_div_iff₀ hr).2 hsum) (by norm_num)
    _ = _ := by ring

private theorem abs_sin_abs_div (v : ℝ) :
    |Real.sin (v / 20)| = |Real.sin (|v| / 20)| := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
  · rw [abs_of_nonpos hv, neg_div, Real.sin_neg, abs_neg]

theorem periodKernel_near_tail (v : ℝ) (hv : 0 < |v|) (hV : |v| ≤ 5) :
    periodKernel v ≤ (1 / ((1029 / 250 : ℝ) * |v|)) ^ (24 : ℕ) := by
  let x : ℝ := |v| / 20
  have hx : 0 < x := by dsimp [x]; positivity
  have hX : x ≤ 1 / 4 := by dsimp [x]; linarith
  have hxx : x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hx.le hX 2
  have hxxx := mul_le_mul_of_nonneg_left hxx hx.le
  have hsin : (49 / 50 : ℝ) * x ≤ Real.sin x := by
    nlinarith only [Real.sin_ge_sub_cube hx.le, hxxx, hx]
  have h := kernel_bound_of_sin v (r := (49 / 50 : ℝ) * x) (by positivity) (by
    rw [abs_sin_abs_div, abs_of_nonneg (hsin.trans' (by positivity))]
    exact hsin)
  convert h using 3
  dsimp [x]
  ring

private theorem sin_quarter_le {x : ℝ} (hx : 1 / 4 ≤ x) (hX : x ≤ 47 / 20) :
    (6 / 25 : ℝ) ≤ Real.sin x := by
  have hbase : (6 / 25 : ℝ) ≤ Real.sin (1 / 4) :=
    (by norm_num : (6 / 25 : ℝ) ≤ 1 / 4 - (1 / 4) ^ (3 : ℕ) / 6).trans
      (Real.sin_ge_sub_cube (by norm_num))
  have hp := Real.pi_gt_three
  have hA : (1 / 4 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  by_cases hu : x ≤ Real.pi / 2
  · exact hbase.trans (Real.monotoneOn_sin hA ⟨by linarith, hu⟩ hx)
  · rw [← Real.sin_pi_sub x]
    exact hbase.trans (Real.monotoneOn_sin hA ⟨by linarith, by linarith⟩ (by linarith))

theorem periodKernel_middle_tail (v : ℝ) (hv : 5 ≤ |v|) (hV : |v| ≤ 47) :
    periodKernel v ≤ (1 / ((84 : ℝ) * (6 / 25))) ^ (24 : ℕ) := by
  apply kernel_bound_of_sin v (by norm_num)
  rw [abs_sin_abs_div]
  exact (sin_quarter_le (by linarith : 1 / 4 ≤ |v| / 20)
    (by linarith : |v| / 20 ≤ 47 / 20)).trans (le_abs_self _)

private theorem center_sum_sq :
    (∑ j ∈ range 84, ((j : ℝ) - 83 / 2) ^ 2) = 49385 := by
  have hd : (∑ j ∈ range 84, (2 * (j : ℤ) - 83) ^ (2 : ℕ)) = 197540 := by
    decide +kernel
  have hR := congrArg (fun k : ℤ => (k : ℝ)) hd
  push_cast at hR
  have hT : (∑ j ∈ range 84, (2 * (j : ℝ) - 83) ^ 2) =
      4 * ∑ j ∈ range 84, ((j : ℝ) - 83 / 2) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  linarith only [hR, hT]

set_option maxHeartbeats 1000000 in
theorem periodKernel_center (v : ℝ) (hv : |v| ≤ 1 / 8) :
    (8 / 25 : ℝ) ≤ periodKernel v := by
  let z := Complex.exp (Complex.I * (((-(83 / 2 : ℝ) * (v / 10)) : ℝ) : ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hform :
      z * periodAverage v =
        (∑ j ∈ range 84, Complex.exp (Complex.I * ((((j : ℝ) - 83 / 2) * (v / 10)) : ℂ))) / 84 := by
    unfold periodAverage
    rw [← mul_div_assoc, mul_sum]
    apply congrArg (fun w : ℂ => w / 84)
    refine sum_congr rfl fun j _ => ?_
    rw [carrier_pow, ← Complex.exp_add]
    dsimp [z]
    rw [← mul_add]
    apply congrArg (fun t : ℂ => Complex.exp (Complex.I * t))
    push_cast
    ring
  have hRe :
      (z * periodAverage v).re = (∑ j ∈ range 84, Real.cos (((j : ℝ) - 83 / 2) * (v / 10))) / 84 := by
    rw [hform]
    rw [show (84 : ℂ) = ((84 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.re_sum]
    simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hSum : (84 : ℝ) - 49385 * (v / 10) ^ 2 / 2 ≤
      ∑ j ∈ range 84, Real.cos (((j : ℝ) - 83 / 2) * (v / 10)) := by
    have hn : (∑ j ∈ range 84, (1 - ((((j : ℝ) - 83 / 2) * (v / 10)) ^ 2 / 2))) =
        (84 : ℝ) - 49385 * (v / 10) ^ 2 / 2 := by
      rw [sum_sub_distrib]
      have hn2 :
          (∑ j ∈ range 84, (((j : ℝ) - 83 / 2) * (v / 10)) ^ 2 / 2) =
          (∑ j ∈ range 84, ((j : ℝ) - 83 / 2) ^ 2) * ((v / 10) ^ 2 / 2) := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
      rw [hn2, center_sum_sq]
      norm_num
      <;> ring
    rw [← hn]
    exact sum_le_sum fun j _ => Real.one_sub_sq_div_two_le_cos
  have hv2 : v ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hQ : 954 / 1000 ≤ (z * periodAverage v).re := by
    rw [hRe, le_div_iff₀ (by norm_num : (0 : ℝ) < 84)]
    nlinarith only [hv2, hSum]
  have hNorm := hQ.trans (Complex.re_le_norm (z * periodAverage v))
  rw [norm_mul, hz, one_mul] at hNorm
  unfold periodKernel
  have hi : (8 / 25 : ℝ) ≤ (954 / 1000 : ℝ) ^ (24 : ℕ) := by norm_num
  exact hi.trans (pow_le_pow_left₀ (by norm_num) hNorm 24)

end GoldbachChebyshevEndpoint

open Set MeasureTheory

namespace GoldbachChebyshevEndpoint

private noncomputable def nearCoeff : ℝ :=
  (1 / (10 ^ (5 : ℕ) : ℝ)) * (1 / (1029 / 250 : ℝ)) ^ (24 : ℕ)

private noncomputable def midCoeff : ℝ := (1 / ((84 : ℝ) * (6 / 25))) ^ (24 : ℕ)

private noncomputable def nearShape (v : ℝ) : ℝ :=
  (Ioi (3 / 5 : ℝ)).indicator (fun t => nearCoeff * t ^ (-24 : ℝ)) v

private noncomputable def decay (u : ℝ) : ℝ := Real.exp (-u / 2)

private noncomputable def tailEnvelope (u : ℝ) : ℝ :=
  nearShape (u - 113 / 4) + nearShape (113 / 4 - u) + midCoeff * decay u +
    (Ioi (75 : ℝ)).indicator decay u

private noncomputable def centerHeight : ℝ := 41600 / (1500000 : ℝ) ^ (3 : ℕ)

private noncomputable def gain (u : ℝ) : ℝ :=
  (Icc (225 / 8 : ℝ) (227 / 8)).indicator (fun _ => centerHeight) u

noncomputable def testWeight (u : ℝ) : ℝ :=
  Real.exp (-(3 / 2 : ℝ) * u) * periodKernel (u - 113 / 4)

private theorem nearShape_nonneg (u : ℝ) : 0 ≤ nearShape u := by
  unfold nearShape
  exact indicator_nonneg (s := Set.Ioi (3 / 5 : ℝ))
    (f := fun x : ℝ => nearCoeff * x ^ (-24 : ℝ)) (fun x (hx : 3 / 5 < x) =>
    mul_nonneg (by unfold nearCoeff; positivity) (Real.rpow_nonneg (by linarith : 0 ≤ x) _)) u

private theorem tail_nonneg (u : ℝ) : 0 ≤ tailEnvelope u := by
  exact add_nonneg
    (add_nonneg (add_nonneg (nearShape_nonneg _) (nearShape_nonneg _))
      (by unfold midCoeff decay; positivity))
    (indicator_nonneg (fun x _ => (Real.exp_pos (-x / 2)).le) u)

private theorem nearShape_integrable : Integrable nearShape := by
  unfold nearShape
  have hh : IntegrableOn (fun x => nearCoeff * x ^ (-24 : ℝ)) (Ioi (3 / 5 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-24 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 3 / 5)).const_mul nearCoeff
  exact hh.integrable_indicator measurableSet_Ioi

private theorem integral_nearShape :
    (∫ u : ℝ, nearShape u) = nearCoeff * (3 / 5 : ℝ) ^ (-23 : ℝ) / 23 := by
  unfold nearShape
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt
    (by norm_num : (-24 : ℝ) < -1) (by norm_num : (0 : ℝ) < 3 / 5)]
  have hh : (-24 : ℝ) + 1 = -23 := by norm_num
  rw [hh]
  ring

private theorem decay_integrable (a : ℝ) : IntegrableOn decay (Ioi a) := by
  unfold decay
  convert integrableOn_exp_mul_Ioi (a := (-1 / 2 : ℝ)) (by norm_num) a using 1
  ext u
  congr 1
  ring

private theorem decay_integral (a : ℝ) : (∫ u in Ioi a, decay u) = 2 * Real.exp (-a / 2) := by
  unfold decay
  conv_lhs =>
    arg 2
    ext u
    rw [show -u / 2 = (-1 / 2 : ℝ) * u by ring]
  rw [integral_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0)]
  rw [show (-1 / 2 : ℝ) * a = -a / 2 by ring]
  ring

private theorem near_decay_small {u : ℝ} (hu : 93 / 4 ≤ u) : decay u ≤ 1 / (10 ^ (5 : ℕ)) := by
  have hl : (10 ^ (5 : ℕ) : ℝ) ≤ Real.exp (93 / 8) :=
    le_exp_rat 93 8 (by decide) _ (by positivity) (by norm_num1)
  unfold decay
  have he := Real.exp_le_exp.mpr (show -u / 2 ≤ -(93 / 8) by linarith)
  rw [Real.exp_neg] at he
  simpa only [one_div] using he.trans ((inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 hl)

private theorem far_decay_small : Real.exp (-(75 / 2 : ℝ)) ≤ 6 / (10 ^ (17 : ℕ)) := by
  have hl : (10 ^ (17 : ℕ) : ℝ) / 6 ≤ Real.exp (75 / 2) :=
    le_exp_rat 75 2 (by decide) _ (by positivity) (by norm_num1)
  rw [Real.exp_neg]
  convert (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 hl using 1
  norm_num

private theorem tail_integral_bound :
    IntegrableOn tailEnvelope (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), tailEnvelope u) ≤ 4 / (10 ^ (16 : ℕ)) := by
  have hNearR : Integrable (fun u : ℝ => nearShape (u - 113 / 4)) :=
    nearShape_integrable.comp_sub_right _
  have hNearL : Integrable (fun u : ℝ => nearShape (113 / 4 - u)) :=
    nearShape_integrable.comp_sub_left _
  have hMid := (decay_integrable 0).const_mul midCoeff
  have hFar := (decay_integrable 75).integrable_indicator measurableSet_Ioi
  refine ⟨(((hNearR.integrableOn.add hNearL.integrableOn).add hMid).add hFar.integrableOn), ?_⟩
  have hR := setIntegral_le_integral (s := Ioi (0 : ℝ)) hNearR
    (Filter.Eventually.of_forall fun u => nearShape_nonneg (u - 113 / 4))
  rw [integral_sub_right_eq_self (μ := volume)] at hR
  have hL := setIntegral_le_integral (s := Ioi (0 : ℝ)) hNearL
    (Filter.Eventually.of_forall fun u => nearShape_nonneg (113 / 4 - u))
  rw [integral_sub_left_eq_self (μ := volume)] at hL
  have h75 :
      (∫ u in Ioi (0 : ℝ), (Ioi (75 : ℝ)).indicator decay u) = ∫ u in Ioi (75 : ℝ), decay u := by
    rw [setIntegral_indicator measurableSet_Ioi]
    rw [show Set.Ioi (0 : ℝ) ∩ Set.Ioi (75 : ℝ) = Set.Ioi (75 : ℝ) from
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num))]
  unfold tailEnvelope
  rw [integral_add _ hFar.integrableOn, integral_add _ hMid,
    integral_add hNearR.integrableOn hNearL.integrableOn, integral_const_mul, h75,
    decay_integral, decay_integral]
  · rw [integral_nearShape] at hR hL
    have hTerms := add_le_add hR hL
    have hBound := add_le_add_right (add_le_add_right hTerms
      (midCoeff * (2 * Real.exp (-(0 : ℝ) / 2)))) (2 * Real.exp (-(75 : ℝ) / 2))
    have hLHS : ((∫ u in Ioi (0 : ℝ), nearShape (u - 113 / 4)) +
        (∫ u in Ioi (0 : ℝ), nearShape (113 / 4 - u))) +
          midCoeff * (2 * Real.exp (-(0 : ℝ) / 2)) + 2 * Real.exp (-(75 : ℝ) / 2) ≤
        nearCoeff * (3 / 5 : ℝ) ^ (-23 : ℝ) / 23 +
          nearCoeff * (3 / 5 : ℝ) ^ (-23 : ℝ) / 23 +
          midCoeff * (2 * Real.exp (-(0 : ℝ) / 2)) + 2 * Real.exp (-(75 : ℝ) / 2) := by
      simpa only [add_assoc, add_comm, add_left_comm] using hBound
    refine hLHS.trans ?_
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
    have hf := mul_le_mul_of_nonneg_left far_decay_small (by norm_num : (0 : ℝ) ≤ 2)
    have ht : nearCoeff * (3 / 5 : ℝ) ^ (-23 : ℝ) / 23 +
        nearCoeff * (3 / 5 : ℝ) ^ (-23 : ℝ) / 23 + midCoeff * 2 +
        2 * (6 / (10 ^ (17 : ℕ))) ≤ (4 : ℝ) / (10 ^ (16 : ℕ)) := by
      rw [show (-23 : ℝ) = -(23 : ℕ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 5), Real.rpow_natCast]
      norm_num [nearCoeff, midCoeff]
    linarith only [ht, hf]
  · exact hNearR.integrableOn.add hNearL.integrableOn
  · exact (hNearR.integrableOn.add hNearL.integrableOn).add hMid

private theorem near_term_bound {u : ℝ} (hu : 3 / 5 < |u - 113 / 4|)
    (hU : |u - 113 / 4| ≤ 5) :
    decay u * periodKernel (u - 113 / 4) ≤ nearShape |u - 113 / 4| := by
  have hv : 0 < |u - 113 / 4| := by linarith
  have hD := near_decay_small (show 93 / 4 ≤ u by
    have h := (abs_le.mp hU).1
    linarith)
  have hp := periodKernel_near_tail (u - 113 / 4) hv hU
  refine (mul_le_mul hD hp (periodKernel_nonneg _) (by positivity)).trans_eq ?_
  rw [nearShape, indicator_of_mem hu]
  unfold nearCoeff
  rw [show (-24 : ℝ) = -(24 : ℕ) by norm_num,
    Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, div_pow, mul_pow]
  ring

private theorem outside_tail_bound {u : ℝ} (hu : 0 < u)
    (hO : ¬ u ∈ Icc (553 / 20 : ℝ) (577 / 20)) :
    decay u * periodKernel (u - 113 / 4) ≤ tailEnvelope u := by
  by_cases hfar : 75 < u
  · have hk := mul_le_mul_of_nonneg_left (periodKernel_le_one (u - 113 / 4))
      (show 0 ≤ decay u from (Real.exp_pos _).le)
    rw [mul_one] at hk
    unfold tailEnvelope
    rw [indicator_of_mem hfar]
    have h1 := nearShape_nonneg (u - 113 / 4)
    have h2 := nearShape_nonneg (113 / 4 - u)
    have h3 : 0 ≤ midCoeff * decay u := by unfold midCoeff decay; positivity
    linarith only [hk, h1, h2, h3]
  by_cases hnear : |u - 113 / 4| ≤ 5
  · have hv : 3 / 5 < |u - 113 / 4| := by
      by_contra! hh
      apply hO
      exact ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩
    refine (near_term_bound hv hnear).trans ?_
    unfold tailEnvelope
    rcases le_total 0 (u - 113 / 4) with h | h
    · rw [abs_of_nonneg h]
      have h2 := nearShape_nonneg (113 / 4 - u)
      have h3 : 0 ≤ midCoeff * decay u := by unfold midCoeff decay; positivity
      have h4 : 0 ≤ (Ioi (75 : ℝ)).indicator decay u :=
        indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      linarith only [h2, h3, h4]
    · rw [abs_of_nonpos h, neg_sub]
      have h1 := nearShape_nonneg (u - 113 / 4)
      have h3 : 0 ≤ midCoeff * decay u := by unfold midCoeff decay; positivity
      have h4 : 0 ≤ (Ioi (75 : ℝ)).indicator decay u :=
        indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      linarith only [h1, h3, h4]
  · have hb : |u - 113 / 4| ≤ 47 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine (mul_le_mul_of_nonneg_left
      (periodKernel_middle_tail (u - 113 / 4) (le_of_not_ge hnear) hb)
      (show 0 ≤ decay u from (Real.exp_pos _).le)).trans ?_
    change decay u * midCoeff ≤ _
    unfold tailEnvelope
    have h1 := nearShape_nonneg (u - 113 / 4)
    have h2 := nearShape_nonneg (113 / 4 - u)
    have h4 : 0 ≤ (Ioi (75 : ℝ)).indicator decay u :=
      indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    linarith only [h1, h2, h4, mul_comm (decay u) midCoeff]

private theorem center_weight_lower {u : ℝ} (hU : u ≤ 227 / 8) :
    (1 : ℝ) / 1500000 ^ (3 : ℕ) ≤ Real.exp (-(3 / 2 : ℝ) * u) := by
  have hright : Real.exp u ≤ (1500000 : ℝ) ^ (2 : ℕ) :=
    (Real.exp_le_exp.mpr hU).trans exp_227_div_8_le
  have hr : Real.exp (u / 2) ≤ 1500000 := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num)
      (show (2 : ℕ) ≠ 0 by decide)).mp
    rw [← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ) * (u / 2) = u by norm_num; ring]
    exact hright
  have hx := pow_le_pow_left₀ (Real.exp_pos _).le hr 3
  rw [← Real.exp_nat_mul] at hx
  rw [show -(3 / 2 : ℝ) * u = -((↑(3 : ℕ) : ℝ) * (u / 2)) by norm_num; ring,
    Real.exp_neg, one_div]
  exact (inv_le_inv₀ (by positivity) (Real.exp_pos _)).2 hx

private theorem gain_integrable : Integrable gain := by
  unfold gain
  exact (integrableOn_const (isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc

private theorem gain_integral :
    (30 : ℝ) / (10 ^ (16 : ℕ)) ≤ ∫ u in Ioi (0 : ℝ), gain u := by
  unfold gain
  rw [setIntegral_indicator measurableSet_Icc]
  have hSet : Set.Ioi (0 : ℝ) ∩ Set.Icc (225 / 8 : ℝ) (227 / 8) = Set.Icc (225 / 8 : ℝ) (227 / 8) :=
    Set.inter_eq_right.mpr fun u hu => by
      have h := hu.1
      change 0 < u
      linarith
  rw [hSet, setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num [centerHeight]

private theorem testIntegrable :
    IntegrableOn (fun u => discrepancy u * testWeight u) (Ioi (0 : ℝ)) := by
  have h := integrable_discrepancy_weight (3 / 2) (by norm_num)
  have hExp (u : ℝ) : Complex.exp (-(3 / 2 : ℂ) * u) = (Real.exp (-(3 / 2 : ℝ) * u) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  simp_rw [hExp, ← Complex.ofReal_mul] at h
  have hr : IntegrableOn (fun u => discrepancy u * Real.exp (-(3 / 2 : ℝ) * u))
      (Ioi (0 : ℝ)) := by
    change Integrable (fun u : ℝ => discrepancy u * Real.exp (-(3 / 2 : ℝ) * u))
      (volume.restrict (Set.Ioi (0 : ℝ)))
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp h
  refine hr.norm.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · have hm : Measurable discrepancy :=
      (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).sub
        Real.continuous_exp.measurable
    exact (hm.mul (by unfold testWeight periodKernel periodAverage carrier; fun_prop)).aestronglyMeasurable
  · unfold testWeight
    rw [← mul_assoc, norm_mul, Real.norm_of_nonneg (periodKernel_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (periodKernel_le_one _)

theorem testIntegral_lower (h : frozenBound) :
    (26 : ℝ) / (10 ^ (16 : ℕ)) ≤
      ∫ u in Ioi (0 : ℝ), discrepancy u * testWeight u := by
  obtain ⟨hTailInt, hTail⟩ := tail_integral_bound
  have hcompare : ∀ u ∈ Ioi (0 : ℝ), gain u - tailEnvelope u ≤ discrepancy u * testWeight u := by
    intro u hu
    have hT := tail_nonneg u
    have hW : 0 ≤ testWeight u := mul_nonneg (Real.exp_pos _).le (periodKernel_nonneg _)
    by_cases hC : u ∈ Icc (225 / 8 : ℝ) (227 / 8)
    · have hGap := positive_on_center h hC.1 hC.2
      have hv : |u - 113 / 4| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hC.1], by linarith [hC.2]⟩
      have hk := periodKernel_center (u - 113 / 4) hv
      have hb := center_weight_lower hC.2
      have hM := mul_le_mul hb hk (by norm_num : (0 : ℝ) ≤ 8 / 25) (Real.exp_pos _).le
      have hL := mul_le_mul hGap hM (by positivity : (0 : ℝ) ≤ 1 / 1500000 ^ (3 : ℕ) * (8 / 25))
        (show 0 ≤ discrepancy u from (by norm_num : (0 : ℝ) ≤ 130000).trans hGap)
      rw [gain, indicator_of_mem hC]
      change centerHeight - tailEnvelope u ≤ discrepancy u * testWeight u
      unfold centerHeight
      refine (sub_le_self _ hT).trans ?_
      simpa only [discrepancy, testWeight, show
        (130000 : ℝ) * (1 / 1500000 ^ (3 : ℕ) * (8 / 25)) = 41600 / 1500000 ^ (3 : ℕ) by ring] using hL
    · rw [gain, indicator_of_notMem hC, zero_sub]
      by_cases hO : u ∈ Icc (553 / 20 : ℝ) (577 / 20)
      · exact (neg_nonpos.mpr hT).trans (mul_nonneg (nonneg_on_window h hO.1 hO.2) hW)
      · have hr := outside_tail_bound hu hO
        refine (neg_le_neg hr).trans ?_
        have hx := mul_le_mul_of_nonneg_right (Chebyshev.psi_nonneg (Real.exp u)) hW
        have hE : Real.exp u * testWeight u = decay u * periodKernel (u - 113 / 4) := by
          unfold testWeight decay
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
        unfold discrepancy
        rw [← hE, sub_mul]
        linarith only [hx]
  have hh := setIntegral_mono_on (gain_integrable.integrableOn.sub hTailInt) testIntegrable
    measurableSet_Ioi hcompare
  change (∫ u in Ioi (0 : ℝ), gain u - tailEnvelope u) ≤ _ at hh
  rw [integral_sub gain_integrable.integrableOn hTailInt] at hh
  linarith only [hh, gain_integral, hTail]

end GoldbachChebyshevEndpoint

open Finset Polynomial

namespace GoldbachChebyshevEndpoint

noncomputable def kernelPolynomial : ℕ[X] :=
  (∑ j ∈ range 84, (X : ℕ[X]) ^ j) ^ (24 : ℕ)

def radix : ℕ := 2 ^ 160

def packedKernel : ℕ := (∑ j ∈ range 84, radix ^ j) ^ (24 : ℕ)

def kernelCoefficient (j : ℕ) : ℕ := Nat.mod (Nat.shiftRight packedKernel (160 * j)) radix

private theorem kernelDegree : kernelPolynomial.natDegree < 1993 := by
  unfold kernelPolynomial
  have hS : (∑ j ∈ range 84, (X : ℕ[X]) ^ j).natDegree ≤ 83 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_X_pow]
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  exact (natDegree_pow_le_of_le 24 hS).trans_lt (by decide)

private theorem kernelCoeffSum :
    (∑ j ∈ range 1993, kernelPolynomial.coeff j) = 84 ^ (24 : ℕ) := by
  have h := kernelPolynomial.eval_eq_sum_range' kernelDegree (1 : ℕ)
  simpa only [kernelPolynomial, eval_pow, eval_finsetSum, eval_X, one_pow, sum_const,
    card_range, nsmul_eq_mul, mul_one, Nat.cast_id] using h.symm

private theorem kernelCoeff_lt (j : ℕ) : kernelPolynomial.coeff j < radix := by
  by_cases hj : j < 1993
  · calc
      _ ≤ ∑ k ∈ range 1993, kernelPolynomial.coeff k :=
        single_le_sum (fun k _ => Nat.zero_le _) (mem_range.mpr hj)
      _ = 84 ^ (24 : ℕ) := kernelCoeffSum
      _ < radix := by decide +kernel
  · rw [coeff_eq_zero_of_natDegree_lt (kernelDegree.trans_le (by omega))]
    decide +kernel

private theorem ofDigits_range_map_eq_sum (b : ℕ) (a : ℕ → ℕ) (N : ℕ) :
    Nat.ofDigits b ((List.range N).map a) = ∑ j ∈ range N, a j * b ^ j := by
  induction N generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits, ih, sum_range_succ']
    simp only [Function.comp_apply, pow_zero, mul_one]
    rw [mul_sum]
    have h : (∑ j ∈ range n, b * (a (j + 1) * b ^ j)) =
        ∑ j ∈ range n, a (j + 1) * b ^ (j + 1) :=
      sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [h, add_comm]
    rfl

theorem kernelCoefficient_eq_coeff {j : ℕ} (hj : j < 1993) :
    kernelCoefficient j = kernelPolynomial.coeff j := by
  let coeffs := (List.range 1993).map fun k => kernelPolynomial.coeff k
  have hEval : Nat.ofDigits radix coeffs = packedKernel := by
    rw [show coeffs = _ from rfl, ofDigits_range_map_eq_sum,
      ← Polynomial.eval_eq_sum_range' kernelDegree]
    simp [kernelPolynomial, packedKernel]
  have hDigits := (Nat.setInvOn_digitsAppend_ofDigits (by decide +kernel : 1 < radix) 1993).1
    (show coeffs.length = 1993 ∧ ∀ x ∈ coeffs, x < radix from
      ⟨by simp [coeffs], by
        intro x hx
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
        exact kernelCoeff_lt k⟩)
  rw [hEval] at hDigits
  have hz := congrArg (fun L : List ℕ => L.getD j 0) hDigits
  have hL : (Nat.digitsAppend radix 1993 packedKernel).getD j 0 =
      (Nat.digits radix packedKernel).getD j 0 := by
    unfold Nat.digitsAppend
    by_cases hj' : j < (Nat.digits radix packedKernel).length
    · rw [List.getD_append _ _ _ _ hj']
    · have hj'' : (Nat.digits radix packedKernel).length ≤ j := Nat.le_of_not_lt hj'
      rw [List.getD_append_right _ _ _ j hj'']
      unfold List.getD
      rw [List.getElem?_eq_none hj'', List.getElem?_getD_replicate_default_eq]
      rfl
  have hR : coeffs.getD j 0 = kernelPolynomial.coeff j := by
    simp [coeffs, hj]
  rw [hL, hR, Nat.getD_digits packedKernel j (by decide +kernel : 2 ≤ radix)] at hz
  change ((packedKernel >>> (160 * j)) % radix) = _
  rw [Nat.shiftRight_eq_div_pow]
  simpa only [radix, ← pow_mul] using hz

theorem kernel_eval (z : ℂ) :
    (∑ j ∈ range 1993, (kernelCoefficient j : ℂ) * z ^ j) =
      (∑ j ∈ range 84, z ^ j) ^ (24 : ℕ) := by
  have h := Polynomial.eval₂_eq_sum_range' (Nat.castRingHom ℂ) kernelDegree z
  change Polynomial.eval₂ (Nat.castRingHom ℂ) z kernelPolynomial =
    ∑ j ∈ range 1993, (kernelPolynomial.coeff j : ℂ) * z ^ j at h
  have hEq : (∑ j ∈ range 1993, (kernelCoefficient j : ℂ) * z ^ j) =
      ∑ j ∈ range 1993, (kernelPolynomial.coeff j : ℂ) * z ^ j := by
    exact sum_congr rfl fun j hj => by rw [kernelCoefficient_eq_coeff (mem_range.mp hj)]
  rw [hEq, ← h]
  unfold kernelPolynomial
  rw [eval₂_pow, eval₂_finsetSum]
  simp

def symmetricCoefficient (j : ℕ) : ℕ :=
  if j = 0 then kernelCoefficient 996
  else kernelCoefficient (996 + j) + kernelCoefficient (996 - j)

end GoldbachChebyshevEndpoint

open BigOperators
open Finset MeasureTheory

namespace GoldbachChebyshevEndpoint

set_option maxRecDepth 4000 in
private theorem kernel_expansion (v : ℝ) :
    (periodKernel v : ℂ) =
      ∑ k ∈ range 1993, ((kernelCoefficient k : ℂ) / 84 ^ (24 : ℕ)) *
        Complex.exp (Complex.I * ((((k : ℝ) - 996) * (v / 10)) : ℂ)) := by
  let z := carrier v
  let A := ∑ j ∈ range 84, z ^ j
  have hz : ‖z‖ = 1 := carrier_norm v
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
  have hzStar : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hA : (starRingEnd ℂ) A * z ^ (83 : ℕ) = A := by
    calc
      _ = ∑ j ∈ range 84, (starRingEnd ℂ) (z ^ j) * z ^ (83 : ℕ) := by
        dsimp [A]
        rw [map_sum, sum_mul]
      _ = ∑ j ∈ range 84, z ^ (84 - 1 - j) := by
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        rw [map_pow, show (83 : ℕ) = j + (84 - 1 - j) by omega, pow_add,
          ← mul_assoc, ← mul_pow, hzStar, one_pow, one_mul]
      _ = A := by simpa only [A] using sum_range_reflect (fun j : ℕ => z ^ j) 84
  have hMain : (↑(‖A‖ ^ (24 : ℕ)) : ℂ) * z ^ (996 : ℕ) = A ^ (24 : ℕ) := by
    calc
      _ = ((↑(‖A‖ ^ (2 : ℕ)) : ℂ) * z ^ (83 : ℕ)) ^ (12 : ℕ) := by
        rw [mul_pow, ← Complex.ofReal_pow, ← pow_mul, ← pow_mul]
      _ = (A * A) ^ (12 : ℕ) := by rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_assoc, hA]
      _ = _ := by rw [← pow_two, ← pow_mul]
  have hTerm (k : ℕ) :
      Complex.exp (Complex.I * ((((k : ℝ) - 996) * (v / 10)) : ℂ)) =
        z ^ k / z ^ (996 : ℕ) := by
    rw [show z ^ k = Complex.exp (Complex.I * (((k : ℝ) * (v / 10)) : ℂ)) from carrier_pow v k,
      show z ^ (996 : ℕ) = Complex.exp (Complex.I * (((996 : ℝ) * (v / 10)) : ℂ)) by
        simpa only [Nat.cast_ofNat] using carrier_pow v 996, ← Complex.exp_sub]
    apply congrArg Complex.exp
    push_cast
    ring
  simp_rw [hTerm]
  have hSum : (∑ k ∈ range 1993, ((kernelCoefficient k : ℂ) / 84 ^ (24 : ℕ)) *
      (z ^ k / z ^ (996 : ℕ))) =
      (∑ k ∈ range 1993, (kernelCoefficient k : ℂ) * z ^ k) /
        (84 ^ (24 : ℕ) * z ^ (996 : ℕ)) := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [hSum, kernel_eval, ← show A = ∑ j ∈ range 84, z ^ j from rfl]
  unfold periodKernel periodAverage
  change (↑(‖A / (84 : ℂ)‖ ^ (24 : ℕ)) : ℂ) =
    A ^ (24 : ℕ) / (84 ^ (24 : ℕ) * z ^ (996 : ℕ))
  rw [norm_div, show ‖(84 : ℂ)‖ = (84 : ℝ) by norm_num, div_pow, Complex.ofReal_div,
    Complex.ofReal_pow]
  rw [← hMain]
  field_simp [hz0]
  push_cast
  ring

noncomputable def samplePoint (j : ℝ) : ℂ := 3 / 2 - Complex.I * (j / 10 : ℝ)

noncomputable def samplePhase (j : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((j * (113 / 4) / 10 : ℝ) : ℂ)))

noncomputable def sampleTerm (j : ℝ) : ℝ := (samplePhase j * spectral (samplePoint j)).re

theorem samplePoint_re (j : ℝ) : (samplePoint j).re = 3 / 2 := by simp [samplePoint, Complex.mul_re]

theorem samplePoint_im (j : ℝ) : (samplePoint j).im = -j / 10 := by
  simp [samplePoint, Complex.mul_im]
  ring

private theorem spectral_conj_on_right (s : ℂ) (hs : 1 < s.re) :
    spectral ((starRingEnd ℂ) s) = (starRingEnd ℂ) (spectral s) := by
  rw [← mellin_discrepancy s hs, ← mellin_discrepancy ((starRingEnd ℂ) s) (by simpa using hs)]
  rw [← integral_conj]
  simp_rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]

private theorem sampleTerm_even (j : ℝ) : sampleTerm (-j) = sampleTerm j := by
  have hs : samplePoint (-j) = (starRingEnd ℂ) (samplePoint j) := by
    unfold samplePoint
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hP : samplePhase (-j) = (starRingEnd ℂ) (samplePhase j) := by
    unfold samplePhase
    rw [← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    have hQ : (-j : ℝ) * (113 / 4) / 10 = -(j * (113 / 4) / 10) := by ring
    rw [hQ, Complex.ofReal_neg]
    ring_nf
  unfold sampleTerm
  rw [hs, hP, spectral_conj_on_right _ (by rw [samplePoint_re]; norm_num), ← map_mul]
  rfl

private theorem phase_integrand (j u : ℝ) :
    (Real.exp (-(3 / 2 : ℝ) * u) : ℂ) *
      Complex.exp (Complex.I * ((j * ((u - 113 / 4) / 10) : ℝ) : ℂ)) =
    samplePhase j * Complex.exp (-samplePoint j * (u : ℂ)) := by
  unfold samplePhase samplePoint
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

noncomputable def finiteTransform : ℝ :=
  ∑ j ∈ range 997, ((symmetricCoefficient j : ℝ) / (84 : ℝ) ^ (24 : ℕ)) *
    sampleTerm (j : ℝ)

private theorem fold_centered_sum (C : ℕ → ℝ) (F : ℝ → ℝ) (hF : ∀ t, F (-t) = F t) :
    (∑ k ∈ range 1993, C k * F ((k : ℝ) - 996)) =
    ∑ j ∈ range 997, (if j = 0 then C 996 else C (996 + j) + C (996 - j)) * F (j : ℝ) := by
  rw [show (1993 : ℕ) = 996 + 997 by decide, sum_range_add]
  have hNeg : (∑ k ∈ range 996, C k * F ((k : ℝ) - 996)) =
      ∑ j ∈ range 997, (if j = 0 then 0 else C (996 - j) * F (j : ℝ)) := by
    calc
      _ = ∑ j ∈ range 996, C (996 - 1 - j) * F (((996 - 1 - j : ℕ) : ℝ) - 996) :=
        (sum_range_reflect (fun k : ℕ => C k * F ((k : ℝ) - 996)) 996).symm
      _ = ∑ j ∈ range 996, C (996 - (j + 1)) * F (((j + 1 : ℕ) : ℝ)) := by
        refine sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [show 996 - (j + 1) = 996 - 1 - j by omega]
        have hArg : (((996 - 1 - j : ℕ) : ℝ) - 996) = -((j + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : j ≤ 996 - 1)]
          push_cast
          norm_num
          <;> ring
        rw [hArg, hF]
      _ = _ := by
        rw [sum_range_succ' (f := fun j : ℕ => if j = 0 then 0 else C (996 - j) * F (j : ℝ))]
        simp only [Nat.succ_ne_zero, ite_false, ite_true, add_zero]
  rw [hNeg, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hArg : (((996 + j : ℕ) : ℝ) - 996) = (j : ℝ) := by push_cast; ring
  rw [hArg]
  by_cases hj : j = 0
  · subst j
    simp only [ite_true, Nat.add_zero, zero_add]
  · simp only [ite_eq_right hj]
    ring

set_option maxRecDepth 6000 in
theorem testIntegral_eq_finiteTransform :
    (∫ u in Set.Ioi (0 : ℝ), discrepancy u * testWeight u) = finiteTransform := by
  let f (k : ℕ) (u : ℝ) : ℂ :=
    ((kernelCoefficient k : ℂ) / (84 : ℂ) ^ (24 : ℕ) * samplePhase ((k : ℝ) - 996)) *
      ((discrepancy u : ℂ) * Complex.exp (-samplePoint ((k : ℝ) - 996) * (u : ℂ)))
  have hF (k : ℕ) : IntegrableOn (f k) (Set.Ioi (0 : ℝ)) :=
    (integrable_discrepancy_weight (samplePoint ((k : ℝ) - 996))
      (by rw [samplePoint_re]; norm_num)).const_mul _
  have hId (u : ℝ) :
      (↑(discrepancy u * testWeight u) : ℂ) = ∑ k ∈ range 1993, f k u := by
    unfold testWeight
    rw [Complex.ofReal_mul, Complex.ofReal_mul, kernel_expansion, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold f
    have hp := phase_integrand ((k : ℝ) - 996) u
    calc
      _ = ((kernelCoefficient k : ℂ) / 84 ^ (24 : ℕ) * (discrepancy u : ℂ)) *
          ((Real.exp (-(3 / 2 : ℝ) * u) : ℂ) *
            Complex.exp (Complex.I * ((((k : ℝ) - 996) * ((u - 113 / 4) / 10)) : ℂ))) := by
        push_cast
        ring
      _ = _ := by
        push_cast at hp ⊢
        rw [hp]
        ring
  have hEval : (↑(∫ u in Set.Ioi (0 : ℝ), discrepancy u * testWeight u) : ℂ) =
      ∑ k ∈ range 1993,
        ((kernelCoefficient k : ℂ) / (84 : ℂ) ^ (24 : ℕ) * samplePhase ((k : ℝ) - 996)) *
          spectral (samplePoint ((k : ℝ) - 996)) := by
    rw [← integral_complex_ofReal]
    simp_rw [hId]
    rw [integral_finsetSum _ (fun k _ => hF k)]
    refine sum_congr rfl fun k _ => ?_
    unfold f
    rw [integral_const_mul, mellin_discrepancy _ (by rw [samplePoint_re]; norm_num)]
  have hRe := congrArg Complex.re hEval
  simp only [Complex.ofReal_re, Complex.re_sum, mul_assoc] at hRe
  have hCoeff (k : ℕ) :
      (((kernelCoefficient k : ℂ) / (84 : ℂ) ^ (24 : ℕ)) *
        (samplePhase ((k : ℝ) - 996) * spectral (samplePoint ((k : ℝ) - 996)))).re =
      ((kernelCoefficient k : ℝ) / (84 : ℝ) ^ (24 : ℕ)) * sampleTerm ((k : ℝ) - 996) := by
    unfold sampleTerm
    let r : ℝ := (kernelCoefficient k : ℝ) / (84 : ℝ) ^ (24 : ℕ)
    have hr : ((kernelCoefficient k : ℂ) / (84 : ℂ) ^ (24 : ℕ)) = (r : ℂ) := by
      unfold r
      push_cast
      rfl
    rw [hr]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  simp_rw [hCoeff] at hRe
  rw [hRe, fold_centered_sum _ _ sampleTerm_even, finiteTransform]
  refine sum_congr rfl fun j _ => ?_
  unfold symmetricCoefficient
  split_ifs with hj
  · rfl
  · push_cast
    ring

end GoldbachChebyshevEndpoint

open Complex Finset Set

namespace GoldbachChebyshevEndpoint.Accelerated

noncomputable def powerDiff (s : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun u => (u : ℂ) ^ (-s)
  | k + 1 => fun u => powerDiff s k u - powerDiff s k (u + 1)

theorem hasDerivAt_powerDiff (s : ℂ) (hs : 0 < s.re) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (powerDiff s k) (-s * powerDiff (s + 1) k u) u := by
  induction k generalizing u with
  | zero =>
    change HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-(s + 1))) u
    have hn : s ≠ 0 := fun h => by simp [h] at hs
    simpa only [neg_add_rev, add_comm, sub_eq_add_neg] using
      (hasDerivAt_ofReal_cpow_const hu.ne' (neg_ne_zero.mpr hn))
  | succ k hk =>
    have ha := hk hu
    have hb := (hk (u := u + 1) (by positivity)).scomp u ((hasDerivAt_id u).add_const 1)
    have h := ha.sub hb
    simpa only [powerDiff, id_eq, one_smul, Pi.sub_def, Function.comp_def, ← mul_sub] using h

theorem norm_powerDiff_le (s : ℂ) (hs : 0 < s.re) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hFactors : ∀ j : ℕ, j < k → ‖s + j‖ ≤ C) {u : ℝ} (hu : 0 < u) :
    ‖powerDiff s k u‖ ≤ C ^ k * u ^ (-s.re - (k : ℝ)) := by
  induction k generalizing s u with
  | zero => simp [powerDiff, norm_cpow_eq_rpow_re_of_pos hu]
  | succ k ih =>
    have hs' : 0 < (s + 1).re := by simp; linarith
    have hNext (j : ℕ) (hj : j < k) : ‖s + 1 + (j : ℂ)‖ ≤ C := by
      have hh := hFactors (j + 1) (by omega)
      convert hh using 2
      push_cast
      ring
    have hn : ‖s‖ ≤ C := by simpa using hFactors 0 (by omega)
    have hb (t : ℝ) (ht : t ∈ Icc u (u + 1)) :
        ‖-s * powerDiff (s + 1) k t‖ ≤ C ^ (k + 1) * u ^ (-s.re - ((k + 1 : ℕ) : ℝ)) := by
      rw [norm_mul, norm_neg]
      have htpos : 0 < t := hu.trans_le ht.1
      have htN := ih (s + 1) hs' hNext htpos
      have hx : t ^ (-(s + 1).re - (k : ℝ)) ≤
          u ^ (-s.re - ((k + 1 : ℕ) : ℝ)) := by
        rw [show -(s + 1).re - (k : ℝ) = -s.re - ((k + 1 : ℕ) : ℝ) by simp; ring]
        apply Real.rpow_le_rpow_of_nonpos hu ht.1
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        push_cast
        linarith
      calc
        _ ≤ C * (C ^ k * t ^ (-(s + 1).re - (k : ℝ))) :=
          mul_le_mul hn htN (norm_nonneg _) hC
        _ ≤ C * (C ^ k * u ^ (-s.re - ((k + 1 : ℕ) : ℝ))) := by
          gcongr
        _ = _ := by rw [pow_succ]; ring
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Icc u (u + 1)) =>
        (hasDerivAt_powerDiff s hs k (hu.trans_le ht.1)).hasDerivWithinAt)
      hb (convex_Icc u (u + 1))
      (left_mem_Icc.mpr (by linarith : u ≤ u + 1))
      (right_mem_Icc.mpr (by linarith : u ≤ u + 1))
    simpa only [powerDiff, norm_sub_rev (powerDiff s k u), add_sub_cancel_left,
      norm_one, mul_one] using hm

noncomputable def alternatingTail (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑' j : ℕ, (-1 : ℂ) ^ j * f (N + j)

def diff (f : ℕ → ℂ) (n : ℕ) : ℂ := f n - f (n + 1)

theorem summable_signed_shift (f : ℕ → ℂ) (hf : Summable f) (N : ℕ) :
    Summable (fun j : ℕ => (-1 : ℂ) ^ j * f (N + j)) := by
  apply Summable.of_norm
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Nat.add_comm N]
  exact ((summable_nat_add_iff N).mpr hf).norm

theorem summable_diff (f : ℕ → ℂ) (hf : Summable f) : Summable (diff f) :=
  hf.sub ((summable_nat_add_iff 1).mpr hf)

theorem summable_iterate_diff (f : ℕ → ℂ) (hf : Summable f) (k : ℕ) :
    Summable ((diff^[k]) f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact summable_diff _ ih

theorem alternatingTail_half (f : ℕ → ℂ) (hf : Summable f) (N : ℕ) :
    alternatingTail f N = f N / 2 + alternatingTail (diff f) N / 2 := by
  have hA := summable_signed_shift f hf N
  have hB := summable_signed_shift f hf (N + 1)
  have hshift := hA.sum_add_tsum_nat_add 1
  have hshift' : f N - alternatingTail f (N + 1) = alternatingTail f N := by
    rw [alternatingTail, alternatingTail]
    convert hshift using 1
    simp only [sum_range_one, pow_zero, Nat.add_zero, one_mul]
    have hx (j : ℕ) :
        (-1 : ℂ) ^ (j + 1) * f (N + (j + 1)) =
          -((-1 : ℂ) ^ j * f (N + 1 + j)) := by
      rw [pow_succ, show N + (j + 1) = N + 1 + j by omega]
      ring
    simp_rw [hx, tsum_neg]
    ring
  have hD : alternatingTail (diff f) N = alternatingTail f N - alternatingTail f (N + 1) := by
    unfold alternatingTail
    simp_rw [diff, mul_sub, show ∀ j : ℕ, N + j + 1 = N + 1 + j by omega]
    exact hA.tsum_sub hB
  rw [hD, ← hshift']
  ring

theorem alternatingTail_accel (f : ℕ → ℂ) (hf : Summable f) (N M : ℕ) :
    alternatingTail f N =
      (∑ k ∈ range M, (diff^[k]) f N / (2 : ℂ) ^ (k + 1)) +
        alternatingTail ((diff^[M]) f) N / (2 : ℂ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hs := summable_iterate_diff f hf M
    rw [ih, sum_range_succ, alternatingTail_half _ hs, Function.iterate_succ_apply']
    simp only [pow_succ]
    ring

noncomputable def natPower (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

theorem summable_natPower (s : ℂ) (hs : 1 < s.re) : Summable (natPower s) := by
  change Summable (fun n : ℕ => (n : ℂ) ^ (-s))
  simpa only [natPower, cpow_neg, one_div] using summable_one_div_nat_cpow.mpr hs

theorem powerDiff_nat (s : ℂ) (k n : ℕ) :
    (diff^[k]) (natPower s) n = powerDiff s k n := by
  induction k generalizing n with
  | zero => simp [powerDiff, natPower]
  | succ k ih =>
    rw [Function.iterate_succ_apply', diff, ih, ih, Nat.cast_add, Nat.cast_one]
    rfl

private theorem decreasing_power_tail :
    (∑' j : ℕ, ((128 + j : ℕ) : ℝ) ^ (-61 : ℝ)) ≤ (128 : ℝ) ^ (-60 : ℝ) := by
  let f : ℝ → ℝ := fun x => x ^ (-61 : ℝ)
  have hm : AntitoneOn f (Ici (128 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (show 0 < a from lt_of_lt_of_le (by norm_num) ha)
      hab (by norm_num)
  have hi : MeasureTheory.IntegrableOn f (Ioi (128 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hn (x : ℝ) (hx : x ∈ Ioi (128 : ℝ)) : 0 ≤ f x :=
    Real.rpow_nonneg (by have : (128 : ℝ) < x := hx; linarith) _
  have hRest := hm.tsum_comp_add_le_integral 128 hi hn
  have hS : Summable (fun j : ℕ => f ((128 + j : ℕ) : ℝ)) := by
    have hf : Summable (fun j : ℕ => f (j : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
    simpa only [Nat.add_comm 128] using (summable_nat_add_iff 128).mpr hf
  have hSplit := hS.tsum_eq_zero_add
  change (∑' j : ℕ, f ((128 + j : ℕ) : ℝ)) ≤ _
  rw [hSplit]
  rw [show (fun j : ℕ => f ((128 + (j + 1) : ℕ) : ℝ)) =
      fun j : ℕ => f ((j + 128 + 1 : ℕ) : ℝ) by
    ext j; rw [← Nat.add_assoc, Nat.add_comm 128 j]]
  have he : (∫ x in Ioi (128 : ℝ), f x) = (128 : ℝ) ^ (-60 : ℝ) / 60 := by
    unfold f
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-61 : ℝ) < -1) (by norm_num : (0 : ℝ) < 128)]
    norm_num1
  change (∑' j : ℕ, f ((j + 128 + 1 : ℕ) : ℝ)) ≤ ∫ x in Ioi (128 : ℝ), f x at hRest
  rw [he] at hRest
  simp only [Nat.add_zero, Nat.cast_ofNat]
  refine add_le_add_right hRest _ |>.trans ?_
  unfold f
  rw [show (-61 : ℝ) = -60 - 1 by norm_num,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 128), Real.rpow_one]
  linarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 128) (-60 : ℝ)]

theorem remainder_of_diff (s : ℂ) (hs : 1 < s.re)
    (hFactors : ∀ j : ℕ, j < 60 → ‖s + j‖ ≤ (118 : ℝ)) :
    ‖alternatingTail ((diff^[60]) (natPower s)) 128‖ ≤ (118 / 128 : ℝ) ^ (60 : ℕ) := by
  have hm : Summable (fun j : ℕ => ((128 + j : ℕ) : ℝ) ^ (-61 : ℝ)) := by
    have h : Summable (fun j : ℕ => (j : ℝ) ^ (-61 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa only [Nat.add_comm 128] using (summable_nat_add_iff 128).mpr h
  have hnorm (j : ℕ) : ‖(-1 : ℂ) ^ j * (diff^[60]) (natPower s) (128 + j)‖ ≤
      (118 : ℝ) ^ (60 : ℕ) * ((128 + j : ℕ) : ℝ) ^ (-61 : ℝ) := by
    have hx : (0 : ℝ) < ((128 + j : ℕ) : ℝ) := by positivity
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, powerDiff_nat]
    refine (norm_powerDiff_le s (by linarith) 60 118 (by norm_num) hFactors hx).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by norm_num; linarith)
  refine (norm_tsum_le_tsum_norm ((hm.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm)).trans ?_
  refine (((hm.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm).tsum_le_tsum
    hnorm (hm.mul_left _)).trans ?_
  rw [tsum_mul_left, div_pow]
  have hTail := decreasing_power_tail
  rw [show (-60 : ℝ) = -(60 : ℕ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 128),
    Real.rpow_natCast] at hTail
  exact (mul_le_mul_of_nonneg_left hTail (by positivity)).trans_eq (by rw [div_eq_mul_inv])

noncomputable def etaDenominator (s : ℂ) : ℂ := 1 - 2 * natPower s 2

theorem eta_eq (s : ℂ) (hs : 1 < s.re) :
    alternatingTail (natPower s) 1 = etaDenominator s * riemannZeta s := by
  let f : ℕ → ℂ := fun n => natPower s (n + 1)
  let g : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * f n
  have hf : Summable f := (summable_nat_add_iff 1).mpr (summable_natPower s hs)
  have hfg : (∑' n : ℕ, f n) = riemannZeta s := by
    unfold f
    simp_rw [natPower, cpow_neg, ← one_div, Nat.cast_add, Nat.cast_one]
    exact (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  have hfe : Summable (fun j : ℕ => f (2 * j)) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hfo : Summable (fun j : ℕ => f (2 * j + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hEg : ∀ j : ℕ, g (2 * j) = f (2 * j) := by
    intro j
    simp only [g, even_two, Even.mul_right, Even.neg_pow, one_pow, one_mul]
  have hOg : ∀ j : ℕ, g (2 * j + 1) = -f (2 * j + 1) := by
    intro j
    simp only [g, pow_add, even_two, Even.mul_right, Even.neg_pow, one_pow, pow_one, one_mul,
      neg_mul, one_mul]
  have hT : (∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)) = riemannZeta s := by
    exact (hfe.hasSum.even_add_odd hfo.hasSum).tsum_eq.symm.trans hfg
  have hg : (∑' j : ℕ, g j) =
      (∑' j : ℕ, f (2 * j)) - (∑' j : ℕ, f (2 * j + 1)) := by
    have he : HasSum (fun j : ℕ => g (2 * j)) (∑' j : ℕ, f (2 * j)) := by
      simpa only [hEg] using hfe.hasSum
    have ho : HasSum (fun j : ℕ => g (2 * j + 1)) (-(∑' j : ℕ, f (2 * j + 1))) := by
      simpa only [hOg] using hfo.hasSum.neg
    exact (he.even_add_odd ho).tsum_eq.trans (sub_eq_add_neg _ _).symm
  have hPair : (∑' j : ℕ, f (2 * j + 1)) = natPower s 2 * riemannZeta s := by
    have hh (j : ℕ) : f (2 * j + 1) = natPower s 2 * f j := by
      simp only [f, natPower]
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, Nat.cast_mul, natCast_mul_natCast_cpow]
    simp_rw [hh, tsum_mul_left, hfg]
  have hA : alternatingTail (natPower s) 1 = ∑' j : ℕ, g j := by
    unfold alternatingTail g f
    simp only [Nat.add_comm 1]
  rw [hA, hg, etaDenominator]
  rw [hPair] at hT ⊢
  linear_combination hT

noncomputable def etaApprox (s : ℂ) : ℂ :=
  (∑ j ∈ range 127, (-1 : ℂ) ^ j * natPower s (j + 1)) -
    ∑ k ∈ range 60, (diff^[k]) (natPower s) 128 / (2 : ℂ) ^ (k + 1)

theorem etaApprox_error_eq (s : ℂ) (hs : 1 < s.re) :
    alternatingTail (natPower s) 1 - etaApprox s =
      -alternatingTail ((diff^[60]) (natPower s)) 128 / (2 : ℂ) ^ (60 : ℕ) := by
  let f : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * natPower s (n + 1)
  have hf : Summable f := ((summable_nat_add_iff 1).mpr (summable_natPower s hs)).alternating
  have hA : alternatingTail (natPower s) 1 = ∑' j : ℕ, f j := by
    unfold alternatingTail f
    simp only [Nat.add_comm 1]
  have hB :
      (∑' j : ℕ, f (j + 127)) = -alternatingTail (natPower s) 128 := by
    rw [alternatingTail, ← tsum_neg]
    apply tsum_congr
    intro j
    unfold f
    rw [pow_add, show (-1 : ℂ) ^ (127 : ℕ) = -1 by norm_num,
      show j + 127 + 1 = 128 + j by omega]
    ring
  rw [hA, ← hf.sum_add_tsum_nat_add 127, hB,
    alternatingTail_accel _ (summable_natPower s hs) 128 60, etaApprox]
  dsimp [f]
  ring

noncomputable def zetaApprox (s : ℂ) : ℂ := etaApprox s / etaDenominator s

theorem etaDenominator_norm_ge (s : ℂ) (hs : (5 / 4 : ℝ) ≤ s.re) :
    (1 / 10 : ℝ) ≤ ‖etaDenominator s‖ := by
  have hp : ‖2 * natPower s 2‖ ≤ (9 / 10 : ℝ) := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hc : ‖natPower s 2‖ = (2 : ℝ) ^ (-s.re) := by
      unfold natPower
      rw [← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re]
      norm_cast
    rw [hc]
    have hR : (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hs)
    refine (mul_le_mul_of_nonneg_left hR (by norm_num)).trans ?_
    have ht : (2 : ℝ) * (2 : ℝ) ^ (-(5 / 4 : ℝ)) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [ht]
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show (4 : ℕ) ≠ 0 by decide)).mp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg_one]
  have h := norm_sub_norm_le (1 : ℂ) (2 * natPower s 2)
  rw [norm_one] at h
  unfold etaDenominator
  linarith only [hp, h]

theorem zetaApprox_error (s : ℂ) (hmin : (5 / 4 : ℝ) ≤ s.re) (hmax : s.re ≤ 7 / 4)
    (hIm : |s.im| ≤ 100) :
    ‖riemannZeta s - zetaApprox s‖ ≤ (2 : ℝ) / (10 ^ (19 : ℕ)) := by
  have hs : 1 < s.re := by linarith
  have hDen := etaDenominator_norm_ge s hmin
  have hD0 : etaDenominator s ≠ 0 := fun he => by rw [he, norm_zero] at hDen; linarith
  have hFactors (j : ℕ) (hj : j < 60) : ‖s + (j : ℂ)‖ ≤ (118 : ℝ) := by
    have hj' : (j : ℝ) ≤ 59 := by exact_mod_cast (by omega : j ≤ 59)
    have hReal0 : 0 ≤ (s + (j : ℂ)).re := by
      simp only [add_re, natCast_re]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hReal : (s + (j : ℂ)).re ≤ 243 / 4 := by
      simp only [add_re, natCast_re]
      linarith
    have hImag : |(s + (j : ℂ)).im| ≤ 100 := by
      simpa only [add_im, natCast_im, add_zero] using hIm
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hR2 := pow_le_pow_left₀ hReal0 hReal 2
    have hI2 := pow_le_pow_left₀ (abs_nonneg _) hImag 2
    rw [sq_abs] at hI2
    nlinarith only [hR2, hI2]
  have hr := remainder_of_diff s hs hFactors
  have hE := etaApprox_error_eq s hs
  rw [eta_eq s hs] at hE
  have hDiff : riemannZeta s - zetaApprox s =
      (etaDenominator s * riemannZeta s - etaApprox s) / etaDenominator s := by
    unfold zetaApprox
    field_simp [hD0]
  rw [hDiff, hE, norm_div, norm_div, norm_neg, norm_pow,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have hh :
      ((118 / 128 : ℝ) ^ (60 : ℕ) / (2 : ℝ) ^ (60 : ℕ)) / (1 / 10 : ℝ) ≤
        (2 : ℝ) / (10 ^ (19 : ℕ)) := by
    norm_num
  exact (div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hr (by positivity))
    (by norm_num) hDen).trans hh

private theorem diff_eq_smul (f : ℕ → ℂ) :
    diff f = (-1 : ℂ) • fwdDiff (1 : ℕ) f := by
  ext n
  simp only [diff, fwdDiff, Pi.smul_apply, smul_eq_mul]
  ring

private theorem diff_iter_eq_smul (f : ℕ → ℂ) (k : ℕ) :
    (diff^[k]) f = ((-1 : ℂ) ^ k) • ((fwdDiff (1 : ℕ))^[k]) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, diff_eq_smul, fwdDiff_iter_const_smul, smul_smul,
      pow_succ, ← Function.iterate_succ_apply]

theorem diff_iter_eq_sum (f : ℕ → ℂ) (k n : ℕ) :
    (diff^[k]) f n = ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (n + j) := by
  rw [diff_iter_eq_smul, Pi.smul_apply, fwdDiff_iter_eq_sum_shift, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hkj : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  rw [zsmul_eq_mul]
  push_cast
  simp only [nsmul_eq_mul, mul_one, Nat.cast_id]
  rw [show (-1 : ℂ) ^ k * (((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) * f (n + j)) =
      ((-1 : ℂ) ^ (k + (k - j))) * (k.choose j : ℂ) * f (n + j) by rw [pow_add]; ring]
  rw [show k + (k - j) = 2 * (k - j) + j by omega, pow_add, pow_mul]
  simp

def coefficientDen : ℤ := 2 ^ 60

def coefficientNum (j : ℕ) : ℤ :=
  if j < 127 then (-1 : ℤ) ^ j * coefficientDen
  else (-1 : ℤ) ^ (j - 127 + 1) *
    ∑ k ∈ range 60, (k.choose (j - 127) : ℤ) * 2 ^ (59 - k)

noncomputable def coefficient (j : ℕ) : ℂ :=
  (coefficientNum j : ℂ) / (coefficientDen : ℂ)

private theorem tail_weighted_swap (f : ℕ → ℂ) :
    (∑ k ∈ range 60, (diff^[k]) f 128 / (2 : ℂ) ^ (k + 1)) =
      ∑ j ∈ range 60, (-1 : ℂ) ^ j *
        (∑ k ∈ range 60, (k.choose j : ℂ) * 2 ^ (59 - k)) / (2 : ℂ) ^ (60 : ℕ) * f (128 + j) := by
  classical
  have hExpand (k : ℕ) (hk : k < 60) :
      (diff^[k]) f 128 / (2 : ℂ) ^ (k + 1) =
        ∑ j ∈ range 60, (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (128 + j) / (2 : ℂ) ^ (k + 1) := by
    rw [diff_iter_eq_sum, sum_div]
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hlt : k < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp [Nat.choose_eq_zero_of_lt hlt]
  calc
    _ = ∑ k ∈ range 60, ∑ j ∈ range 60,
        (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (128 + j) / (2 : ℂ) ^ (k + 1) := by
      exact sum_congr rfl fun k hk => hExpand k (mem_range.mp hk)
    _ = ∑ j ∈ range 60, ∑ k ∈ range 60,
        (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (128 + j) / (2 : ℂ) ^ (k + 1) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, sum_div, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [show (60 : ℕ) = k + 1 + (59 - k) by omega, pow_add]
      have h0 : (2 : ℂ) ^ (59 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h0]
      <;> ring

set_option maxRecDepth 4000 in
theorem etaApprox_eq_sum (s : ℂ) :
    etaApprox s = ∑ j ∈ range 187, coefficient j * natPower s (j + 1) := by
  unfold etaApprox
  rw [tail_weighted_swap, show (187 : ℕ) = 127 + 60 by decide, sum_range_add]
  have hHead :
      (∑ j ∈ range 127, coefficient j * natPower s (j + 1)) =
        ∑ j ∈ range 127, (-1 : ℂ) ^ j * natPower s (j + 1) := by
    refine sum_congr rfl fun j hj => ?_
    unfold coefficient coefficientNum
    rw [ite_eq_left (mem_range.mp hj)]
    push_cast
    rw [mul_div_cancel_right₀]
    norm_num [coefficientDen]
  rw [hHead, sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg (fun t : ℂ => (∑ j ∈ range 127, (-1 : ℂ) ^ j * natPower s (j + 1)) + t)
  refine sum_congr rfl fun j _ => ?_
  unfold coefficient coefficientNum coefficientDen
  rw [if_neg (by omega), show 127 + j - 127 = j by omega,
    show 127 + j + 1 = 128 + j by omega, pow_succ]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_natPower (n : ℕ) (hn : n ≠ 0) (s : ℂ) :
    HasDerivAt (fun z => natPower z n)
      (-Complex.log (n : ℂ) * natPower s n) s := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hh := ((hasDerivAt_id s).neg.const_mul (Complex.log (n : ℂ))).cexp
  change HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z)) (-Complex.log (n : ℂ) * (n : ℂ) ^ (-s)) s
  simp_rw [cpow_def_of_ne_zero h0]
  convert hh using 1
  · ext z
    simp only [Pi.neg_apply, id_eq]
  · simp only [Pi.neg_apply, id_eq, mul_neg, mul_one]
    ring

noncomputable def etaApproxDerivative (s : ℂ) : ℂ :=
  ∑ j ∈ range 187, coefficient j * (-Complex.log (j + 1 : ℕ) * natPower s (j + 1))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 900000 in
theorem hasDerivAt_etaApprox (s : ℂ) : HasDerivAt etaApprox (etaApproxDerivative s) s := by
  rw [show etaApprox = (fun z => ∑ j ∈ range 187, coefficient j * natPower z (j + 1)) from
    funext etaApprox_eq_sum]
  unfold etaApproxDerivative
  have h := HasDerivAt.sum (u := range 187) fun j _ =>
    (hasDerivAt_natPower (j + 1) (by omega) s).const_mul (coefficient j)
  have he :
      (∑ j ∈ range 187, fun z : ℂ => coefficient j * natPower z (j + 1)) =
        (fun z => ∑ j ∈ range 187, coefficient j * natPower z (j + 1)) := by
    funext z
    rw [Finset.sum_apply]
  rwa [← he]

theorem hasDerivAt_denominator (s : ℂ) :
    HasDerivAt etaDenominator (2 * Complex.log 2 * natPower s 2) s := by
  have hn := (hasDerivAt_natPower 2 (by decide) s).const_mul 2
  have hD := (hasDerivAt_const s (1 : ℂ)).sub hn
  change HasDerivAt etaDenominator (0 - 2 * (-Complex.log (2 : ℂ) * natPower s 2)) s at hD
  convert hD using 1
  ring

noncomputable def zetaApproxDerivative (s : ℂ) : ℂ :=
  (etaApproxDerivative s - zetaApprox s * (2 * Complex.log 2 * natPower s 2)) /
    etaDenominator s

theorem hasDerivAt_zetaApprox (s : ℂ) (hs : (5 / 4 : ℝ) ≤ s.re) :
    HasDerivAt zetaApprox (zetaApproxDerivative s) s := by
  have hp := etaDenominator_norm_ge s hs
  have hn : etaDenominator s ≠ 0 := fun h => by rw [h, norm_zero] at hp; linarith
  change HasDerivAt (fun z => etaApprox z / etaDenominator z) (zetaApproxDerivative s) s
  convert (hasDerivAt_etaApprox s).div (hasDerivAt_denominator s) hn using 1
  unfold zetaApproxDerivative zetaApprox
  field_simp [hn]
  <;> ring

theorem zetaApprox_derivative_error (s : ℂ) (hRe : s.re = 3 / 2) (hIm : |s.im| ≤ 399 / 4) :
    ‖deriv riemannZeta s - zetaApproxDerivative s‖ ≤ (8 : ℝ) / (10 ^ (19 : ℕ)) := by
  have hBounds (z : ℂ) (hz : z ∈ Metric.closedBall s (1 / 4 : ℝ)) :
      (5 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 7 / 4 ∧ |z.im| ≤ 100 := by
    have hn : ‖z - s‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using hz
    have hr := abs_re_le_norm (z - s) |>.trans hn
    have hi := abs_im_le_norm (z - s) |>.trans hn
    rw [sub_re] at hr
    rw [sub_im] at hi
    have hp : |z.im| ≤ |z.im - s.im| + |s.im| := by
      convert abs_add_le (z.im - s.im) s.im using 1
      congr 1
      ring
    constructor
    · linarith only [(abs_le.mp hr).1, hRe]
    constructor
    · linarith only [(abs_le.mp hr).2, hRe]
    · linarith only [hp, hi, hIm]
  let f := fun z : ℂ => riemannZeta z - zetaApprox z
  have hF : DifferentiableOn ℂ f (Metric.closedBall s (1 / 4 : ℝ)) := by
    intro z hz
    have hB := hBounds z hz
    have h1 : z ≠ 1 := fun he => by rw [he, one_re] at hB; linarith only [hB.1]
    exact ((differentiableAt_riemannZeta h1).sub
      (hasDerivAt_zetaApprox z hB.1).differentiableAt).differentiableWithinAt
  have hBall : DiffContOnCl ℂ f (Metric.ball s (1 / 4 : ℝ)) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  have hr := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
    hBall (C := (2 : ℝ) / 10 ^ (19 : ℕ)) fun z hz => by
      obtain ⟨h₁, h₂, h₃⟩ := hBounds z (Metric.sphere_subset_closedBall hz)
      exact zetaApprox_error z h₁ h₂ h₃
  have h1 : s ≠ 1 := fun he => by rw [he, one_re] at hRe; norm_num at hRe
  have hs := hasDerivAt_zetaApprox s (by linarith : (5 / 4 : ℝ) ≤ s.re)
  have hDeriv : deriv f s = deriv riemannZeta s - zetaApproxDerivative s :=
    ((differentiableAt_riemannZeta h1).hasDerivAt.sub hs).deriv
  rw [hDeriv] at hr
  convert hr using 1
  ring

end GoldbachChebyshevEndpoint.Accelerated

namespace GoldbachChebyshevEndpoint.Rounded

def scale : ℤ := 10 ^ 42

private theorem scale_pos : 0 < scale := by decide +kernel

private theorem scale_real_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos

structure Bounds where
  lo : ℤ
  hi : ℤ
  deriving Inhabited, DecidableEq

def Bounds.Has (b : Bounds) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * (scale : ℝ) ∧ x * (scale : ℝ) ≤ (b.hi : ℝ)

def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

def rat (num den : ℤ) : Bounds :=
  ⟨(num * scale) / den, ceilDiv (num * scale) den⟩

def exactInt (x : ℤ) : Bounds := ⟨x * scale, x * scale⟩

def plus (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩

def neg (a : Bounds) : Bounds := ⟨-a.hi, -a.lo⟩

def minus (a b : Bounds) : Bounds := plus a (neg b)

def widen (a : Bounds) (r : ℤ) : Bounds := ⟨a.lo - r, a.hi + r⟩

def fourMin (a b c d : ℤ) : ℤ := min (min a b) (min c d)

def fourMax (a b c d : ℤ) : ℤ := max (max a b) (max c d)

def times (a b : Bounds) : Bounds :=
  ⟨fourMin (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) / scale,
    ceilDiv (fourMax (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)) scale⟩

def inverse (a : Bounds) : Bounds :=
  ⟨scale * scale / a.hi, ceilDiv (scale * scale) a.lo⟩

def divide (a b : Bounds) : Bounds := times a (inverse b)

def divideInt (a : Bounds) (d : ℤ) : Bounds :=
  ⟨a.lo / d, ceilDiv a.hi d⟩

def natTimes (n : ℕ) (a : Bounds) : Bounds := ⟨(n : ℤ) * a.lo, (n : ℤ) * a.hi⟩

def sqrt (a : Bounds) : Bounds :=
  ⟨Int.ofNat (Nat.sqrt (a.lo * scale).toNat),
    Int.ofNat (Nat.sqrt (a.hi * scale).toNat + 1)⟩

def sqrtNat (n : ℕ) : Bounds :=
  let r := (n * scale.toNat ^ (2 : ℕ)).sqrt
  ⟨r, Int.ofNat (r + 1)⟩

private theorem floor_le_real (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem real_le_ceil (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have h := floor_le_real (-a) b hb
  simpa only [ceilDiv, Int.cast_neg, neg_div, neg_neg] using neg_le_neg h

theorem rat_has (a b : ℤ) (hb : 0 < b) : (rat a b).Has ((a : ℝ) / b) := by
  have hp := floor_le_real (a * scale) b hb
  have hq := real_le_ceil (a * scale) b hb
  unfold Bounds.Has rat
  constructor
  · exact hp.trans_eq (by push_cast; ring)
  · exact (by push_cast at hq; exact (by ring : (a : ℝ) / b * scale = (a : ℝ) * scale / b) ▸ hq)

theorem exactInt_has (x : ℤ) : (exactInt x).Has (x : ℝ) := by
  unfold exactInt Bounds.Has
  push_cast
  exact ⟨le_rfl, le_rfl⟩

theorem plus_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (plus a b).Has (x + y) := by
  unfold Bounds.Has plus at *
  push_cast
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

theorem neg_has {a : Bounds} {x : ℝ} (ha : a.Has x) : (neg a).Has (-x) := by
  unfold Bounds.Has neg at *
  push_cast
  constructor <;> linarith only [ha.1, ha.2]

theorem minus_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (minus a b).Has (x - y) := by
  simpa only [minus, sub_eq_add_neg] using plus_has ha (neg_has hb)

theorem widen_has {a : Bounds} {x y : ℝ} {r : ℤ} (ha : a.Has x)
    (hxy : |y - x| ≤ (r : ℝ) / (scale : ℝ)) : (widen a r).Has y := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hxy
  have h₁' := mul_le_mul_of_nonneg_right h₁ scale_real_pos.le
  have h₂' := mul_le_mul_of_nonneg_right h₂ scale_real_pos.le
  have hh : (r : ℝ) / (scale : ℝ) * (scale : ℝ) = r := div_mul_cancel₀ _ scale_real_pos.ne'
  rw [neg_mul, hh] at h₁'
  rw [hh] at h₂'
  unfold Bounds.Has widen at *
  push_cast
  constructor <;> linarith only [ha.1, ha.2, h₁', h₂']

private theorem real_mul_rectangle {a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  let lo := min (min (a*c) (a*d)) (min (b*c) (b*d))
  let hi := max (max (a*c) (a*d)) (max (b*c) (b*d))
  have l₁ : lo ≤ a*c := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : lo ≤ a*d := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : lo ≤ b*c := (min_le_right _ _).trans (min_le_left _ _)
  have l₄ : lo ≤ b*d := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ : a*c ≤ hi := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : a*d ≤ hi := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : b*c ≤ hi := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : b*d ≤ hi := (le_max_right _ _).trans (le_max_right _ _)
  change lo ≤ x*y ∧ x*y ≤ hi
  by_cases hx : 0 ≤ x
  · constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hx)
      by_cases h : 0 ≤ c
      · exact l₁.trans (mul_le_mul_of_nonneg_right ha h)
      · exact l₃.trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge h))
    · refine (mul_le_mul_of_nonneg_left hd hx).trans ?_
      by_cases h : 0 ≤ d
      · exact (mul_le_mul_of_nonneg_right hb h).trans h₄
      · exact (mul_le_mul_of_nonpos_right ha (le_of_not_ge h)).trans h₂
  · have hx' := le_of_not_ge hx
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonpos_left hd hx')
      by_cases h : 0 ≤ d
      · exact l₂.trans (mul_le_mul_of_nonneg_right ha h)
      · exact l₄.trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge h))
    · refine (mul_le_mul_of_nonpos_left hc hx').trans ?_
      by_cases h : 0 ≤ c
      · exact (mul_le_mul_of_nonneg_right hb h).trans h₃
      · exact (mul_le_mul_of_nonpos_right ha (le_of_not_ge h)).trans h₁

theorem times_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (times a b).Has (x * y) := by
  have hm := real_mul_rectangle ha.1 ha.2 hb.1 hb.2
  unfold Bounds.Has times
  constructor
  · refine (floor_le_real _ _ scale_pos).trans ?_
    apply (div_le_iff₀ scale_real_pos).2
    unfold fourMin
    push_cast
    exact hm.1.trans_eq (by ring)
  · refine le_trans ?_ (real_le_ceil _ _ scale_pos)
    apply (le_div_iff₀ scale_real_pos).2
    unfold fourMax
    push_cast
    exact (by ring : x * y * (scale : ℝ) * scale = (x * scale) * (y * scale)) ▸ hm.2

theorem inverse_has {a : Bounds} {x : ℝ} (ha : a.Has x) (ha0 : 0 < a.lo) :
    (inverse a).Has x⁻¹ := by
  have hxS : (0 : ℝ) < x * scale := (show (0 : ℝ) < a.lo by exact_mod_cast ha0).trans_le ha.1
  have hx : 0 < x := pos_of_mul_pos_left hxS scale_real_pos.le
  have hl : (0 : ℝ) < a.lo := by exact_mod_cast ha0
  have hh := hxS.trans_le ha.2
  unfold Bounds.Has inverse
  constructor
  · refine (floor_le_real _ _ (by exact_mod_cast hh)).trans ?_
    push_cast
    apply (div_le_iff₀ hh).2
    have h := mul_le_mul_of_nonneg_left ha.2 (mul_nonneg (inv_nonneg.mpr hx.le) scale_real_pos.le)
    have he : x⁻¹ * (scale : ℝ) * (x * scale) = (scale : ℝ) * scale := by
      field_simp
    linarith only [he, h]
  · refine le_trans ?_ (real_le_ceil _ _ ha0)
    push_cast
    apply (le_div_iff₀ hl).2
    have h := mul_le_mul_of_nonneg_left ha.1 (mul_nonneg (inv_nonneg.mpr hx.le) scale_real_pos.le)
    have he : x⁻¹ * (scale : ℝ) * (x * scale) = (scale : ℝ) * scale := by
      field_simp
    linarith only [he, h]

theorem divide_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) (hb0 : 0 < b.lo) :
    (divide a b).Has (x / y) := by
  simpa only [divide, div_eq_mul_inv] using times_has ha (inverse_has hb hb0)

theorem divideInt_has {a : Bounds} {x : ℝ} {d : ℤ} (ha : a.Has x) (hd : 0 < d) :
    (divideInt a d).Has (x / (d : ℝ)) := by
  unfold Bounds.Has divideInt
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_mul_eq_mul_div]
  exact ⟨(floor_le_real _ _ hd).trans (div_le_div_of_nonneg_right ha.1 hdR.le),
    (div_le_div_of_nonneg_right ha.2 hdR.le).trans (real_le_ceil _ _ hd)⟩

theorem natTimes_has (n : ℕ) {a : Bounds} {x : ℝ} (ha : a.Has x) :
    (natTimes n a).Has ((n : ℝ) * x) := by
  unfold natTimes Bounds.Has
  push_cast
  rw [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg n)⟩

theorem sqrtNat_has (n : ℕ) : (sqrtNat n).Has (Real.sqrt (n : ℝ)) := by
  let N := n * scale.toNat ^ (2 : ℕ)
  let r := Nat.sqrt N
  have hS : (scale.toNat : ℝ) = (scale : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg scale_pos.le
  have hSquare : (Real.sqrt (n : ℝ) * (scale : ℝ)) ^ 2 = (n : ℝ) * (scale : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hlo : (r : ℝ) ^ 2 ≤ (n : ℝ) * (scale : ℝ) ^ 2 := by
    rw [← hS]
    exact_mod_cast Nat.sqrt_le' N
  have hhi : (n : ℝ) * (scale : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← hS]
    exact_mod_cast (Nat.lt_succ_sqrt' N).le
  rw [← hSquare] at hlo hhi
  have h0 := mul_nonneg (Real.sqrt_nonneg (n : ℝ)) scale_real_pos.le
  unfold sqrtNat Bounds.Has
  push_cast
  exact ⟨(pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h0 (by decide : (2 : ℕ) ≠ 0)).mp hlo,
    (pow_le_pow_iff_left₀ h0 (Nat.cast_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp hhi⟩

structure Rectangle where
  re : Bounds
  im : Bounds
  deriving Inhabited, DecidableEq

def Rectangle.Has (a : Rectangle) (z : ℂ) : Prop := a.re.Has z.re ∧ a.im.Has z.im

def rPlus (a b : Rectangle) : Rectangle := ⟨plus a.re b.re, plus a.im b.im⟩

def rNeg (a : Rectangle) : Rectangle := ⟨neg a.re, neg a.im⟩

def rMinus (a b : Rectangle) : Rectangle := rPlus a (rNeg b)

def rScale (a : Rectangle) (b : Bounds) : Rectangle := ⟨times a.re b, times a.im b⟩

def rTimes (a b : Rectangle) : Rectangle :=
  ⟨minus (times a.re b.re) (times a.im b.im), plus (times a.re b.im) (times a.im b.re)⟩

def rConj (a : Rectangle) : Rectangle := ⟨a.re, neg a.im⟩

def rAbsSq (a : Rectangle) : Bounds := plus (times a.re a.re) (times a.im a.im)

def rQuot (a b : Rectangle) : Rectangle :=
  rScale (rTimes a (rConj b)) (inverse (rAbsSq b))

theorem rPlus_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y) :
    (rPlus a b).Has (x + y) :=
  ⟨plus_has ha.1 hb.1, plus_has ha.2 hb.2⟩

theorem rNeg_has {a : Rectangle} {x : ℂ} (ha : a.Has x) :
    (rNeg a).Has (-x) := ⟨neg_has ha.1, neg_has ha.2⟩

theorem rMinus_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y) :
    (rMinus a b).Has (x - y) := by
  simpa only [rMinus, sub_eq_add_neg] using rPlus_has ha (rNeg_has hb)

theorem rTimes_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y) :
    (rTimes a b).Has (x * y) :=
  ⟨minus_has (times_has ha.1 hb.1) (times_has ha.2 hb.2),
    plus_has (times_has ha.1 hb.2) (times_has ha.2 hb.1)⟩

theorem rScale_has {a : Rectangle} {b : Bounds} {x : ℂ} {y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (rScale a b).Has (x * (y : ℂ)) := by
  unfold rScale Rectangle.Has
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add]
  exact ⟨times_has ha.1 hb, times_has ha.2 hb⟩

theorem rAbsSq_has {a : Rectangle} {x : ℂ} (ha : a.Has x) :
    (rAbsSq a).Has (Complex.normSq x) := by
  simpa only [rAbsSq, Complex.normSq_apply] using plus_has (times_has ha.1 ha.1) (times_has ha.2 ha.2)

theorem rQuot_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y)
    (hb0 : 0 < (rAbsSq b).lo) : (rQuot a b).Has (x / y) := by
  have hc : (rConj b).Has (star y) := ⟨hb.1, neg_has hb.2⟩
  have h := rScale_has (rTimes_has ha hc) (inverse_has (rAbsSq_has hb) hb0)
  unfold rQuot
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
  exact h

def rWiden (a : Rectangle) (r : ℤ) : Rectangle := ⟨widen a.re r, widen a.im r⟩

theorem rWiden_has {a : Rectangle} {x y : ℂ} {r : ℤ} (ha : a.Has x)
    (hxy : ‖y - x‖ ≤ (r : ℝ) / (scale : ℝ)) : (rWiden a r).Has y := by
  have hr := (Complex.abs_re_le_norm (y - x)).trans hxy
  have hi := (Complex.abs_im_le_norm (y - x)).trans hxy
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  exact ⟨widen_has ha.1 hr, widen_has ha.2 hi⟩

end GoldbachChebyshevEndpoint.Rounded

open Finset

namespace GoldbachChebyshevEndpoint.Rounded

def sumBounds (f : ℕ → Bounds) : ℕ → Bounds
  | 0 => exactInt 0
  | k + 1 => plus (sumBounds f k) (f k)

theorem sumBounds_has (f : ℕ → Bounds) (g : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, (f j).Has (g j)) : (sumBounds f k).Has (∑ j ∈ range k, g j) := by
  induction k with
  | zero => simpa [sumBounds] using exactInt_has 0
  | succ k hk =>
    rw [sumBounds, sum_range_succ]
    exact plus_has (hk (fun j hj => h j (by omega))) (h k (by omega))

def rZero : Rectangle := ⟨exactInt 0, exactInt 0⟩
def rOne : Rectangle := ⟨exactInt 1, exactInt 0⟩
def realRect (c : Bounds) : Rectangle := ⟨c, exactInt 0⟩
def imaginaryRect (c : Bounds) : Rectangle := ⟨exactInt 0, c⟩

theorem rZero_has : rZero.Has 0 := by
  exact ⟨exactInt_has 0, exactInt_has 0⟩

theorem rOne_has : rOne.Has 1 := by
  exact ⟨exactInt_has 1, exactInt_has 0⟩

theorem realRect_has {a : Bounds} {x : ℝ} (h : a.Has x) :
    (realRect a).Has (x : ℂ) := ⟨h, exactInt_has 0⟩

theorem imaginaryRect_has {a : Bounds} {x : ℝ} (h : a.Has x) :
    (imaginaryRect a).Has (Complex.I * (x : ℂ)) := by
  constructor
  · simpa [imaginaryRect, Complex.mul_re] using exactInt_has 0
  · simpa [imaginaryRect, Complex.mul_im] using h

def sumRects (f : ℕ → Rectangle) : ℕ → Rectangle
  | 0 => rZero
  | k + 1 => rPlus (sumRects f k) (f k)

theorem sumRects_has (f : ℕ → Rectangle) (g : ℕ → ℂ) (k : ℕ)
    (h : ∀ j < k, (f j).Has (g j)) : (sumRects f k).Has (∑ j ∈ range k, g j) := by
  induction k with
  | zero => simpa [sumRects] using rZero_has
  | succ k hk =>
    rw [sumRects, sum_range_succ]
    exact rPlus_has (hk (fun j hj => h j (by omega))) (h k (by omega))

def logTerm (u v i : ℕ) : Bounds :=
  let k := 2 * i + 1
  rat (2 * (u - v : ℕ) ^ k : ℤ) ((k * (u + v) ^ k : ℕ) : ℤ)

def logRatio (u v : ℕ) : Bounds := widen (sumBounds (logTerm u v) 48) 1

set_option maxRecDepth 3500 in
theorem logRatio_has (u v : ℕ) (hv : 0 < v) (hlo : v ≤ u) (hhi : u ≤ 2 * v) :
    (logRatio u v).Has (Real.log ((u : ℝ) / (v : ℝ))) := by
  let t : ℝ := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hloR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hlo
  have hhiR : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast hhi
  have hh : (0 : ℝ) < (u : ℝ) + (v : ℝ) := by positivity
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hloR) hh.le
  have hT : t ≤ 1 / 3 := by
    unfold t
    apply (div_le_iff₀ hh).2
    linarith only [hhiR]
  have ht1 : t < 1 := hT.trans_lt (by norm_num)
  have hRatio : (1 + t) / (1 - t) = (u : ℝ) / (v : ℝ) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr ht1.ne') hvR.ne').2
    unfold t
    field_simp [hh.ne']
    ring
  have hTerm (i : ℕ) : (logTerm u v i).Has (2 * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))) := by
    let k := 2 * i + 1
    have hk : 0 < k := by dsimp [k]; omega
    have hden : (0 : ℤ) < ((k * (u + v) ^ k : ℕ) : ℤ) := by
      exact_mod_cast (mul_pos hk (pow_pos (by omega : 0 < u + v) k))
    unfold logTerm
    convert rat_has (2 * (u - v : ℕ) ^ k) (k * (u + v) ^ k : ℕ) hden using 1
    change (2 * (t ^ k / (k : ℝ))) =
      ((2 * (u - v : ℕ) ^ k : ℤ) : ℝ) / ((k * (u + v) ^ k : ℕ) : ℝ)
    unfold t
    push_cast [Nat.cast_sub hlo]
    rw [div_pow]
    field_simp [pow_ne_zero _ hh.ne', (show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne')]
    <;> ring
  have hSeries := sumBounds_has (logTerm u v)
    (fun i => 2 * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))) 48 (fun i _ => hTerm i)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hSeries
  rw [← mul_sum] at hSeries
  have hLow := Real.sum_range_le_log_div ht ht1 48
  have hHigh := Real.log_div_le_sum_range_add ht ht1 48
  rw [hRatio] at hLow hHigh
  have hSq : t ^ (2 : ℕ) ≤ (1 / 3 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ ht hT 2
  have hRest :
      2 * (t ^ (2 * 48 + 1 : ℕ) / (1 - t ^ (2 : ℕ))) ≤ 1 / (scale : ℝ) := by
    calc
      _ ≤ 2 * ((1 / 3 : ℝ) ^ (2 * 48 + 1 : ℕ) / (1 - (1 / 3 : ℝ) ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) (pow_le_pow_left₀ ht hT _)
            (by norm_num) (sub_le_sub_left hSq 1)) (by norm_num)
      _ ≤ _ := by norm_num [scale]
  apply widen_has hSeries
  rw [Int.cast_one]
  apply abs_le.mpr
  constructor
  · have hPos : 0 ≤ (1 : ℝ) / (scale : ℝ) := (one_div_pos.mpr scale_real_pos).le
    linarith only [hPos, hLow]
  · linarith only [hHigh, hRest]

def natLog (n : ℕ) : Bounds :=
  let k := Nat.log 2 n
  plus (times (exactInt k) (logRatio 2 1)) (logRatio n (2 ^ k))

theorem natLog_has {n : ℕ} (hn : 0 < n) : (natLog n).Has (Real.log (n : ℝ)) := by
  let k := Nat.log 2 n
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hhi : n ≤ 2 * 2 ^ k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    simpa only [k, pow_succ', Nat.succ_eq_add_one] using h.le
  have hp := logRatio_has n (2 ^ k) (by positivity) hlo hhi
  have hTwo := logRatio_has 2 1 (by decide) (by decide) (by decide)
  norm_num at hTwo
  have hs := plus_has (times_has (exactInt_has (k : ℤ)) hTwo) hp
  have hEq : (k : ℝ) * Real.log 2 + Real.log ((n : ℝ) / ((2 ^ k : ℕ) : ℝ)) =
      Real.log (n : ℝ) := by
    push_cast
    rw [Real.log_div (by exact_mod_cast hn.ne') (by positivity), Real.log_pow]
    ring
  rw [Int.cast_natCast, hEq] at hs
  exact hs

def intervalPow (a : Rectangle) : ℕ → ℕ → Rectangle
  | 0, _ => rOne
  | fuel + 1, k =>
    let half := intervalPow a fuel (k / 2)
    let sq := rTimes half half
    if Nat.mod k 2 = 0 then sq else rTimes sq a

theorem intervalPow_has {a : Rectangle} {x : ℂ} (ha : a.Has x) (fuel k : ℕ)
    (hk : k < 2 ^ fuel) : (intervalPow a fuel k).Has (x ^ k) := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hk
    simpa [intervalPow, hk0] using rOne_has
  | succ fuel ih =>
    have hHalf : k / 2 < 2 ^ fuel := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa only [pow_succ] using hk
    have h := ih (k / 2) hHalf
    have hsq := rTimes_has h h
    rw [← pow_add] at hsq
    have hD := Nat.mod_add_div k 2
    have hr := Nat.mod_lt k (by decide : 0 < 2)
    change Nat.mod k 2 + 2 * (k / 2) = k at hD
    change Nat.mod k 2 < 2 at hr
    unfold intervalPow
    split_ifs with hK
    · rw [hK, zero_add, two_mul] at hD
      rw [hD] at hsq
      exact hsq
    · have ht := rTimes_has hsq ha
      have h1 : Nat.mod k 2 = 1 := by omega
      rw [h1, two_mul, add_comm 1] at hD
      rw [← pow_succ, hD] at ht
      exact ht

def imagTaylorStep (a : Bounds) (term : Rectangle) (k : ℕ) : Rectangle :=
  ⟨divideInt (neg (times term.im a)) (k + 1 : ℕ),
    divideInt (times term.re a) (k + 1 : ℕ)⟩

theorem imagTaylorStep_has {a : Bounds} {term : Rectangle} {x : ℝ} {z : ℂ}
    (ha : a.Has x) (hz : term.Has z) (k : ℕ) :
    (imagTaylorStep a term k).Has (z * (Complex.I * (x : ℂ)) / ((k + 1 : ℕ) : ℂ)) := by
  have hk : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
  rw [← Complex.ofReal_natCast]
  constructor
  · simpa only [imagTaylorStep, Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, zero_sub, one_mul, zero_add, Int.cast_natCast] using
      divideInt_has (neg_has (times_has hz.2 ha)) hk
  · simpa only [imagTaylorStep, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, zero_sub, one_mul, zero_add, add_zero, Int.cast_natCast] using
      divideInt_has (times_has hz.1 ha) hk

def imagTaylor (a : Bounds) : ℕ → Rectangle × Rectangle
  | 0 => (rOne, rZero)
  | k + 1 =>
    let partialSum := imagTaylor a k
    (imagTaylorStep a partialSum.1 k, rPlus partialSum.2 partialSum.1)

theorem imagTaylor_has {a : Bounds} {x : ℝ} (ha : a.Has x) (k : ℕ) :
    (imagTaylor a k).1.Has ((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) ∧
      (imagTaylor a k).2.Has (∑ j ∈ range k, (Complex.I * (x : ℂ)) ^ j / (j.factorial : ℂ)) := by
  induction k with
  | zero =>
    simpa only [imagTaylor, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      sum_range_zero] using And.intro rOne_has rZero_has
  | succ k hk =>
    constructor
    · have h := imagTaylorStep_has ha hk.1 k
      rw [div_mul_eq_mul_div, div_div, ← pow_succ] at h
      change (imagTaylorStep a (imagTaylor a k).1 k).Has _
      simpa only [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k.factorial : ℕ) : ℂ)] using h
    · rw [sum_range_succ]
      exact rPlus_has hk.2 hk.1

def smallImagExp (a : Bounds) : Rectangle := rWiden (imagTaylor a 22).2 1

theorem smallImagExp_has {a : Bounds} {x : ℝ} (ha : a.Has x) (hx : |x| ≤ 3 / 256) :
    (smallImagExp a).Has (Complex.exp (Complex.I * (x : ℂ))) := by
  let w : ℂ := Complex.I * (x : ℂ)
  have hw : ‖w‖ ≤ 3 / 256 := by
    simpa only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using hx
  have hSum := (imagTaylor_has ha 22).2
  apply rWiden_has hSum
  have hE := Complex.norm_exp_sub_sum_le_norm_mul_exp w 22
  refine hE.trans ?_
  calc
    _ ≤ (3 / 256 : ℝ) ^ (22 : ℕ) * 2 := by
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 22) ?_ (Real.exp_pos _).le (by positivity)
      exact (Real.exp_le_exp.mpr (hw.trans (by norm_num : (3 : ℝ) / 256 ≤ 1 / 2))).trans
        ((Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans_eq (by norm_num))
    _ ≤ _ := by norm_num [scale]

def expImag (a : Bounds) : Rectangle := intervalPow (smallImagExp (divideInt a 256)) 9 256

theorem expImag_has {a : Bounds} {x : ℝ} (ha : a.Has x) (hx : |x| ≤ 3) :
    (expImag a).Has (Complex.exp (Complex.I * (x : ℂ))) := by
  have hA := divideInt_has ha (show (0 : ℤ) < 256 by decide)
  have hx' : |x / (256 : ℤ)| ≤ 3 / 256 := by
    norm_cast
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 256)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  have hE := smallImagExp_has hA hx'
  have hi := intervalPow_has hE 9 256 (by decide)
  unfold expImag
  convert hi using 1
  rw [← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  push_cast
  ring

end GoldbachChebyshevEndpoint.Rounded
namespace GoldbachChebyshevEndpoint.Rounded

structure Basis where
  weighted : Bounds
  differentiated : Bounds
  rotation : Rectangle
  deriving Inhabited, DecidableEq

def inverseThreeHalves (n : ℕ) : Bounds :=
  inverse (natTimes n (sqrtNat n))

def basis (j : ℕ) : Basis :=
  let n := j + 1
  let ell := natLog n
  let magnitude := inverseThreeHalves n
  let weight := rat (Accelerated.coefficientNum j) Accelerated.coefficientDen
  let weighted := times weight magnitude
  ⟨weighted, neg (times weighted ell), expImag (divideInt ell 10)⟩

def computedBasis : List Basis := (List.range 187).map basis

structure Orbit where
  factors : Basis
  phase : Rectangle
  deriving Inhabited

def Orbit.advance (r : Orbit) : Orbit :=
  ⟨r.factors, rTimes r.phase r.factors.rotation⟩

def initialOrbit (start : ℕ) (factors : List Basis) : List Orbit :=
  factors.map fun b => ⟨b, intervalPow b.rotation 10 start⟩

def foldOrbits : List Orbit → Rectangle × Rectangle
  | [] => (rZero, rZero)
  | b :: bs =>
    let rest := foldOrbits bs
    (rPlus (rScale b.phase b.factors.weighted) rest.1,
      rPlus (rScale b.phase b.factors.differentiated) rest.2)

def pointBox (j : ℕ) : Rectangle := ⟨rat 3 2, rat (-(j : ℤ)) 10⟩

def phaseRotationBox : Rectangle := expImag (rat (-113) 40)

def twoMagnitudeBox : Bounds := natTimes 2 (inverseThreeHalves 2)

def logTwoBox : Bounds := natLog 2

def evaluateSampleCore (j : ℕ) (eta : Rectangle × Rectangle) (sourceTwo phase : Rectangle) :
    Bounds × Bool :=
  let denTerm := rScale sourceTwo twoMagnitudeBox
  let den := rMinus rOne denTerm
  let zeta := rQuot eta.1 den
  let etap := rMinus eta.2 (rTimes zeta (rScale denTerm logTwoBox))
  let zetaDerivative := rQuot etap den
  let zetaWide := rWiden zeta (2 * 10 ^ 23)
  let zetaDerivativeWide := rWiden zetaDerivative (8 * 10 ^ 23)
  let s := pointBox j
  let sZeta := rTimes s zetaWide
  let sOne := rMinus s rOne
  let D := rMinus (rQuot (rNeg zetaDerivativeWide) sZeta) (rQuot rOne sOne)
  let weight := rat (symmetricCoefficient j) (84 ^ 24)
  (times (rTimes phase D).re weight,
    decide (0 < (rAbsSq den).lo) && decide (0 < (rAbsSq sZeta).lo) &&
      decide (0 < (rAbsSq sOne).lo))

def evaluateSample (j : ℕ) (rows : List Orbit) (phase : Rectangle) : Bounds × Bool :=
  evaluateSampleCore j (foldOrbits rows) (rows.getD 1 default).phase phase

def sumSamples (phaseRotation : Rectangle) : ℕ → ℕ → List Orbit → Rectangle → Bounds × Bool
  | 0, _, _, _ => (exactInt 0, true)
  | count + 1, start, rows, phase =>
    let current := evaluateSample start rows phase
    let rest := sumSamples phaseRotation count (start + 1) (rows.map Orbit.advance)
      (rTimes phase phaseRotation)
    (plus current.1 rest.1, current.2 && rest.2)

def sampleBlock (factors : List Basis) (start count : ℕ) : Bounds × Bool :=
  sumSamples phaseRotationBox count start (initialOrbit start factors)
    (intervalPow phaseRotationBox 10 start)

end GoldbachChebyshevEndpoint.Rounded
open Finset

namespace GoldbachChebyshevEndpoint.Rounded

noncomputable def trueRotation (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((Real.log (n : ℝ) / 10 : ℝ) : ℂ))

noncomputable def magnitude (n : ℕ) : ℝ := (((n : ℝ) * Real.sqrt (n : ℝ)))⁻¹

noncomputable def realCoefficient (i : ℕ) : ℝ :=
  (Accelerated.coefficientNum i : ℝ) / (Accelerated.coefficientDen : ℝ)

noncomputable def weightedMagnitude (i : ℕ) : ℝ := realCoefficient i * magnitude (i + 1)

def Basis.Sound (b : Basis) (i : ℕ) : Prop :=
  b.weighted.Has (weightedMagnitude i) ∧
    b.differentiated.Has (-weightedMagnitude i * Real.log ((i + 1 : ℕ) : ℝ)) ∧
    b.rotation.Has (trueRotation (i + 1))

private theorem magnitude_has {n : ℕ} (hn : 0 < n) : (inverseThreeHalves n).Has (magnitude n) := by
  apply inverse_has (natTimes_has n (sqrtNat_has n))
  have hScale : 0 < scale.toNat := by decide +kernel
  have hs : 0 < Nat.sqrt (n * scale.toNat ^ (2 : ℕ)) :=
    Nat.sqrt_pos.mpr (Nat.mul_pos hn (pow_pos hScale _))
  change 0 < (n : ℤ) * ((Nat.sqrt (n * scale.toNat ^ (2 : ℕ)) : ℕ) : ℤ)
  exact mul_pos (by exact_mod_cast hn) (by exact_mod_cast hs)

private theorem basis_has {i : ℕ} (hi : i < 187) : (basis i).Sound i := by
  let n := i + 1
  have hn : 0 < n := by omega
  have hLog := natLog_has hn
  have hMag := magnitude_has hn
  have hCoeff := rat_has (Accelerated.coefficientNum i) Accelerated.coefficientDen
    (by decide +kernel)
  have hW : (times (rat (Accelerated.coefficientNum i) Accelerated.coefficientDen)
      (inverseThreeHalves n)).Has (weightedMagnitude i) := times_has hCoeff hMag
  refine ⟨hW, ?_, ?_⟩
  · change (neg (times (times (rat (Accelerated.coefficientNum i) Accelerated.coefficientDen)
      (inverseThreeHalves n)) (natLog n))).Has (-weightedMagnitude i * Real.log (n : ℝ))
    simpa only [neg_mul] using neg_has (times_has hW hLog)
  have hX : |Real.log (n : ℝ) / (10 : ℤ)| ≤ 3 := by
    have hP : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hL : Real.log (n : ℝ) ≤ 6 := by
      apply (Real.log_le_iff_le_exp hP).2
      have hMax : (n : ℝ) ≤ 187 := by exact_mod_cast (by omega : n ≤ 187)
      exact hMax.trans (by simpa using le_exp_rat 6 1 (by decide) 187 (by norm_num) (by norm_num1))
    rw [abs_of_nonneg (div_nonneg (Real.log_nonneg h1) (by positivity))]
    norm_num
    linarith
  exact expImag_has (divideInt_has hLog (by decide : (0 : ℤ) < 10)) hX

private theorem complex_log_nat_eq_real {n : ℕ} (hn : 0 < n) :
    Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm

private theorem natPower_on_samples (j n : ℕ) (hn : 0 < n) :
    Accelerated.natPower (samplePoint (j : ℝ)) n = (magnitude n : ℂ) * trueRotation n ^ j := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : Real.exp (-(3 / 2 : ℝ) * Real.log (n : ℝ)) = magnitude n := by
    have hN : (n : ℝ) * Real.sqrt (n : ℝ) = Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ)) := by
      calc
        _ = Real.exp (Real.log (n : ℝ)) *
            Real.exp (Real.log (n : ℝ) * (1 / 2)) := by
          rw [Real.exp_log hnR, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnR]
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    unfold magnitude
    rw [hN, ← Real.exp_neg, neg_mul]
  unfold Accelerated.natPower samplePoint trueRotation
  rw [Complex.cpow_def_of_ne_zero hnC, complex_log_nat_eq_real hn, ← Complex.exp_nat_mul,
    ← hp, Complex.ofReal_exp, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem coeff_complex_eq (i : ℕ) :
    Accelerated.coefficient i = (realCoefficient i : ℂ) := by
  unfold Accelerated.coefficient realCoefficient
  push_cast
  rfl

private theorem denominatorTerm_has {two : Rectangle} {j : ℕ} (h : two.Has (trueRotation 2 ^ j)) :
    (rScale two twoMagnitudeBox).Has
      (2 * Accelerated.natPower (samplePoint (j : ℝ)) 2) := by
  have hX := rScale_has h (natTimes_has 2 (magnitude_has (by decide : 0 < (2 : ℕ))))
  rw [natPower_on_samples j 2 (by decide)]
  unfold twoMagnitudeBox
  convert hX using 1 <;> push_cast <;> ring

private theorem pointBox_has (j : ℕ) : (pointBox j).Has (samplePoint (j : ℝ)) := by
  unfold pointBox Rectangle.Has
  rw [samplePoint_re, samplePoint_im]
  exact ⟨by simpa using rat_has 3 2 (by decide), by simpa using rat_has (-(j : ℤ)) 10 (by decide)⟩

private theorem phaseRotation_has : phaseRotationBox.Has (samplePhase 1) := by
  unfold phaseRotationBox samplePhase
  have h := expImag_has (rat_has (-113) 40 (by decide)) (by norm_num)
  convert h using 1
  apply congrArg Complex.exp
  push_cast
  ring

private theorem phasePower_eq (j : ℕ) : samplePhase 1 ^ j = samplePhase (j : ℝ) := by
  unfold samplePhase
  rw [← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem samplePhase_succ (j : ℕ) :
    samplePhase (j : ℝ) * samplePhase 1 = samplePhase ((j + 1 : ℕ) : ℝ) := by
  calc
    _ = samplePhase 1 ^ j * samplePhase 1 := by rw [phasePower_eq]
    _ = _ := by rw [← pow_succ, phasePower_eq]

noncomputable def weightedSample (j : ℕ) : ℝ :=
  ((symmetricCoefficient j : ℝ) / (84 : ℝ) ^ (24 : ℕ)) * sampleTerm (j : ℝ)

set_option maxHeartbeats 900000 in
theorem evaluateSampleCore_has {A : Rectangle × Rectangle} {two : Rectangle} {j : ℕ} {phase : Rectangle}
    (hj : j < 997)
    (hA : A.1.Has (Accelerated.etaApprox (samplePoint (j : ℝ))) ∧
      A.2.Has (Accelerated.etaApproxDerivative (samplePoint (j : ℝ))))
    (hTwo : two.Has (trueRotation 2 ^ j)) (hp : phase.Has (samplePhase (j : ℝ)))
    (hv : (evaluateSampleCore j A two phase).2 = true) :
    (evaluateSampleCore j A two phase).1.Has (weightedSample j) := by
  let B := rScale two twoMagnitudeBox
  let D := rMinus rOne B
  let z := rQuot A.1 D
  let zp := rQuot (rMinus A.2 (rTimes z (rScale B logTwoBox))) D
  let zW := rWiden z (2 * 10 ^ 23)
  let zpW := rWiden zp (8 * 10 ^ 23)
  let s := samplePoint (j : ℝ)
  let P := rTimes (pointBox j) zW
  let Q := rMinus (pointBox j) rOne
  change ((decide (0 < (rAbsSq D).lo) && decide (0 < (rAbsSq P).lo)) &&
    decide (0 < (rAbsSq Q).lo)) = true at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hR : s.re = 3 / 2 := samplePoint_re _
  have hIm : |s.im| ≤ 399 / 4 := by
    unfold s
    rw [samplePoint_im, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    have hJ : (j : ℝ) ≤ 996 := by exact_mod_cast (by omega : j ≤ 996)
    linarith
  have hB := denominatorTerm_has hTwo
  have hD : D.Has (Accelerated.etaDenominator s) := rMinus_has rOne_has hB
  have hZ : z.Has (Accelerated.zetaApprox s) := rQuot_has hA.1 hD hv.1.1
  have hLog : logTwoBox.Has (Real.log (2 : ℝ)) := by
    simpa only [logTwoBox, Nat.cast_ofNat] using natLog_has (n := 2) (by decide)
  have hBLog : (rScale B logTwoBox).Has (2 * Complex.log 2 * Accelerated.natPower s 2) := by
    have hh := rScale_has hB hLog
    convert hh using 1
    rw [show Complex.log (2 : ℂ) = (Real.log (2 : ℝ) : ℂ) by
      simpa only [Nat.cast_ofNat] using complex_log_nat_eq_real (n := 2) (by decide)]
    ring
  have hZP : zp.Has (Accelerated.zetaApproxDerivative s) :=
    rQuot_has (rMinus_has hA.2 (rTimes_has hZ hBLog)) hD hv.1.1
  have hZW : zW.Has (riemannZeta s) := by
    refine rWiden_has hZ ?_
    have h := Accelerated.zetaApprox_error s (by rw [hR]; norm_num) (by rw [hR]; norm_num)
      (hIm.trans (by norm_num))
    exact h.trans_eq (by norm_num [scale])
  have hZPW : zpW.Has (deriv riemannZeta s) := by
    refine rWiden_has hZP ?_
    exact (Accelerated.zetaApprox_derivative_error s hR hIm).trans_eq (by norm_num [scale])
  have hP : P.Has (s * riemannZeta s) := rTimes_has (pointBox_has j) hZW
  have hQ : Q.Has (s - 1) := rMinus_has (pointBox_has j) rOne_has
  have hSpec : (rMinus (rQuot (rNeg zpW) P) (rQuot rOne Q)).Has (spectral s) :=
    rMinus_has (rQuot_has (rNeg_has hZPW) hP hv.1.2) (rQuot_has rOne_has hQ hv.2)
  have hWeight := rat_has (symmetricCoefficient j : ℤ) (84 ^ 24) (by decide +kernel)
  have hTerm := (rTimes_has hp hSpec).1
  have hFull := times_has hTerm hWeight
  change (times (rTimes phase (rMinus (rQuot (rNeg zpW) P) (rQuot rOne Q))).re
    (rat (symmetricCoefficient j) (84 ^ 24))).Has (weightedSample j)
  simpa only [weightedSample, sampleTerm, s, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
    mul_comm] using hFull

end GoldbachChebyshevEndpoint.Rounded
namespace GoldbachChebyshevEndpoint.Rounded

structure FixedComplex where
  re : ℤ
  im : ℤ
  deriving Inhabited, DecidableEq

noncomputable def asComplex (a : FixedComplex) : ℂ :=
  ⟨(a.re : ℝ) / (scale : ℝ), (a.im : ℝ) / (scale : ℝ)⟩

def fixedZero : FixedComplex := ⟨0, 0⟩
def fixedOne : FixedComplex := ⟨scale, 0⟩
def fixedOfReal (a : ℤ) : FixedComplex := ⟨a, 0⟩
def fixedLower (a : Rectangle) : FixedComplex := ⟨a.re.lo, a.im.lo⟩

def fixedAdd (a b : FixedComplex) : FixedComplex :=
  ⟨a.re + b.re, a.im + b.im⟩

def fixedMul (a b : FixedComplex) : FixedComplex :=
  ⟨(a.re * b.re - a.im * b.im) / scale, (a.re * b.im + a.im * b.re) / scale⟩

def fixedScale (a : FixedComplex) (b : ℤ) : FixedComplex :=
  ⟨(a.re * b) / scale, (a.im * b) / scale⟩

def rawScale (a : FixedComplex) (b : ℤ) : FixedComplex :=
  ⟨a.re * b, a.im * b⟩

def fixedRound (a : FixedComplex) : FixedComplex :=
  ⟨a.re / scale, a.im / scale⟩

noncomputable def asRaw (a : FixedComplex) : ℂ :=
  ⟨(a.re : ℝ) / ((scale : ℝ) * (scale : ℝ)), (a.im : ℝ) / ((scale : ℝ) * (scale : ℝ))⟩

def fixedBox (a : FixedComplex) (r : ℤ) : Rectangle :=
  ⟨⟨a.re - r, a.re + r⟩, ⟨a.im - r, a.im + r⟩⟩

def width (b : Bounds) : ℤ := b.hi - b.lo

private theorem fixedBox_zero (a : FixedComplex) : (fixedBox a 0).Has (asComplex a) := by
  unfold fixedBox Rectangle.Has Bounds.Has asComplex
  simp only [sub_zero, add_zero]
  simp only [div_mul_cancel₀ _ scale_real_pos.ne']
  exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

theorem fixedBox_has {a : FixedComplex} {z : ℂ} {r : ℤ}
    (hZ : ‖z - asComplex a‖ ≤ (r : ℝ) / (scale : ℝ)) : (fixedBox a r).Has z := by
  simpa only [rWiden, widen, fixedBox, sub_zero, add_zero] using rWiden_has (fixedBox_zero a) hZ

theorem fixedReal_error {b : Bounds} {x : ℝ} (hb : b.Has x) :
    |(b.lo : ℝ) / (scale : ℝ) - x| ≤ (width b : ℝ) / (scale : ℝ) := by
  have hLo := (div_le_iff₀ scale_real_pos).2 hb.1
  have hHi := (le_div_iff₀ scale_real_pos).2 hb.2
  rw [abs_of_nonpos (sub_nonpos.mpr hLo), neg_sub]
  unfold width
  push_cast
  rw [sub_div]
  linarith

theorem fixedLower_error {b : Rectangle} {z : ℂ} (hb : b.Has z) :
    ‖asComplex (fixedLower b) - z‖ ≤ ((width b.re + width b.im : ℤ) : ℝ) / (scale : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  change |(b.re.lo : ℝ) / scale - z.re| + |(b.im.lo : ℝ) / scale - z.im| ≤ _
  push_cast
  rw [add_div]
  exact add_le_add (fixedReal_error hb.1) (fixedReal_error hb.2)

private theorem floor_component (a : ℤ) :
    |((a / scale : ℤ) : ℝ) / (scale : ℝ) - (a : ℝ) / ((scale : ℝ) * (scale : ℝ))| ≤
      1 / (scale : ℝ) := by
  have h1 := floor_le_real a scale scale_pos
  have h2I := (Int.lt_ediv_add_one_mul_self a scale_pos).le
  have h2R : (a : ℝ) ≤ (((a / scale : ℤ) : ℝ) + 1) * (scale : ℝ) := by exact_mod_cast h2I
  have h2 := (div_le_iff₀ scale_real_pos).2 h2R
  have hl := div_le_div_of_nonneg_right h1 scale_real_pos.le
  have hh := div_le_div_of_nonneg_right h2 scale_real_pos.le
  have hhDiv : (a : ℝ) / (scale : ℝ) / (scale : ℝ) =
      (a : ℝ) / ((scale : ℝ) * (scale : ℝ)) := by ring
  rw [hhDiv] at hl hh
  rw [add_div] at hh
  rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub]
  linarith

theorem asComplex_zero : asComplex fixedZero = 0 := by
  apply Complex.ext <;> simp [asComplex, fixedZero]

theorem asComplex_one : asComplex fixedOne = 1 := by
  apply Complex.ext <;> simp [asComplex, fixedOne, scale_real_pos.ne']

theorem asComplex_real (a : ℤ) : asComplex (fixedOfReal a) = Complex.ofReal ((a : ℝ) / (scale : ℝ)) := by
  apply Complex.ext <;> simp [asComplex, fixedOfReal]

theorem asComplex_add (a b : FixedComplex) :
    asComplex (fixedAdd a b) = asComplex a + asComplex b := by
  apply Complex.ext <;> simp [asComplex, fixedAdd, add_div]

theorem asRaw_zero : asRaw fixedZero = 0 := by
  apply Complex.ext <;> simp [asRaw, fixedZero]

theorem asRaw_add (a b : FixedComplex) :
    asRaw (fixedAdd a b) = asRaw a + asRaw b := by
  apply Complex.ext <;> simp [asRaw, fixedAdd, add_div]

theorem rawScale_value (a : FixedComplex) (b : ℤ) :
    asRaw (rawScale a b) = asComplex a * asComplex (fixedOfReal b) := by
  apply Complex.ext
  · rw [Complex.mul_re]
    simp only [asRaw, asComplex, rawScale, fixedOfReal, Int.cast_ofNat, Int.cast_mul, Int.cast_zero, zero_div,
      mul_zero, sub_zero]
    ring
  · rw [Complex.mul_im]
    simp only [asRaw, asComplex, rawScale, fixedOfReal, Int.cast_ofNat, Int.cast_mul, Int.cast_zero, zero_div,
      mul_zero, zero_add]
    ring

theorem fixedRound_error (a : FixedComplex) :
    ‖asComplex (fixedRound a) - asRaw a‖ ≤ 2 / (scale : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h := add_le_add (floor_component a.re) (floor_component a.im)
  simpa only [asComplex, asRaw, fixedRound, Complex.sub_re, Complex.sub_im,
    ← add_div, one_add_one_eq_two] using h

theorem fixedMul_error (a b : FixedComplex) :
    ‖asComplex (fixedMul a b) - asComplex a * asComplex b‖ ≤ 2 / (scale : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := floor_component (a.re * b.re - a.im * b.im)
  have h2 := floor_component (a.re * b.im + a.im * b.re)
  have hr :
      (asComplex a * asComplex b).re =
        ((a.re * b.re - a.im * b.im : ℤ) : ℝ) / ((scale : ℝ) * (scale : ℝ)) := by
    simp only [asComplex, Complex.mul_re]
    push_cast
    ring
  have hi :
      (asComplex a * asComplex b).im =
        ((a.re * b.im + a.im * b.re : ℤ) : ℝ) / ((scale : ℝ) * (scale : ℝ)) := by
    simp only [asComplex, Complex.mul_im]
    push_cast
    ring
  rw [Complex.sub_re, Complex.sub_im, hr, hi]
  change |(((a.re * b.re - a.im * b.im) / scale : ℤ) : ℝ) / scale - _| +
    |(((a.re * b.im + a.im * b.re) / scale : ℤ) : ℝ) / scale - _| ≤ _
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem fixedScale_error (a : FixedComplex) (b : ℤ) :
    ‖asComplex (fixedScale a b) - asComplex a * Complex.ofReal ((b : ℝ) / (scale : ℝ))‖ ≤
      2 / (scale : ℝ) := by
  have h : fixedScale a b = fixedMul a (fixedOfReal b) := by
    cases a
    simp [fixedScale, fixedMul, fixedOfReal]
  rw [h, ← asComplex_real]
  exact fixedMul_error a (fixedOfReal b)

theorem approximate_product (A B x y : ℂ) :
    ‖A * B - x * y‖ ≤ ‖A - x‖ * ‖B‖ + ‖x‖ * ‖B - y‖ := by
  rw [show A * B - x * y = (A - x) * B + x * (B - y) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])

theorem approximate_mul_bound (a b : FixedComplex) (x y : ℂ) :
    ‖asComplex (fixedMul a b) - x * y‖ ≤
      2 / (scale : ℝ) + (‖asComplex a - x‖ * ‖asComplex b‖ + ‖x‖ * ‖asComplex b - y‖) := by
  -- Insert the product of the rounded factors.
  rw [show asComplex (fixedMul a b) - x * y =
    (asComplex (fixedMul a b) - asComplex a * asComplex b) +
      (asComplex a * asComplex b - x * y) by ring]
  exact (norm_add_le _ _).trans (add_le_add (fixedMul_error a b) (approximate_product _ _ _ _))

def fixedPower (a : FixedComplex) : ℕ → ℕ → FixedComplex
  | 0, _ => fixedOne
  | fuel + 1, k =>
    if k = 0 then fixedOne
    else if k = 1 then a else
      let half := fixedPower a fuel (k / 2)
      let sq := fixedMul half half
      if Nat.mod k 2 = 0 then sq else fixedMul sq a

end GoldbachChebyshevEndpoint.Rounded
namespace GoldbachChebyshevEndpoint.Rounded

structure FastOrbit where
  weighted : ℤ
  differentiated : ℤ
  rot : FixedComplex
  current : FixedComplex
  deriving Inhabited

def initialFastOrbit (j : ℕ) (b : Basis) : FastOrbit :=
  let rot := fixedLower b.rotation
  ⟨b.weighted.lo, b.differentiated.lo, rot, fixedPower rot 10 j⟩

def FastOrbit.advance (a : FastOrbit) : FastOrbit :=
  ⟨a.weighted, a.differentiated, a.rot, fixedMul a.current a.rot⟩

def foldFastOrbits : List FastOrbit → FixedComplex × FixedComplex
  | [] => (fixedZero, fixedZero)
  | a :: as =>
    let rest := foldFastOrbits as
    (fixedAdd (rawScale a.current a.weighted) rest.1,
      fixedAdd (rawScale a.current a.differentiated) rest.2)

def evaluateFast (j : ℕ) (rows : List FastOrbit) (phase : Rectangle) : Bounds × Bool :=
  let vals := foldFastOrbits rows
  evaluateSampleCore j (fixedBox (fixedRound vals.1) (10 ^ 21), fixedBox (fixedRound vals.2) (10 ^ 21))
    (fixedBox (rows.getD 1 default).current (10 ^ 20)) phase

def sumFastSamples (phaseRotation : Rectangle) : ℕ → ℕ → List FastOrbit → Rectangle → Bounds × Bool
  | 0, _, _, _ => (exactInt 0, true)
  | count + 1, start, rows, phase =>
    let current := evaluateFast start rows phase
    let rest := sumFastSamples phaseRotation count (start + 1) (rows.map FastOrbit.advance)
      (rTimes phase phaseRotation)
    (plus current.1 rest.1, current.2 && rest.2)

def fastBlock (factors : List Basis) (start count : ℕ) : Bounds × Bool :=
  sumFastSamples phaseRotationBox count start (factors.map (initialFastOrbit start))
    (intervalPow phaseRotationBox 10 start)

def fastBlockAccept (factors : List Basis) (start count : ℕ) (upper : ℤ) : Bool :=
  let result := fastBlock factors start count
  result.2 && decide (result.1.hi ≤ upper)

def basisBlockAccept (factors : List Basis) (start count : ℕ) : Bool :=
  (List.range count).all fun index =>
    decide (factors.getD (start + index) default = basis (start + index))

end GoldbachChebyshevEndpoint.Rounded
open Finset

namespace GoldbachChebyshevEndpoint.Rounded

private noncomputable def eps : ℝ := 1 / 10 ^ (35 : ℕ)

private theorem eps_pos : 0 < eps := by norm_num [eps]

private theorem round_le_eps : (2 : ℝ) / (scale : ℝ) ≤ eps := by norm_num [eps, scale]

private noncomputable def phaseError (j : ℕ) : ℝ :=
  (8 : ℝ) ^ (10 : ℕ) * eps + 3 * (j : ℝ) * eps

private theorem phaseError_nonneg (j : ℕ) : 0 ≤ phaseError j := by unfold phaseError eps; positivity

private theorem phaseError_small {j : ℕ} (hj : j ≤ 997) :
    phaseError j ≤ 2 / 10 ^ (26 : ℕ) := by
  have hjR : (j : ℝ) ≤ 997 := by exact_mod_cast hj
  unfold phaseError eps
  norm_num
  linarith only [hjR]

private theorem triangle_norm (a b : ℂ) : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
  simpa only [sub_add_cancel] using norm_add_le (a - b) b

set_option maxHeartbeats 900000 in
private theorem fixedPower_error {a : FixedComplex} {z : ℂ}
    (hz : ‖z‖ = 1) (ha : ‖asComplex a - z‖ ≤ eps)
    (fuel k : ℕ) (hf : fuel ≤ 10) (hk : k < 2 ^ fuel) :
    ‖asComplex (fixedPower a fuel k) - z ^ k‖ ≤ (8 : ℝ) ^ fuel * eps := by
  have hzPow (n : ℕ) : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hna : ‖asComplex a‖ ≤ 1 + eps := by have h := triangle_norm (asComplex a) z; linarith
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hk
    simpa only [hk0, fixedPower, asComplex_one, pow_zero, sub_self, norm_zero, one_mul] using eps_pos.le
  | succ fuel ih =>
    let E : ℝ := (8 : ℝ) ^ fuel * eps
    have hE : 0 ≤ E := mul_nonneg (pow_nonneg (by norm_num) _) eps_pos.le
    have hElo : eps ≤ E := by
      exact le_mul_of_one_le_left eps_pos.le (one_le_pow₀ (n := fuel) (by norm_num : (1 : ℝ) ≤ 8))
    have hEhi : E ≤ 1 := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (by omega : fuel ≤ 10)
      have hh := mul_le_mul_of_nonneg_right h eps_pos.le
      unfold E eps at hh ⊢
      norm_num at hh ⊢
      exact hh.trans (by norm_num)
    have hE' : 2 / (scale : ℝ) ≤ E := round_le_eps.trans hElo
    have hS : (8 : ℝ) ^ (fuel + 1) * eps = 8 * E := by unfold E; rw [pow_succ]; ring
    by_cases h0 : k = 0
    · subst k
      rw [fixedPower, ite_eq_left rfl, asComplex_one, pow_zero, sub_self, norm_zero, hS]
      positivity
    by_cases h1 : k = 1
    · subst k
      rw [fixedPower, ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left rfl, pow_one, hS]
      exact ha.trans (hElo.trans (by linarith))
    let p := fixedPower a fuel (k / 2)
    let q := fixedMul p p
    have hk2 : k / 2 < 2 ^ fuel := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by simpa [pow_succ] using hk)
    have hp : ‖asComplex p - z ^ (k / 2)‖ ≤ E := ih (k / 2) (by omega) hk2
    have hpn : ‖asComplex p‖ ≤ 1 + E := by
      have h := triangle_norm (asComplex p) (z ^ (k / 2))
      rw [hzPow] at h
      linarith
    have hq : ‖asComplex q - z ^ (k / 2 + k / 2)‖ ≤ 4 * E := by
      rw [pow_add]
      refine (approximate_mul_bound p p (z ^ (k / 2)) (z ^ (k / 2))).trans ?_
      rw [hzPow, one_mul]
      have h := mul_le_mul hp hpn (norm_nonneg _) hE
      have h' := mul_le_mul_of_nonneg_left (by linarith : 1 + E ≤ 2) hE
      linarith only [hE', hp, h, h']
    have hD := Nat.mod_add_div k 2
    have hr := Nat.mod_lt k (by decide : 0 < 2)
    change Nat.mod k 2 + 2 * (k / 2) = k at hD
    change Nat.mod k 2 < 2 at hr
    rw [fixedPower, ite_eq_right h0, ite_eq_right h1, hS]
    split_ifs with hK
    · rw [hK, zero_add, two_mul] at hD
      rw [hD] at hq
      exact hq.trans (by linarith)
    · have hK1 : Nat.mod k 2 = 1 := by omega
      rw [hK1, two_mul, add_comm 1] at hD
      have hzK : z ^ k = z ^ (k / 2 + k / 2) * z := by rw [← pow_succ, hD]
      rw [hzK]
      refine (approximate_mul_bound q a (z ^ (k / 2 + k / 2)) z).trans ?_
      rw [hzPow, one_mul]
      have h := mul_le_mul hq hna (norm_nonneg _) (by positivity : 0 ≤ 4 * E)
      have hε : eps ≤ 1 / 4 := by norm_num [eps]
      have h' := mul_le_mul_of_nonneg_left (by linarith : 1 + eps ≤ 5 / 4)
        (by positivity : 0 ≤ 4 * E)
      linarith only [hE', hElo, hE, h, h', ha]

def Basis.WidthOK (b : Basis) : Bool :=
  decide (width b.weighted ≤ 10 ^ 7) &&
  decide (width b.differentiated ≤ 10 ^ 7) &&
  decide (width b.rotation.re + width b.rotation.im ≤ 10 ^ 7) &&
  decide (b.weighted.lo.natAbs ≤ (145 * scale).toNat) &&
  decide (b.differentiated.lo.natAbs ≤ (145 * scale).toNat)

private def FastOrbit.Sound (a : FastOrbit) (j i : ℕ) : Prop :=
  |(a.weighted : ℝ) / (scale : ℝ) - weightedMagnitude i| ≤ eps ∧
    |(a.differentiated : ℝ) / (scale : ℝ) + weightedMagnitude i * Real.log ((i + 1 : ℕ) : ℝ)| ≤ eps ∧
    ‖asComplex a.rot - trueRotation (i + 1)‖ ≤ eps ∧
    ‖asComplex a.current - trueRotation (i + 1) ^ j‖ ≤ phaseError j ∧
    ‖asComplex (fixedOfReal a.weighted)‖ ≤ 145 ∧
    ‖asComplex (fixedOfReal a.differentiated)‖ ≤ 145

private def FastStateSound (rows : List FastOrbit) (j : ℕ) : Prop :=
  ∃ map : ℕ → FastOrbit, rows = (List.range 187).map map ∧ ∀ i < 187, (map i).Sound j i

private theorem widen_width {k : ℤ} (hk : k ≤ 10 ^ 7) :
    (k : ℝ) / (scale : ℝ) ≤ eps := by
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hk : (k : ℝ) ≤ ((10 ^ 7 : ℤ) : ℝ))
    scale_real_pos.le).trans_eq (by norm_num [eps, scale])

private theorem rotation_norm (n : ℕ) : ‖trueRotation n‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem fixedReal_norm_le {val : ℤ} (h : val.natAbs ≤ (145 * scale).toNat) :
    ‖asComplex (fixedOfReal val)‖ ≤ (145 : ℝ) := by
  have hv : ‖asComplex (fixedOfReal val)‖ = |(val : ℝ) / (scale : ℝ)| :=
    (congrArg norm (asComplex_real val)).trans ((Complex.norm_real _).trans (Real.norm_eq_abs _))
  rw [hv, abs_div, abs_of_nonneg scale_real_pos.le]
  apply (div_le_iff₀ scale_real_pos).2
  have hNat : ((val.natAbs : ℕ) : ℤ) ≤ (((145 * scale : ℤ).toNat : ℕ) : ℤ) := by exact_mod_cast h
  rw [Int.natCast_natAbs, Int.toNat_of_nonneg (mul_nonneg (by norm_num) scale_pos.le)] at hNat
  exact_mod_cast hNat

set_option maxHeartbeats 1500000 in
private theorem fastState_initial {j : ℕ} (hj : j < 1024)
    (hQuality : computedBasis.all Basis.WidthOK = true) :
    FastStateSound (computedBasis.map (initialFastOrbit j)) j := by
  refine ⟨fun i => initialFastOrbit j (basis i), by simp only [computedBasis, List.map_map, Function.comp_def], ?_⟩
  intro i hi
  have hb := basis_has hi
  have hWidths : (basis i).WidthOK = true := by
    rw [List.all_eq_true] at hQuality
    exact hQuality _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  unfold Basis.WidthOK at hWidths
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hWidths
  have hWeight := (fixedReal_error hb.1).trans (widen_width hWidths.1.1.1.1)
  have hDer := (fixedReal_error hb.2.1).trans (widen_width hWidths.1.1.1.2)
  have hRot := (fixedLower_error hb.2.2).trans (widen_width hWidths.1.1.2)
  have hPhase := fixedPower_error (rotation_norm (i + 1)) hRot 10 j (by decide) hj
  refine ⟨hWeight, ?_, hRot, ?_, fixedReal_norm_le hWidths.1.2, fixedReal_norm_le hWidths.2⟩
  · simpa only [initialFastOrbit, sub_eq_add_neg, neg_mul, neg_neg] using hDer
  · refine hPhase.trans ?_
    unfold phaseError
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) eps_pos.le)

private theorem fastState_advance {rows : List FastOrbit} {j : ℕ}
    (hJ : j ≤ 997) (h : FastStateSound rows j) :
    FastStateSound (rows.map FastOrbit.advance) (j + 1) := by
  obtain ⟨map, rfl, hm⟩ := h
  refine ⟨fun i => (map i).advance, by simp only [List.map_map, Function.comp_def], ?_⟩
  intro i hi
  have hh := hm i hi
  refine ⟨hh.1, hh.2.1, hh.2.2.1, ?_, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
  let a := (map i).current
  let b := (map i).rot
  let z := trueRotation (i + 1)
  change ‖asComplex (fixedMul a b) - z ^ (j + 1)‖ ≤ phaseError (j + 1)
  rw [pow_succ]
  have hA : ‖asComplex a - z ^ j‖ ≤ phaseError j := hh.2.2.2.1
  have hB : ‖asComplex b - z‖ ≤ eps := hh.2.2.1
  have hZ : ‖z‖ = 1 := rotation_norm _
  have hNB : ‖asComplex b‖ ≤ 1 + eps := by
    have hh := triangle_norm (asComplex b) z
    linarith
  have hAup : phaseError j ≤ 1 := (phaseError_small hJ).trans (by norm_num)
  have hm1 := mul_le_mul hA hNB (norm_nonneg _) (phaseError_nonneg _)
  have hm2 := mul_le_mul_of_nonneg_right hAup eps_pos.le
  refine (approximate_mul_bound a b (z ^ j) z).trans ?_
  rw [norm_pow, hZ, one_pow, one_mul]
  unfold phaseError at *
  push_cast
  nlinarith only [hm1, hm2, hB, round_le_eps]

private noncomputable def termError : ℝ := 3 / 10 ^ (24 : ℕ)

private theorem termScale_error {a : FixedComplex} {w : ℤ} {z : ℂ} {x : ℝ}
    (hZ : ‖z‖ = 1) (hA : ‖asComplex a - z‖ ≤ 2 / 10 ^ (26 : ℕ))
    (hW : |(w : ℝ) / (scale : ℝ) - x| ≤ eps)
    (hN : ‖asComplex (fixedOfReal w)‖ ≤ 145) :
    ‖asRaw (rawScale a w) - z * (x : ℂ)‖ ≤ termError := by
  have hW' : ‖asComplex (fixedOfReal w) - (x : ℂ)‖ ≤ eps := by
    have he : asComplex (fixedOfReal w) - (x : ℂ) =
        Complex.ofReal (((w : ℝ) / (scale : ℝ)) - x) :=
      (congrArg (fun q : ℂ => q - (x : ℂ)) (asComplex_real w)).trans
        (Complex.ofReal_sub ((w : ℝ) / (scale : ℝ)) x).symm
    rw [(congrArg norm he).trans ((Complex.norm_real _).trans (Real.norm_eq_abs _))]
    exact hW
  have hB := approximate_product (asComplex a) (asComplex (fixedOfReal w)) z (x : ℂ)
  have hM := mul_le_mul hA hN (norm_nonneg _) (by positivity : 0 ≤ (2 : ℝ) / 10 ^ (26 : ℕ))
  rw [hZ, one_mul] at hB
  have hT : ((2 : ℝ) / 10 ^ (26 : ℕ)) * 145 + eps ≤ termError := by
    norm_num [eps, scale, termError]
  rw [rawScale_value]
  linarith only [hB, hM, hW', hT]

private theorem fastFold_error (N : ℕ) (rows : ℕ → FastOrbit) (left right : ℕ → ℂ)
    (hL : ∀ i < N, ‖asRaw (rawScale (rows i).current (rows i).weighted) - left i‖ ≤ termError)
    (hR : ∀ i < N, ‖asRaw (rawScale (rows i).current (rows i).differentiated) - right i‖ ≤ termError) :
    ‖asRaw (foldFastOrbits ((List.range N).map rows)).1 - ∑ i ∈ range N, left i‖ ≤ (N : ℝ) * termError ∧
      ‖asRaw (foldFastOrbits ((List.range N).map rows)).2 - ∑ i ∈ range N, right i‖ ≤ (N : ℝ) * termError := by
  induction N generalizing rows left right with
  | zero => simp [foldFastOrbits, asRaw_zero]
  | succ N ih =>
    have h := ih (fun i => rows (i + 1)) (fun i => left (i + 1)) (fun i => right (i + 1))
      (fun i hi => hL (i + 1) (by omega)) (fun i hi => hR (i + 1) (by omega))
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ', sum_range_succ']
    simp only [foldFastOrbits, Function.comp_def, asRaw_add, Nat.cast_add, Nat.cast_one]
    have hx (a b f g : ℂ) : a + b - (g + f) = (a - f) + (b - g) := by ring
    constructor
    · rw [hx]
      refine (norm_add_le _ _).trans ((add_le_add (hL 0 (by omega)) h.1).trans_eq ?_)
      ring
    · rw [hx]
      refine (norm_add_le _ _).trans ((add_le_add (hR 0 (by omega)) h.2).trans_eq ?_)
      ring

set_option maxHeartbeats 900000 in
private theorem fastMoment_boxes {rows : List FastOrbit} {j : ℕ}
    (hj : j < 997) (h : FastStateSound rows j) :
    (fixedBox (fixedRound (foldFastOrbits rows).1) (10 ^ 21)).Has (Accelerated.etaApprox (samplePoint (j : ℝ))) ∧
      (fixedBox (fixedRound (foldFastOrbits rows).2) (10 ^ 21)).Has
        (Accelerated.etaApproxDerivative (samplePoint (j : ℝ))) := by
  obtain ⟨map, rfl, hm⟩ := h
  let s := samplePoint (j : ℝ)
  have hJ : j ≤ 997 := hj.le.trans (by decide)
  have hEntry (i : ℕ) (hi : i < 187) :
      ‖asRaw (rawScale (map i).current (map i).weighted) -
          Accelerated.coefficient i * Accelerated.natPower s (i + 1)‖ ≤ termError ∧
        ‖asRaw (rawScale (map i).current (map i).differentiated) -
          Accelerated.coefficient i *
            (-Complex.log (i + 1 : ℕ) * Accelerated.natPower s (i + 1))‖ ≤ termError := by
    have hn : ‖trueRotation (i + 1) ^ j‖ = 1 := by rw [norm_pow, rotation_norm, one_pow]
    have hp := (hm i hi).2.2.2.1.trans (phaseError_small hJ)
    have hL := termScale_error hn hp (hm i hi).1 (hm i hi).2.2.2.2.1
    have hR := termScale_error hn hp
      (show |((map i).differentiated : ℝ) / (scale : ℝ) -
          (-weightedMagnitude i * Real.log ((i + 1 : ℕ) : ℝ))| ≤ eps by
        simpa only [sub_eq_add_neg, neg_mul, neg_neg] using (hm i hi).2.1)
      (hm i hi).2.2.2.2.2
    constructor
    · unfold s
      rw [natPower_on_samples j (i + 1) (by omega), coeff_complex_eq]
      convert hL using 1
      unfold weightedMagnitude
      push_cast
      ring
    · unfold s
      rw [natPower_on_samples j (i + 1) (by omega), coeff_complex_eq,
        complex_log_nat_eq_real (by omega)]
      convert hR using 1
      unfold weightedMagnitude
      push_cast
      ring
  have hS := fastFold_error 187 map _ _ (fun i hi => (hEntry i hi).1) (fun i hi => (hEntry i hi).2)
  have hBudget : 2 / (scale : ℝ) + (187 : ℝ) * termError ≤ ((10 ^ (21 : ℕ) : ℤ) : ℝ) / (scale : ℝ) := by
    norm_num [termError, scale]
  have hRounded (a : FixedComplex) (v : ℂ) (hh : ‖asRaw a - v‖ ≤ (187 : ℝ) * termError) :
      ‖asComplex (fixedRound a) - v‖ ≤ ((10 ^ (21 : ℕ) : ℤ) : ℝ) / (scale : ℝ) := by
    rw [show asComplex (fixedRound a) - v = (asComplex (fixedRound a) - asRaw a) + (asRaw a - v) by ring]
    exact (norm_add_le _ _).trans ((add_le_add (fixedRound_error a) hh).trans hBudget)
  constructor
  · apply fixedBox_has
    rw [norm_sub_rev, Accelerated.etaApprox_eq_sum]
    exact hRounded _ _ hS.1
  · apply fixedBox_has
    rw [norm_sub_rev, Accelerated.etaApproxDerivative]
    exact hRounded _ _ hS.2

private theorem fastR2_box {rows : List FastOrbit} {j : ℕ}
    (hj : j < 997) (h : FastStateSound rows j) :
    (fixedBox (rows.getD 1 default).current (10 ^ 20)).Has (trueRotation 2 ^ j) := by
  obtain ⟨map, rfl, hm⟩ := h
  have hAt : ((List.range 187).map map).getD 1 default = map 1 := by simp
  rw [hAt]
  apply fixedBox_has
  rw [norm_sub_rev]
  exact ((hm 1 (by decide)).2.2.2.1.trans (phaseError_small (by omega : j ≤ 997))).trans
    (by norm_num [scale])

private theorem evaluateFast_has {rows : List FastOrbit} {j : ℕ} {phase : Rectangle}
    (hj : j < 997) (hr : FastStateSound rows j) (hp : phase.Has (samplePhase (j : ℝ)))
    (hv : (evaluateFast j rows phase).2 = true) :
    (evaluateFast j rows phase).1.Has (weightedSample j) :=
  evaluateSampleCore_has hj (fastMoment_boxes hj hr) (fastR2_box hj hr) hp hv

set_option maxHeartbeats 900000 in
private theorem sumFastSamples_has {count start : ℕ} {rows : List FastOrbit} {phase : Rectangle}
    (hRange : start + count ≤ 997) (hRows : FastStateSound rows start)
    (hPhase : phase.Has (samplePhase (start : ℝ)))
    (hValid : (sumFastSamples phaseRotationBox count start rows phase).2 = true) :
    (sumFastSamples phaseRotationBox count start rows phase).1.Has
      (∑ i ∈ range count, weightedSample (start + i)) := by
  induction count generalizing start rows phase with
  | zero => simpa [sumFastSamples] using exactInt_has 0
  | succ count ih =>
    have hRange' : start + 1 + count ≤ 997 := by omega
    simp only [sumFastSamples, Bool.and_eq_true] at hValid
    have hs := evaluateFast_has (by omega : start < 997) hRows hPhase hValid.1
    have hp : (rTimes phase phaseRotationBox).Has (samplePhase ((start + 1 : ℕ) : ℝ)) := by
      rw [← samplePhase_succ]
      exact rTimes_has hPhase phaseRotation_has
    have hRest := ih hRange' (fastState_advance (by omega) hRows) hp hValid.2
    have h := plus_has hs hRest
    simp only [sumFastSamples, sum_range_succ', Nat.add_zero]
    have hShift :
        (∑ i ∈ range count, weightedSample (start + (i + 1))) =
          ∑ i ∈ range count, weightedSample (start + 1 + i) := by
      exact sum_congr rfl fun i _ => by rw [show start + (i + 1) = start + 1 + i by omega]
    rw [hShift, add_comm (∑ i ∈ range count, weightedSample (start + 1 + i)) (weightedSample start)]
    exact h

theorem fastBlock_has {factors : List Basis} {start count : ℕ} (hf : factors = computedBasis)
    (hQuality : factors.all Basis.WidthOK = true)
    (hRange : start + count ≤ 997) (hValid : (fastBlock factors start count).2 = true) :
    (fastBlock factors start count).1.Has (∑ i ∈ range count, weightedSample (start + i)) := by
  subst factors
  apply sumFastSamples_has hRange (fastState_initial (by omega) hQuality)
  · rw [← phasePower_eq]
    exact intervalPow_has phaseRotation_has 10 start (by norm_num; omega)
  · exact hValid

end GoldbachChebyshevEndpoint.Rounded
namespace GoldbachChebyshevEndpoint.Rounded

private def cache0 : List Basis := [
  ⟨⟨999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000⟩, ⟨-1, 1⟩, ⟨⟨999999999999999999999999999999999999996929, 1000000000000000000000000000000000000003326⟩, ⟨-3582, 3582⟩⟩⟩,
  ⟨⟨-353553390593273762200422181052424519642419, -353553390593273762200422181052424519642417⟩, ⟨245064535867136797928475430908808345322855, 245064535867136797928475430908808345322876⟩, ⟨⟨997598696589297666571889245718663561227320, 997598696589297666571889245718663561231155⟩, ⟨69259227279362684186222200303151100209300, 69259227279362684186222200303151100213440⟩⟩⟩,
  ⟨⟨192450089729875254836382926833985818549200, 192450089729875254836382926833985818549201⟩, ⟨-211428033532521325728795924181549685066524, -211428033532521325728795924181549685066503⟩, ⟨⟨993971322445336011143477420969995571087267, 993971322445336011143477420969995571091260⟩, ⟨109640367366540086491803856220234388321614, 109640367366540086491803856220234388325814⟩⟩⟩,
  ⟨⟨-125000000000000000000000000000000000000000, -124999999999999999999999999999999999999999⟩, ⟨173286795139986327354308030364544142018867, 173286795139986327354308030364544142018882⟩, ⟨⟨990406318873331167606381486795596509680916, 990406318873331167606381486795596509685089⟩, ⟨138185829721348284959071310389924813443806, 138185829721348284959071310389924813448506⟩⟩⟩,
  ⟨⟨89442719099991587856366946749251049417624, 89442719099991587856366946749251049417625⟩, ⟨-143952503110720098243732614655680690535788, -143952503110720098243732614655680690535772⟩, ⟨⟨987076480587305164739677644472250690969271, 987076480587305164739677644472250690973472⟩, ⟨160249871985531926854646932413273555735002, 160249871985531926854646932413273555739390⟩⟩⟩,
  ⟨⟨-68041381743977169394369002075163649776832, -68041381743977169394369002075163649776831⟩, ⟨121913790039132004351082450214407453651483, 121913790039132004351082450214407453651496⟩, ⟨⟨983990888596175697577370380150539663616835, 983990888596175697577370380150539663621095⟩, ⟨178218773308842375496656198438937836971688, 178218773308842375496656198438937836976166⟩⟩⟩,
  ⟨⟨53994924715603889602073790890597151545107, 53994924715603889602073790890597151545108⟩, ⟨-105069272001571185185485710796459402898443, -105069272001571185185485710796459402898432⟩, ⟨⟨981126835122638698401920598619991818245004, 981126835122638698401920598619991818249340⟩, ⟨193365284894250185473015222693968042517752, 193365284894250185473015222693968042522302⟩⟩⟩,
  ⟨⟨-44194173824159220275052772631553064955303, -44194173824159220275052772631553064955302⟩, ⟨91899200950176299223178286590803129496070, 91899200950176299223178286590803129496080⟩, ⟨⟨978457409014381322728895038034918954245806, 978457409014381322728895038034918954250179⟩, ⟨206448779954892674703971634184515751262964, 206448779954892674703971634184515751267554⟩⟩⟩,
  ⟨⟨37037037037037037037037037037037037037037, 37037037037037037037037037037037037037038⟩, ⟨-81378688049489606770018165697964867010932, -81378688049489606770018165697964867010922⟩, ⟨⟨975957979687460263318604260837154971850522, 975957979687460263318604260837154971854935⟩, ⟨217958761889424624399146150531466496657918, 217958761889424624399146150531466496662542⟩⟩⟩,
  ⟨⟨-31622776601683793319988935444327185337196, -31622776601683793319988935444327185337195⟩, ⟨72814134002118009194184609993764171875151, 72814134002118009194184609993764171875161⟩, ⟨⟨973607428162512082420309184436298972455913, 973607428162512082420309184436298972460378⟩, ⟨228229217732478053563017841112652233871830, 228229217732478053563017841112652233876496⟩⟩⟩,
  ⟨⟨27410122234342147513346551542732947801050, 27410122234342147513346551542732947801051⟩, ⟨-65726602532554545753616369677839072045359, -65726602532554545753616369677839072045350⟩, ⟨⟨971387983255497507769594666254422214576593, 971387983255497507769594666254422214581077⟩, ⟨237498181017912837123441738336581704090676, 237498181017912837123441738336581704095352⟩⟩⟩,
  ⟨⟨-24056261216234406854547865854248227318651, -24056261216234406854547865854248227318650⟩, ⟨59777563465258045636796808634880728627013, 59777563465258045636796808634880728627021⟩, ⟨⟨969284733393243350992125004087551023614776, 969284733393243350992125004087551023619364⟩, ⟨245941264554749246138619913390917744844288, 245941264554749246138619913390917744849024⟩⟩⟩,
  ⟨⟨21334622931739581616090066671423052936398, 21334622931739581616090066671423052936399⟩, ⟨-54722227380449606990486209061429031526620, -54722227380449606990486209061429031526612⟩, ⟨⟨967285123868184560561807133496127565886478, 967285123868184560561807133496127565891054⟩, ⟨253691720683413023648830721509370186522782, 253691720683413023648830721509370186527598⟩⟩⟩,
  ⟨⟨-19090088708030313191753820062839537253858, -19090088708030313191753820062839537253857⟩, ⟨50379838527932880712479273793369221509891, 50379838527932880712479273793369221509898⟩, ⟨⟨965378521692697530546768007021489046959230, 965378521692697530546768007021489046963915⟩, ⟨260853042639762826748424917329944007668136, 260853042639762826748424917329944007673192⟩⟩⟩,
  ⟨⟨17213259316477408378574512887921776048146, 17213259316477408378574512887921776048147⟩, ⟨-46614370353611136742301290147385718072970, -46614370353611136742301290147385718072963⟩, ⟨⟨963555859929117012483579767618054336715788, 963555859929117012483579767618054336720470⟩, ⟨267507205129618585356760291146607180612110, 267507205129618585356760291146607180616936⟩⟩⟩,
  ⟨⟨-15625000000000000000000000000000000000000, -15624999999999999999999999999999999999999⟩, ⟨43321698784996581838577007591136035504714, 43321698784996581838577007591136035504721⟩, ⟨⟨961809352928445073940123303187820615849853, 961809352928445073940123303187820615854640⟩, ⟨273720237869555025838260617239978352581538, 273720237869555025838260617239978352586896⟩⟩⟩,
  ⟨⟨14266801472725469030523909536242481055872, 14266801472725469030523909536242481055873⟩, ⟨-40420892309526674562433997447956812292054, -40420892309526674562433997447956812292046⟩, ⟨⟨960132269652141594969220342288973007384895, 960132269652141594969220342288973007389649⟩, ⟨279546104914068262537898805282959075288396, 279546104914068262537898805282959075293336⟩⟩⟩,
  ⟨⟨-13094570021973102303719340038978685912683, -13094570021973102303719340038978685912682⟩, ⟨37848175373304815625676013030984505520491, 37848175373304815625676013030984505520498⟩, ⟨⟨958518753034906452616506322301089383392238, 958518753034906452616506322301089383396950⟩, ⟨285029472301388531570328344969007662508600, 285029472301388531570328344969007662513480⟩⟩⟩,
  ⟨⟨12074512308976935047747872531467079388191, 12074512308976935047747872531467079388192⟩, ⟨-35552664696976666549630847082160688899717, -35552664696976666549630847082160688899710⟩, ⟨⟨956963675403747749191409583094627130586738, 956963675403747749191409583094627130591447⟩, ⟨290207725530783406742321459590680188070222, 290207725530783406742321459590680188075118⟩⟩⟩,
  ⟨⟨-11180339887498948482045868343656381177204, -11180339887498948482045868343656381177203⟩, ⟨33493305030283596822448167127751293564672, 33493305030283596822448167127751293564679⟩, ⟨⟨955462522061855465420265601318769583142431, 955462522061855465420265601318769583147230⟩, ⟨295112468281498330218076500905954371702484, 295112468281498330218076500905954371707532⟩⟩⟩,
  ⟨⟨10391328106475827679337975495981878659828, 10391328106475827679337975495981878659829⟩, ⟨-31636631577911708084297735828458627868218, -31636631577911708084297735828458627868211⟩, ⟨⟨954011296921715055583526252166073492162441, 954011296921715055583526252166073492167220⟩, ⟨299770654577373923628256280994757471902922, 299770654577373923628256280994757471907916⟩⟩⟩,
  ⟨⟨-9690941652527747013565351474265426199563, -9690941652527747013565351474265426199562⟩, ⟨29955112060981658808616841318574871616814, 29955112060981658808616841318574871616821⟩, ⟨⟨952606445480635974859579717074826826485696, 952606445480635974859579717074826826490479⟩, ⟨304205456934533178121975533710526611158896, 304205456934533178121975533710526611163858⟩⟩⟩,
  ⟨⟨9065844089438033159919542654371822155003, 9065844089438033159919542654371822155004⟩, ⟨-28425901704948421806509472034881418450780, -28425901704948421806509472034881418450774⟩, ⟨⟨951244791517667165181093755352121081975349, 951244791517667165181093755352121081980153⟩, ⟨308436941060097290726121241129289949256800, 308436941060097290726121241129289949261764⟩⟩⟩,
  ⟨⟨-8505172717997146174296125259395456222104, -8505172717997146174296125259395456222103⟩, ⟨27029896734201677919859427958119523142651, 27029896734201677919859427958119523142657⟩, ⟨⟨949923484717833210008246204496043269834614, 949923484717833210008246204496043269839445⟩, ⟨312482596605840588244791171722003244026850, 312482596605840588244791171722003244031830⟩⟩⟩
]

private def cache24 : List Basis := [
  ⟨⟨7999999999999999999999999999999999999999, 8000000000000000000000000000000000000000⟩, ⟨-25751006598945605993612149331619002232411, -25751006598945605993612149331619002232405⟩, ⟨⟨948639957057241259478099215621242473152919, 948639957057241259478099215621242473157729⟩, ⟨316357759308090085506554894910268715984170, 316357759308090085506554894910268715989154⟩⟩⟩,
  ⟨⟨-7542928274545539689390864066601748505272, -7542928274545539689390864066601748505271⟩, ⟨24575588497841173913522133083692181664263, 24575588497841173913522133083692181664269⟩, ⟨⟨947391886259413162123423494642361815782165, 947391886259413162123423494642361815787017⟩, ⟨320075950127202081383897389161626531032092, 320075950127202081383897389161626531037100⟩⟩⟩,
  ⟨⟨7127781101106490919866034327184659946266, 7127781101106490919866034327184659946267⟩, ⟨-23492003725835702858755102686838853896282, -23492003725835702858755102686838853896276⟩, ⟨⟨946177164996710505798365976284205869907218, 946177164996710505798365976284205869912070⟩, ⟨323649150221018908202156346307305169421562, 323649150221018908202156346307305169426654⟩⟩⟩,
  ⟨⟨-6749365589450486200259223861324643943139, -6749365589450486200259223861324643943138⟩, ⟨22490266457988233873572649944464460848495, 22490266457988233873572649944464460848501⟩, ⟨⟨944993874789237460374084500216339555149711, 944993874789237460374084500216339555154617⟩, ⟨327088025783309580645569537260714884103452, 327088025783309580645569537260714884108670⟩⟩⟩,
  ⟨⟨6403287523346615970571593925731664157306, 6403287523346615970571593925731664157307⟩, ⟨-21561763375569476909338651263511648059123, -21561763375569476909338651263511648059117⟩, ⟨⟨943840263768228251572745834756845550971884, 943840263768228251572745834756845550976800⟩, ⟨330402113325446694838493084464734346049776, 330402113325446694838493084464734346054842⟩⟩⟩,
  ⟨⟨-6085806194501845705077442031120023710587, -6085806194501845705077442031120023710586⟩, ⟨20699028094043003497188065237039097673161, 20699028094043003497188065237039097673167⟩, ⟨⟨942714727637327655062126379201040849115054, 942714727637327655062126379201040849119943⟩, ⟨333599973464745853973644470425817123297414, 333599973464745853973644470425817123302532⟩⟩⟩,
  ⟨⟨5793719420218545184307462329779968283534, 5793719420218545184307462329779968283535⟩, ⟨-19895558355407584273093568909381339467278, -19895558355407584273093568909381339467272⟩, ⟨⟨941615793295001156296210488911526370504165, 941615793295001156296210488911526370509474⟩, ⟨336689319428795744312818789806078319166976, 336689319428795744312818789806078319172556⟩⟩⟩,
  ⟨⟨-5524271728019902534381596578944133119413, -5524271728019902534381596578944133119412⟩, ⟨19145666864620062338162143039750651978345, 19145666864620062338162143039750651978351⟩, ⟨⟨940542104683243866147188885550878851619189, 940542104683243866147188885550878851624318⟩, ⟨339677125102668543989081062265418632703248, 339677125102668543989081062265418632708630⟩⟩⟩,
  ⟨⟨5275080483505995096281553230687722055298, 5275080483505995096281553230687722055299⟩, ⟨-18444358797922968428978871867036968023558, -18444358797922968428978871867036968023552⟩, ⟨⟨939492410508285770452982341726381737581375, 939492410508285770452982341726381737586436⟩, ⟨342569716404311857903719593943232157071992, 342569716404311857903719593943232157077216⟩⟩⟩,
  ⟨⟨-5044076033603201099372104565350850412216, -5044076033603201099372104565350850412215⟩, ⟨17787230608060790735308971920153638942341, 17787230608060790735308971920153638942347⟩, ⟨⟨938465553542996515343828047519345126579843, 938465553542996515343828047519345126584759⟩, ⟨345372848980977571873861723346325944597864, 345372848980977571873861723346325944602998⟩⟩⟩,
  ⟨⟨4829452884162951871483533299233973100747, 4829452884162951871483533299233973100748⟩, ⟨-17170385949763208851320787424996297908798, -17170385949763208851320787424996297908792⟩, ⟨⟨937460461271865929590164374332116376942993, 937460461271865929590164374332116376947986⟩, ⟨348091774611151016721534591957903550983988, 348091774611151016721534591957903550989172⟩⟩⟩,
  ⟨⟨-4629629629629629629629629629629629629630, -4629629629629629629629629629629629629629⟩, ⟨16590365455815324081597012577599095117802, 16590365455815324081597012577599095117808⟩, ⟨⟨936476137680582904963555441040636763051786, 936476137680582904963555441040636763056782⟩, ⟨350731298225376417631533028205557120275834, 350731298225376417631533028205557120280966⟩⟩⟩,
  ⟨⟨4443215873117764564645496161579303916789, 4443215873117764564645496161579303916790⟩, ⟨-16044087785986083628944098971508462490676, -16044087785986083628944098971508462490670⟩, ⟨⟨935511656025501357578516171551714365359618, 935511656025501357578516171551714365364617⟩, ⟨353295827091722142636410338876702697811946, 353295827091722142636410338876702697817086⟩⟩⟩,
  ⟨⟨-4268984766599014162223124917904601264014, -4268984766599014162223124917904601264013⟩, ⟨15528799903063349203902825827817626538857, 15528799903063349203902825827817626538863⟩, ⟨⟨934566152445319056384514774454887707451228, 934566152445319056384514774454887707456266⟩, ⟨355789413422536592942493984983260152151394, 355789413422536592942493984983260152156608⟩⟩⟩,
  ⟨⟨4105850097566336755980863327376590704189, 4105850097566336755980863327376590704190⟩, ⟨-15042034942201698076721058063787028493606, -15042034942201698076721058063787028493601⟩, ⟨⟨933638820299380980136500041705635624443559, 933638820299380980136500041705635624448649⟩, ⟨358215791430221833346131755409968705552360, 358215791430221833346131755409968705557778⟩⟩⟩,
  ⟨⟨-3952847075210474164998616930540898167150, -3952847075210474164998616930540898167149⟩, ⟨14581576360998283654351828242522844574985, 14581576360998283654351828242522844574991⟩, ⟨⟨932728905135148074363038276174047244681265, 932728905135148074363038276174047244686264⟩, ⟨360578409677268314609558472487571281718206, 360578409677268314609558472487571281723368⟩⟩⟩,
  ⟨⟨3809116143624538183514704149090906165687, 3809116143624538183514704149090906165688⟩, ⟨-14145427309796519216240220330178387539258, -14145427309796519216240220330178387539252⟩, ⟨⟨931835700202323158227582231735531647172157, 931835700202323158227582231735531647177293⟩, ⟨362880459419415578446366845793194844087144, 362880459419415578446366845793194844092388⟩⟩⟩,
  ⟨⟨-3673889284811712149073677684857140962418, -3673889284811712149073677684857140962417⟩, ⟨13731784360777549132920935218414432599430, 13731784360777549132920935218414432599436⟩, ⟨⟨930958542443510720349435694981011150531739, 930958542443510720349435694981011150536817⟩, ⟨365124899522689425481132738609494713665562, 365124899522689425481132738609494713670822⟩⟩⟩,
  ⟨⟨3546478379828015496129859382171985737115, 3546478379828015496129859382171985737116⟩, ⟨-13339014892513849704172967664581060489300, -13339014892513849704172967664581060489294⟩, ⟨⟨930096808901590886420775314966871468277405, 930096808901590886420775314966871468282480⟩, ⟨367314478439221782908473823171678194952000, 367314478439221782908473823171678194957204⟩⟩⟩,
  ⟨⟨-3426265279292768439168318942841618475132, -3426265279292768439168318942841618475131⟩, ⟨12965637552953750239125306763459113423571, 12965637552953750239125306763459113423577⟩, ⟨⟨929249913492595086737777170975456369187222, 929249913492595086737777170975456369192467⟩, ⟨369451753648571206462906796363737105467962, 369451753648571206462906796363737105473264⟩⟩⟩,
  ⟨⟨3312693299999688439124701731453742571023, 3312693299999688439124701731453742571024⟩, ⟨-12610305325222270792070340787451627135845, -12610305325222270792070340787451627135840⟩, ⟨⟨928417304100089607991823371020951079634027, 928417304100089607991823371020951079639089⟩, ⟨371539108907153589800139449317186283247312, 371539108907153589800139449317186283252522⟩⟩⟩,
  ⟨⟨-3205259916410807249085329076855372923061, -3205259916410807249085329076855372923060⟩, ⟨12271790802477592975159847804012598108222, 12271790802477592975159847804012598108228⟩, ⟨⟨927598459953150290269478442587662662801018, 927598459953150290269478442587662662806255⟩, ⟨373578769595575167493060811318147783097308, 373578769595575167493060811318147783102950⟩⟩⟩,
  ⟨⟨3103510457402011826589348777313195545704, 3103510457402011826589348777313195545705⟩, ⟨-11948973344448442776283523946917120042895, -11948973344448442776283523946917120042889⟩, ⟨⟨926792889255146319632272608329082533805109, 926792889255146319632272608329082533810159⟩, ⟨375572816409944783367152607698866005770932, 375572816409944783367152607698866005776148⟩⟩⟩,
  ⟨⟨-3007032652029300856818483231781028414832, -3007032652029300856818483231781028414831⟩, ⟨11640827842368865694686765843383468327588, 11640827842368865694686765843383468327593⟩, ⟨⟨926000127034904711439429730418599974664393, 926000127034904711439429730418599974669570⟩, ⟨377523197606902477543426924201139409560348, 377523197606902477543426924201139409565656⟩⟩⟩
]

private def cache48 : List Basis := [
  ⟨⟨2915451895043731778425655976676384839650, 2915451895043731778425655976676384839651⟩, ⟨-11346414863296287493325671973429619414798, -11346414863296287493325671973429619414792⟩, ⟨⟨925219733195530922076464160072786245427385, 925219733195530922076464160072786245432581⟩, ⟨379431739981766122053699609676488872134104, 379431739981766122053699609676488872139618⟩⟩⟩,
  ⟨⟨-2828427124746190097603377448419396157140, -2828427124746190097603377448419396157139⟩, ⟨11064871981184080373478054996706681798007, 11064871981184080373478054996706681798013⟩, ⟨⟨924451290739322263951444147494990325545262, 924451290739322263951444147494990325550445⟩, ⟨381300158733773750027809580354866545187356, 381300158733773750027809580354866545192644⟩⟩⟩,
  ⟨⟨2745647223584332948096655060118133517403, 2745647223584332948096655060118133517404⟩, ⟨-10795406132107258242835623343128582889972, -10795406132107258242835623343128582889967⟩, ⟨⟨923694404149917335178405857916108720134360, 923694404149917335178405857916108720139481⟩, ⟨383130066351009806576424157617963296476030, 383130066351009806576424157617963296481352⟩⟩⟩,
  ⟨⟨-2666827866467447702011258333927881617050, -2666827866467447702011258333927881617049⟩, ⟨10537286855917412256407168197973907855173, 10537286855917412256407168197973907855178⟩, ⟨⟨922948697915148871760946361529620228903708, 922948697915148871760946361529620228908960⟩, ⟨384922980629542658456774266863122046438084, 384922980629542658456774266863122046443696⟩⟩⟩,
  ⟨⟨2591708753748849509112603236570677391875, 2591708753748849509112603236570677391876⟩, ⟨-10289840307291304629771879535163605102016, -10289840307291304629771879535163605102011⟩, ⟨⟨922213815176069071454574460797894000653582, 922213815176069071454574460797894000658744⟩, ⟨386680331925996870697139302061166757836476, 386680331925996870697139302061166757841816⟩⟩⟩,
  ⟨⟨-2520051175702858125717370447228283325068, -2520051175702858125717370447228283325067⟩, ⟨10052443936404244223905717673802727017207, 10052443936404244223905717673802727017213⟩, ⟨⟨921489416489345096295318280253843991968467, 921489416489345096295318280253843991973736⟩, ⟨388403469729772483330601107600734565288628, 388403469729772483330601107600734565294072⟩⟩⟩,
  ⟨⟨2451635863502698495441784277950648945778, 2451635863502698495441784277950648945779⟩, ⟨-9824521753920428059248334611279746138444, -9824521753920428059248334611279746138438⟩, ⟨⟨920775178691719379348664426842945056729197, 920775178691719379348664426842945056734443⟩, ⟨390093668630025635064858289390971423062910, 390093668630025635064858289390971423068290⟩⟩⟩,
  ⟨⟨-2386261088503789148969227507854942156733, -2386261088503789148969227507854942156732⟩, ⟨9605540107144225232010259809867224113942, 9605540107144225232010259809867224113947⟩, ⟨⟨920070793856528970736360155358154452459477, 920070793856528970736360155358154452464695⟩, ⟨391752133743029626399649663724674346490784, 391752133743029626399649663724674346496320⟩⟩⟩,
  ⟨⟨2323740977307094397425880211433092354023, 2323740977307094397425880211433092354024⟩, ⟨-9395003904420544636037254696687792228327, -9395003904420544636037254696687792228321⟩, ⟨⟨919375968333409292702434908198919931214303, 919375968333409292702434908198919931219459⟩, ⟨393380005657387210135003481081648474326450, 393380005657387210135003481081648474331804⟩⟩⟩,
  ⟨⟨-2263904014822802700850597808311035376148, -2263904014822802700850597808311035376147⟩, ⟨9192453233535226545184624699286721278173, 9192453233535226545184624699286721278178⟩, ⟨⟨918690421863294556300928480453097715504686, 918690421863294556300928480453097715509873⟩, ⟨394978364947552386194311402436661495197598, 394978364947552386194311402436661495202942⟩⟩⟩,
  ⟨⟨2206591711539387582812320316498526995996, 2206591711539387582812320316498526995997⟩, ⟨-8997460327213861070915883755614585627464, -8997460327213861070915883755614585627458⟩, ⟨⟨918013886761690133446262967389533055919064, 918013886761690133446262967389533055924266⟩, ⟨396548236300068247768049975072532224301626, 396548236300068247768049975072532224306976⟩⟩⟩,
  ⟨⟨-2151657414559676047321814110990222006019, -2151657414559676047321814110990222006018⟩, ⟨8809626835067273834127984257428295047196, 8809626835067273834127984257428295047202⟩, ⟨⟨917346107163948625225112974381767069360367, 917346107163948625225112974381767069365652⟩, ⟨398090592291690918296705797434934668134796, 398090592291690918296705797434934668140212⟩⟩⟩,
  ⟨⟨2098965244801573338922258192894141739738, 2098965244801573338922258192894141739739⟩, ⟨-8628581366662923992717050934173521503307, -8628581366662923992717050934173521503301⟩, ⟨⟨916686838326945836696407155121566897447375, 916686838326945836696407155121566897452608⟩, ⟨399606356854026867238764400338140292492218, 399606356854026867238764400338140292497650⟩⟩⟩,
  ⟨⟨-2048389145164362908346783155258066561832, -2048389145164362908346783155258066561831⟩, ⟨8453977274960963688166748838237045771112, 8453977274960963688166748838237045771118⟩, ⟨⟨916035845982137779831118122661926363727768, 916035845982137779831118122661926363733081⟩, ⟨401096408455360208212096440203692362655888, 401096408455360208212096440203692362661378⟩⟩⟩,
  ⟨⟨1999812026503847763039770032985079686855, 1999812026503847763039770032985079686856⟩, ⟨-8285490653263515817690975313011453880337, -8285490653263515817690975313011453880331⟩, ⟨⟨915392905735495761323266027136001465636158, 915392905735495761323266027136001465641450⟩, ⟨402561583026902569975908470466907690883268, 402561583026902569975908470466907690888668⟩⟩⟩,
  ⟨⟨-1953125000000000000000000000000000000000, -1953124999999999999999999999999999999999⟩, ⟨8122818522186859094733188923338006657130, 8122818522186859094733188923338006657136⟩, ⟨⟨914757802510272609101643438281278272039528, 914757802510272609101643438281278272044845⟩, ⟨404002676657688859790891751083040581134780, 404002676657688859790891751083040581140412⟩⟩⟩,
  ⟨⟨1908226685987822402927009048592608551747, 1908226685987822402927009048592608551748⟩, ⟨-7965677186062705163322956815722206579102, -7965677186062705163322956815722206579096⟩, ⟨⟨914130330028956889861699040715582602749061, 914130330028956889861699040715582602754299⟩, ⟨405420448079706948356377801660873839026092, 405420448079706948356377801660873839031482⟩⟩⟩,
  ⟨⟨-1865022590595950495973343335230955084597, -1865022590595950495973343335230955084596⟩, ⟨7813800740676732839611571886072671568334, 7813800740676732839611571886072671568340⟩, ⟨⟨913510290331130212832815861965902353399765, 913510290331130212832815861965902353404956⟩, ⟨406815620962536523866194645145058242600816, 406815620962536523866194645145058242606156⟩⟩⟩,
  ⟨⟨1823424542631421245255893010633532960320, 1823424542631421245255893010633532960321⟩, ⟨-7666939716418684855945552085390718005271, -7666939716418684855945552085390718005266⟩, ⟨⟨912897493324261117568999680298130309197560, 912897493324261117568999680298130309202851⟩, ⟨408188886034738368992990965497136130996152, 408188886034738368992990965497136131001620⟩⟩⟩,
  ⟨⟨-1783350184090683628815488692030310131985, -1783350184090683628815488692030310131984⟩, ⟨7524859842797867904735366553738628968444, 7524859842797867904735366553738628968450⟩, ⟨⟨912291756364752534031841830791883268526983, 912291756364752534031841830791883268532288⟩, ⟨409540903047442874478873817304358211187198, 409540903047442874478873817304358211192676⟩⟩⟩,
  ⟨⟨1744722508489408706696967600274625500993, 1744722508489408706696967600274625500994⟩, ⟨-7387340921912252507674163448296684564559, -7387340921912252507674163448296684564553⟩, ⟨⟨911692903866812640542177711689655434031905, 911692903866812640542177711689655434037181⟩, ⟨410872302594003925664729036257487220905862, 410872302594003925664729036257487220911250⟩⟩⟩,
  ⟨⟨-1707469441906276628526881685275892835496, -1707469441906276628526881685275892835495⟩, ⟨7254175799883490631843752805269202265456, 7254175799883490631843752805269202265462⟩, ⟨⟨911100766936944817679979153490678498727899, 911100766936944817679979153490678498733150⟩, ⟨412183687798184173782110079149764377153488, 412183687798184173782110079149764377158864⟩⟩⟩,
  ⟨⟨1671523462244863842617365583456206314542, 1671523462244863842617365583456206314543⟩, ⟨-7125169426513610044634654418934998785093, -7125169426513610044634654418934998785088⟩, ⟨⟨910515183032054504794116681707596291972956, 910515183032054504794116681707596291978238⟩, ⟨413475635882096787424606906765984197033594, 413475635882096787424606906765984197039038⟩⟩⟩,
  ⟨⟨-1636821252746637787964917504872335739086, -1636821252746637787964917504872335739085⟩, ⟨7000137994506961193287977840991658980086, 7000137994506961193287977840991658980092⟩, ⟨⟨909935995639351893877408931562996694783644, 909935995639351893877408931562996694788926⟩, ⟨414748699624026996382296614816065993094772, 414748699624026996382296614816065993100192⟩⟩⟩
]

private def cache72 : List Basis := [
  ⟨⟨1603303386248363889636263525284238400186, 1603303386248363889636263525284238400187⟩, ⟨-6878908150554478420855985133040342501376, -6878908150554478420855985133040342501371⟩, ⟨⟨909363053976391968341295105926490718774675, 909363053976391968341295105926490718779930⟩, ⟨416003408715276788097850046421363344404404, 416003408715276788097850046421363344409846⟩⟩⟩,
  ⟨⟨-1570914037078638928365499184632891459465, -1570914037078638928365499184632891459464⟩, ⟨6761316271414610639697133590608889246010, 6761316271414610639697133590608889246016⟩, ⟨⟨908796212709739528747272831827706326081403, 908796212709739528747272831827706326086798⟩, ⟨417240271024303052031266959373271427189856, 417240271024303052031266959373271427195576⟩⟩⟩,
  ⟨⟨1539600717839002038691063414671886548393, 1539600717839002038691063414671886548394⟩, ⟨-6647207798861862289158761538722763617822, -6647207798861862289158761538722763617817⟩, ⟨⟨908235331690878395340442177032622671506840, 908235331690878395340442177032622671512159⟩, ⟨418459773775640353816659896357365078437248, 418459773775640353816659896357365078442752⟩⟩⟩,
  ⟨⟨-1509314038622116880968484066433384923524, -1509314038622116880968484066433384923523⟩, ⟨6536436628023012754779323623174409147572, 6536436628023012754779323623174409147578⟩, ⟨⟨907680275708102560501065333180961071750483, 907680275708102560501065333180961071755814⟩, ⟨419662384650403139762872195818615596340898, 419662384650403139762872195818615596346458⟩⟩⟩,
  ⟨⟨1480007486488804530343462355779441653040, 1480007486488804530343462355779441653041⟩, ⟨-6428864544194111862577468727962748194716, -6428864544194111862577468727962748194711⟩, ⟨⟨907130914253234106795698826866486867512578, 907130914253234106795698826866486867517838⟩, ⟨420848552814538772329300184166266426486084, 420848552814538772329300184166266426491510⟩⟩⟩,
  ⟨⟨-1451637223262302244372788087928871460253, -1451637223262302244372788087928871460252⟩, ⟨6324360703738041735227272022597642326942, 6324360703738041735227272022597642326948⟩, ⟨⟨906587121302109459986816365401101276548064, 906587121302109459986816365401101276553579⟩, ⟨422018709880443888117912019787908253706388, 422018709880443888117912019787908253712042⟩⟩⟩,
  ⟨⟨1424161899906359373512488651723878836256, 1424161899906359373512488651723878836257⟩, ⟨-6222801155111195184172658100104485220729, -6222801155111195184172658100104485220723⟩, ⟨⟨906048775107863113585047910329318999984926, 906048775107863113585047910329318999990335⟩, ⟨423173270807054744353525865898648808040182, 423173270807054744353525865898648808045868⟩⟩⟩,
  ⟨⟨-1397542485937368560255733542957047647151, -1397542485937368560255733542957047647150⟩, ⟨6124068396465897670553719677942812601545, 6124068396465897670553719677942812601551⟩, ⟨⟨905515758006117314763282038108400466838796, 905515758006117314763282038108400466844217⟩, ⟨424312634743071003653183953248621088461064, 424312634743071003653183953248621088466648⟩⟩⟩,
  ⟨⟨1371742112482853223593964334705075445816, 1371742112482853223593964334705075445817⟩, ⟨-6028050966628859760742086347997397556369, -6028050966628859760742086347997397556363⟩, ⟨⟨904987956231258199870134617313843871748239, 904987956231258199870134617313843871753507⟩, ⟨425437185817566131485051171662389286124594, 425437185817566131485051171662389286130008⟩⟩⟩,
  ⟨⟨-1346725927742031027152559215791800477849, -1346725927742031027152559215791800477848⟩, ⟨5934643066570615897370471157203727248197, 5934643066570615897370471157203727248203⟩, ⟨⟨904465259743044271638958642251472023960441, 904465259743044271638958642251472023965929⟩, ⟨426547293881871274092687889366275754081326, 426547293881871274092687889366275754087080⟩⟩⟩,
  ⟨⟨1322460963731209011749982015486815095093, 1322460963731209011749982015486815095094⟩, ⟨-5843744208761290271910813545233086057537, -5843744208761290271910813545233086057531⟩, ⟨⟨903947562062852593233061671443817517378126, 903947562062852593233061671443817517383479⟩, ⟨427643315206288778437571156724437792226764, 427643315206288778437571156724437792232300⟩⟩⟩,
  ⟨⟨-1298916013309478459917246936997734832479, -1298916013309478459917246936997734832478⟩, ⟨5755258892058222292021129499437199132560, 5755258892058222292021129499437199132566⟩, ⟨⟨903434760118922234455965141094281328797440, 903434760118922234455965141094281328802821⟩, ⟨428725593134892565509710896004816340022616, 428725593134892565509710896004816340028112⟩⟩⟩,
  ⟨⟨1276061516580330423529726544188621890276, 1276061516580330423529726544188621890277⟩, ⟨-5669096299994543739969908793068406386107, -5669096299994543739969908793068406386102⟩, ⟨⟨902926754100003874246169945328721124448159, 902926754100003874246169945328721124453507⟩, ⟨429794458701401985477669454462463240402576, 429794458701401985477669454462463240408084⟩⟩⟩,
  ⟨⟨-1253869455853935066592268263113868932702, -1253869455853935066592268263113868932701⟩, ⟨5585170020537832637928492672326064566832, 5585170020537832637928492672326064566838⟩, ⟨⟨902423447316869513987471509797303094656324, 902423447316869513987471509797303094661709⟩, ⟨430850231208870575878128384091001625156274, 430850231208870575878128384091001625161746⟩⟩⟩,
  ⟨⟨1232313258434246934278567253576503763149, 1232313258434246934278567253576503763150⟩, ⟨-5503397785567187548170764689098826511441, -5503397785567187548170764689098826511435⟩, ⟨⟨901924746071177409780247723030310112071548, 901924746071177409780247723030310112076918⟩, ⟨431893218775708667089134695925453381611992, 431893218775708667089134695925453381617540⟩⟩⟩,
  ⟨⟨-1211367706565968376695668934283178274946, -1211367706565968376695668934283178274945⟩, ⟨5423701228477843610170914464144898939668, 5423701228477843610170914464144898939674⟩, ⟨⟨901430559531224964878279532350648237788937, 901430559531224964878279532350648237794311⟩, ⟨432923718850356690211100612987304717534556, 432923718850356690211100612987304717540108⟩⟩⟩,
  ⟨⟨1191008853939730313258510336778517954422, 1191008853939730313258510336778517954423⟩, ⟨-5346005658466867447902433332596701866312, -5346005658466867447902433332596701866306⟩, ⟨⟨900940799614156772217410793036676611695289, 900940799614156772217410793036676611700813⟩, ⟨433942018696742263838266422199341860981750, 433942018696742263838266422199341860987530⟩⟩⟩,
  ⟨⟨-1171213948210510863703293905345451308786, -1171213948210510863703293905345451308785⟩, ⟨5270239850183347032984904189989996783711, 5270239850183347032984904189989996783717⟩, ⟨⟨900455380874226562182648774969138574971195, 900455380874226562182648774969138574976672⟩, ⟨434948395852486823174106516873210504979396, 434948395852486823174106516873210504985162⟩⟩⟩,
  ⟨⟨1151961359035075050299023772519293008398, 1151961359035075050299023772519293008399⟩, ⟨-5196335847543438553895451542365534429795, -5196335847543438553895451542365534429789⟩, ⟨⟨899974220396740761993341011603152900891087, 899974220396740761993341011603152900896483⟩, ⟨435943118561675066852176391997119860542882, 435943118561675066852176391997119860548394⟩⟩⟩,
  ⟨⟨-1133230511179754144989942831796477769376, -1133230511179754144989942831796477769375⟩, ⟨5124228780616057061647055127884237188827, 5124228780616057061647055127884237188833⟩, ⟨⟨899497237697337952080751648489859643717684, 899497237697337952080751648489859643723041⟩, ⟨436926446183861372602936649493561978132160, 436926446183861372602936649493561978137636⟩⟩⟩,
  ⟨⟨1115001822290779858453003936574478342456, 1115001822290779858453003936574478342457⟩, ⟨-5053856694580145534392295613114324386239, -5053856694580145534392295613114324386233⟩, ⟨⟨899024354626282928692176946446644408370027, 899024354626282928692176946446644408375632⟩, ⟨437898629580860269709757588708599390671258, 437898629580860269709757588708599390677314⟩⟩⟩,
  ⟨⟨-1097256644956163199202001035632108804171, -1097256644956163199202001035632108804170⟩, ⟨4985160389840426450986278332534028767770, 4985160389840426450986278332534028767776⟩, ⟨⟨898555495277476545879478582587530870174786, 898555495277476545879478582587530870180375⟩, ⟨438859911482751890753934918223391951015038, 438859911482751890753934918223391951020914⟩⟩⟩,
  ⟨⟨1079977212721214837322815867024886459750, 1079977212721214837322815867024886459751⟩, ⟨-4918083272466301889817845062733925853708, -4918083272466301889817845062733925853702⟩, ⟨⟨898090585901903189722809863177898412914041, 898090585901903189722809863177898412919542⟩, ⟨439810526834427017496226992427365233637856, 439810526834427017496226992427365233643638⟩⟩⟩,
  ⟨⟨-1063146589749643271787015657424432027763, -1063146589749643271787015657424432027762⟩, ⟨4852571214188981911979193704929764322354, 4852571214188981911979193704929764322360⟩, ⟨⟨897629554825256791438101281940485935050911, 897629554825256791438101281940485935056485⟩, ⟨440750703123898955001204538640028450122446, 440750703123898955001204538640028450128262⟩⟩⟩
]

private def cache96 : List Basis := [
  ⟨⟨1046748623849091797401021512904413272579, 1046748623849091797401021512904413272580⟩, ⟨-4788572421255748137220155511502822746712, -4788572421255748137220155511502822746706⟩, ⟨⟨897172332369503856759497316609347187580973, 897172332369503856759497316609347187586369⟩, ⟨441680660693520180030830779809965252622918, 441680660693520180030830779809965252628472⟩⟩⟩,
  ⟨⟨-1030767902604296682800064667791325130153, -1030767902604296682800064667791325130152⟩, ⟨4726037311498175804841804733870329177678, 4726037311498175804841804733870329177684⟩, ⟨⟨896718850778158205674568771873204300354217, 896718850778158205674568771873204300359602⟩, ⟨442600613035159765777491174748670392768564, 442600613035159765777491174748670392774102⟩⟩⟩,
  ⟨⟨1015189712383042500494316723804923992631, 1015189712383042500494316723804923992632⟩, ⟨-4664918399023743706546046843422047721031, -4664918399023743706546046843422047721025⟩, ⟨⟨896269044145057095842944958926844676084358, 896269044145057095842944958926844676089751⟩, ⟨443510767070322312762327939503443128101410, 443510767070322312762327939503443128106994⟩⟩⟩,
  ⟨⟨-1000000000000000000000000000000000000000, -999999999999999999999999999999999999999⟩, ⟨4605170185988091368035982909368728415197, 4605170185988091368035982909368728415203⟩, ⟨⟨895822848346442250389465313960381420591915, 895822848346442250389465313960381420597337⟩, ⟨444411323416119910477598400154615802827312, 444411323416119910477598400154615802832916⟩⟩⟩,
  ⟨⟨985185336841573401648785894790665247225, 985185336841573401648785894790665247226⟩, ⟨-4546749060948712523159725953968912071295, -4546749060948712523159725953968912071289⟩, ⟨⟨895380200976162121841095628029303728457118, 895380200976162121841095628029303728462501⟩, ⟨445302476637944971663625537222230522375968, 445302476637944971663625537222230522381474⟩⟩⟩,
  ⟨⟨-970732885271249322699287381494579076375, -970732885271249322699287381494579076374⟩, ⟨4489613203340527534747372001700883234921, 4489613203340527534747372001700883234927⟩, ⟨⟨894941041283823585471664343778857881308468, 894941041283823585471664343778857881313860⟩, ⟨446184415489633130277506490692411689584824, 446184415489633130277506490692411689590358⟩⟩⟩,
  ⟨⟨956630367149799176986381385515682381334, 956630367149799176986381385515682381335⟩, ⟨-4433722493649933735658419442867529141427, -4433722493649933735658419442867529141421⟩, ⟨⟨894505310115732245924692959445202879030729, 894505310115732245924692959445202879036237⟩, ⟨447057323141851332486457024257654038353024, 447057323141851332486457024257654038358668⟩⟩⟩,
  ⟨⟨-942866034318192461173858008325218563159, -942866034318192461173858008325218563158⟩, ⟨4379038428896930220160702727329413804732, 4379038428896930220160702727329413804738⟩, ⟨⟨894072949858470732199680595051377918096883, 894072949858470732199680595051377918102411⟩, ⟨447921377399396377511577397472428863098712, 447921377399396377511577397472428863104510⟩⟩⟩,
  ⟨⟨929428640903364932718461558323904942470, 929428640903364932718461558323904942471⟩, ⟨-4325524043065055311165388725100995655421, -4325524043065055311165388725100995655415⟩, ⟨⟨893643904384973812930202793441449716261927, 893643904384973812930202793441449716267356⟩, ⟨448776750908043120301830082936618178446360, 448776750908043120301830082936618178451920⟩⟩⟩,
  ⟨⟨-916307417318173755410944238536627801593, -916307417318173755410944238536627801592⟩, ⟨4273143832146432082551438883493677210210, 4273143832146432082551438883493677210216⟩, ⟨⟨893218119002967945534862694771381631920830, 893218119002967945534862694771381631926272⟩, ⟨449623611351539003609535209602891613791008, 449623611351539003609535209602891613796622⟩⟩⟩,
  ⟨⟨903492045837068780656703593556380240047, 903492045837068780656703593556380240048⟩, ⟨-4221863683494433217797428939315328671403, -4221863683494433217797428939315328671397⟩, ⟨⟨892795540405651033201396099678024843472285, 892795540405651033201396099678024843477859⟩, ⟨450462121639302246625019951001573752019664, 450462121639302246625019951001573752025316⟩⟩⟩,
  ⟨⟨-890972637638311364983254290898082493284, -890972637638311364983254290898082493283⟩, ⟨4171650809199569521073918136306227773836, 4171650809199569521073918136306227773842⟩, ⟨⟨892376116624495751933767651186587346112915, 892376116624495751933767651186587346118380⟩, ⟨451292440085344612092783142322028811225228, 451292440085344612092783142322028811230874⟩⟩⟩,
  ⟨⟨878739711212065497833326657903210813760, 878739711212065497833326657903210813761⟩, ⟨-4122473683225372795201279728634112037510, -4122473683225372795201279728634112037504⟩, ⟨⟨891959796984066870920158305028289727350632, 891959796984066870920158305028289727356092⟩, ⟨452114720578905959779273295069853890166432, 452114720578905959779273295069853890172044⟩⟩⟩,
  ⟨⟨-866784172041447559497069019570196362377, -866784172041447559497069019570196362376⟩, ⟨4074301982060460063761615557388179058158, 4074301982060460063761615557388179058164⟩, ⟨⟨891546532058749564249190702070824992972281, 891546532058749564249190702070824992977868⟩, ⟨452929112747256549621391778933260728461940, 452929112747256549621391778933260728467758⟩⟩⟩,
  ⟨⟨855097293470719815631962069791386046323, 855097293470719815631962069791386046324⟩, ⟨-4027106528660791155077626434398694766182, -4027106528660791155077626434398694766176⟩, ⟨⟨891136273631291837977662535071329612591839, 891136273631291837977662535071329612597284⟩, ⟨453735762111094081281233264237027994260394, 453735762111094081281233264237027994265986⟩⟩⟩,
  ⟨⟨-843670698681310775032402982665580492893, -843670698681310775032402982665580492892⟩, ⟨3980859239472508699869948254921437041834, 3980859239472508699869948254921437041840⟩, ⟨⟨890728974653069908012742108572368405488358, 890728974653069908012742108572368405493920⟩, ⟨454534810232935564704397891278719879383506, 454534810232935564704397891278719879389144⟩⟩⟩,
  ⟨⟨832496343702298489153349668331843857934, 832496343702298489153349668331843857935⟩, ⟨-3935533074340807815038791224624633933951, -3935533074340807815038791224624633933945⟩, ⟨⟨890324589205990692600922702350095486290310, 890324589205990692600922702350095486295717⟩, ⟨455326394858879141502623679303194648596744, 455326394858879141502623679303194648602312⟩⟩⟩,
  ⟨⟨-821566501387450847246192979808841999561, -821566501387450847246192979808841999560⟩, ⟨3891101989124138804964058141504878421930, 3891101989124138804964058141504878421936⟩, ⟨⟨889923072465950557176104743117041966014894, 889923072465950557176104743117041966020402⟩, ⟨456110650054087767184808155357983694137728, 456110650054087767184808155357983694143412⟩⟩⟩,
  ⟨⟨810873746295925013596533812639265384127, 810873746295925013596533812639265384128⟩, ⟨-3847540890845805533872259303378665353780, -3847540890845805533872259303378665353774⟩, ⟨⟨889524380667774095286155141215364816547227, 889524380667774095286155141215364816552659⟩, ⟨456887706332325080404638475271194861917224, 456887706332325080404638475271194861922786⟩⟩⟩,
  ⟨⟨-800410940418326996321449240716458019664, -800410940418326996321449240716458019663⟩, ⟨3804825595226780072690452945225121111421, 3804825595226780072690452945225121111427⟩, ⟨⟨889128471071561071498631887635704178169855, 889128471071561071498631887635704178175336⟩, ⟨457657690779853700499719256516925292423042, 457657690779853700499719256516925292428688⟩⟩⟩,
  ⟨⟨790171219694058578373706173015668627274, 790171219694058578373706173015668627275⟩, ⟨-3762932786454397142045704026072778971680, -3762932786454397142045704026072778971674⟩, ⟨⟨888735301930373712815714723352850977846776, 888735301930373712815714723352850977852302⟩, ⟨458420727173987492608083515537898642134984, 458420727173987492608083515537898642140618⟩⟩⟩,
  ⟨⟨-780147981269765564772442787614005400836, -780147981269765564772442787614005400835⟩, ⟨3721839979051597998433004014190496496102, 3721839979051597998433004014190496496108⟩, ⟨⟨888344832459200334641553488714716693555389, 888344832459200334641553488714716693560851⟩, ⟨459176936096571914401227340511925795259664, 459176936096571914401227340511925795265246⟩⟩⟩,
  ⟨⟨770334871452278399230432489751634903806, 770334871452278399230432489751634903807⟩, ⟨-3681525481720633700869101808897109777512, -3681525481720633700869101808897109777506⟩, ⟨⟨887957022805134844539131692346121417000547, 887957022805134844539131692346121417006090⟩, ⟨459926435042650312782236742845147921758804, 459926435042650312782236742845147921764500⟩⟩⟩,
  ⟨⟨-760725774312730713134680253890002963824, -760725774312730713134680253890002963823⟩, ⟨3641968363043676559124304291929773519565, 3641968363043676559124304291929773519571⟩, ⟨⟨887571834018714999190046795146845002308994, 887571834018714999190046795146845002314471⟩, ⟨460669338524558883725457574605717943662262, 460669338524558883725457574605717943667926⟩⟩⟩
]

private def cache120 : List Basis := [
  ⟨⟨751314800901577761081893313298271975957, 751314800901577761081893313298271975958⟩, ⟨-3603148418930684513992402070571193538426, -3603148418930684513992402070571193538420⟩, ⟨⟨887189228026365413065891519274713613095331, 887189228026365413065891519274713613100806⟩, ⟨461405758171678862146072755611270550265762, 461405758171678862146072755611270550271342⟩⟩⟩,
  ⟨⟨-742096279037037138820942881170674352382, -742096279037037138820942881170674352381⟩, ⟨3565046141712169433701797539548852689407, 3565046141712169433701797539548852689413⟩, ⟨⟨886809167603894246023389833168024195130782, 886809167603894246023389833168024195136531⟩, ⟨462135802826061296381386691724584575455578, 462135802826061296381386691724584575461676⟩⟩⟩,
  ⟨⟨733064743632058772030643142481983800546, 733064743632058772030643142481983800547⟩, ⟨-3527642690781285234894710314901937076739, -3527642690781285234894710314901937076733⟩, ⟨⟨886431616350995244895721902720361156280997, 886431616350995244895721902720361156286407⟩, ⟨462859578634127414764466345854376600259600, 462859578634127414764466345854376600265174⟩⟩⟩,
  ⟨⟨-724214927527318148038432791222496035442, -724214927527318148038432791222496035441⟩, ⟨3490919864695919432045745549280652271557, 3490919864695919432045745549280652271563⟩, ⟨⟨886056538666709393674467230577250059172820, 886056538666709393674467230577250059178429⟩, ⟨463577189134636046678751327302139439880518, 463577189134636046678751327302139439886406⟩⟩⟩,
  ⟨⟨715541752799932702850935573994008395340, 715541752799932702850935573994008395341⟩, ⟨-3454860074657282357849582751736336572859, -3454860074657282357849582751736336572853⟩, ⟨⟨885683899725802849609427585567521131068147, 885683899725802849609427585567521131073845⟩, ⟨464288735343098759288997785597779485609804, 464288735343098759288997785597779485615770⟩⟩⟩,
  ⟨⟨-707040322519641229324215557882945824217, -707040322519641229324215557882945824216⟩, ⟨3419446319286878517082879428749214873647, 3419446319286878517082879428749214873653⟩, ⟨⟨885313665456020119170511367838910380301543, 885313665456020119170511367838910380307101⟩, ⟨464994315832813260378574054478563107388846, 464994315832813260378574054478563107394500⟩⟩⟩,
  ⟨⟨698705912926073834884369997628049932094, 698705912926073834884369997628049932095⟩, ⟨-3384662160628747777723903973452627563185, -3384662160628747777723903973452627563178⟩, ⟨⟨884945802516173568186908271192834527251725, 884945802516173568186908271192834527257207⟩, ⟨465694026812676148150107334456924145752984, 465694026812676148150107334456924145758584⟩⟩⟩,
  ⟨⟨-690533966002487816198756831476073639365, -690533966002487816198756831476073639363⟩, ⟨3350491701308510906272286726793691018677, 3350491701308510906272286726793691018688⟩, ⟨⟨884580278275032373736911043942222203422539, 884580278275032373736911043942222203428086⟩, ⟨466387962201927215099506848951898239798316, 466387962201927215099506848951898239803970⟩⟩⟩,
  ⟨⟨682520082422964162060765748439597820533, 682520082422964162060765748439597820535⟩, ⟨-3316919562785072090880230599507392170245, -3316919562785072090880230599507392170234⟩, ⟨⟨884217060790975919963037983984078204889909, 884217060790975919963037983984078204895398⟩, ⟨467076213701969193323671608095445925431776, 467076213701969193323671608095445925437382⟩⟩⟩,
  ⟨⟨-674660014851559862945916775912530144291, -674660014851559862945916775912530144289⟩, ⟨3283930864634842511418061929928323870686, 3283930864634842511418061929928323870697⟩, ⟨⟨883856118792378423765682381922676573569595, 883856118792378423765682381922676573575090⟩, ⟨467758870865399024277434887462354002050836, 467758870865399024277434887462354002056436⟩⟩⟩,
  ⟨⟨666949661573290551018423655759765272633, 666949661573290551018423655759765272635⟩, ⟨-3251511204812020016921617087418286760699, -3251511204812020016921617087418286760688⟩, ⟨⟨883497421658693256546545764326786048241748, 883497421658693256546545764326786048247250⟩, ⟨468436021162379411426418701949628399085424, 468436021162379411426418701949628399091066⟩⟩⟩,
  ⟨⟨-659385060437949877724819708127635112973, -659385060437949877724819708127635112971⟩, ⟨3219646640831152005890568610906802657226, 3219646640831152005890568610906802657237⟩, ⟨⟨883140939402207011566545023000556733941925, 883140939402207011566545023000556733947465⟩, ⟨469107750044472536535291570160426609310514, 469107750044472536535291570160426609316228⟩⟩⟩,
  ⟨⟨651962383097457545995752982954368952924, 651962383097457545995752982954368952926⟩, ⟨-3188323671814028562242155636334441444435, -3188323671814028562242155636334441444424⟩, ⟨⟨882786642650434859303153694560676803025270, 882786642650434859303153694560676803030813⟩, ⟨469774141006051359060386057727453607258882, 469774141006051359060386057727453607264592⟩⟩⟩,
  ⟨⟨-644677929506987546275669315277906508835, -644677929506987546275669315277906508833⟩, ⟨3157529221289271625314185458341012948408, 3157529221289271625314185458341012948419⟩, ⟨⟨882434502629130141244306904538804369696818, 882434502629130141244306904538804369702421⟩, ⟨470435275643397845140349255232774429264056, 470435275643397845140349255232774429269896⟩⟩⟩,
  ⟨⟨637528122587943423817669348896384344930, 637528122587943423817669348896384344932⟩, ⟨-3127250620275842067115899003466793899842, -3127250620275842067115899003466793899831⟩, ⟨⟨882084491145882481233638657233986716906677, 882084491145882481233638657233986716912230⟩, ⟨471091233711591761953648001660530306621778, 471091233711591761953648001660530306627498⟩⟩⟩,
  ⟨⟨-630509502559281162473246486415208602833, -630509502559281162473246486415208602831⟩, ⟨3097475588250860390650543969256037626448, 3097475588250860390650543969256037626459⟩, ⟨⟨881736580574279947798932333023811814303632, 881736580574279947798932333023811814309276⟩, ⟨471742093179288300618575498703361499327254, 471742093179288300618575498703361499333062⟩⟩⟩,
  ⟨⟨623618718640979540586616065030949466969, 623618718640979540586616065030949466971⟩, ⟨-3068192200702995461564942911554951399234, -3068192200702995461564942911554951399223⟩, ⟨⟨881390743838611985515922027022690306760233, 881390743838611985515922027022690306765776⟩, ⟨472387930281477734001726838739408435322732, 472387930281477734001726838739408435328452⟩⟩⟩,
  ⟨⟨-616852508667380461003744445321879085218, -616852508667380461003744445321879085216⟩, ⟨3039388796529816924177302680423875730285, 3039388796529816924177302680423875730296⟩, ⟨⟨881046954399090952723116411803554814323248, 881046954399090952723116411803554814328900⟩, ⟨473028819570315554055224635524135133941244, 473028819570315554055224635524135133947170⟩⟩⟩,
  ⟨⟨610207632381460258670815092313937798204, 610207632381460258670815092313937798206⟩, ⟨-3011053655783711466612515434693849645052, -3011053655783711466612515434693849645041⟩, ⟨⟨880705186237571160851290976328735534543848, 880705186237571160851290976328735534549368⟩, ⟨473664833964107047400870975562063210500594, 473664833964107047400870975562063210506254⟩⟩⟩,
  ⟨⟨-603680649571307076593655003272531412997, -603680649571307076593655003272531412995⟩, ⟨2983173907629912378413573543200793493405, 2983173907629912378413573543200793493416⟩, ⟨⟨880365413843745311028446084540598072581093, 880365413843745311028446084540598072586649⟩, ⟨474296044794526039981138276139372949060254, 474296044794526039981138276139372949065960⟩⟩⟩,
  ⟨⟨597267238567213382280629513206647733291, 597267238567213382280629513206647733293⟩, ⟨-2955732154058354178545521063123982999085, -2955732154058354178545521063123982999074⟩, ⟨⟨880027612201799169976368395889609609529938, 880027612201799169976368395889609609535611⟩, ⟨474922521852143555135130457105130769716260, 474922521852143555135130457105130769722252⟩⟩⟩,
  ⟨⟨-590960307060585240460407731610925157373, -590960307060585240460407731610925157371⟩, ⟨2928697079699197698994073583784734994639, 2928697079699197698994073583784734994650⟩, ⟨⟨879691756777506222800763710332999063969315, 879691756777506222800763710332999063974955⟩, ⟨475544333430338369038277266855519529702676, 475544333430338369038277266855519529708546⟩⟩⟩,
  ⟨⟨584745291499570503502974936881180972848, 584745291499570503502974936881180972850⟩, ⟨-2902000029988407678890093590422471002819, -2902000029988407678890093590422471002807⟩, ⟨⟨879357823505744888146325069922999598031770, 879357823505744888146325069922999598037299⟩, ⟨476161546367657898756053622734710668414142, 476161546367657898756053622734710668419808⟩⟩⟩,
  ⟨⟨-578589686561711197470516460711959578274, -578589686561711197470516460711959578272⟩, ⟨2875482719271901911837154256729128885697, 2875482719271901911837154256729128885708⟩, ⟨⟨879025788778421684190989344957534453071319, 879025788778421684190989344957534453077004⟩, ⟨476774226088694507892347627605604707122714, 476774226088694507892347627605604707128454⟩⟩⟩
]

private def cache144 : List Basis := [
  ⟨⟨572422250610135434550133899796006811739, 572422250610135434550133899796006811741⟩, ⟨-2848793129523787249933710563486508947232, -2848793129523787249933710563486508947221⟩, ⟨⟨878695629432784494751600735637128441732263, 878695629432784494751600735637128441737963⟩, ⟨477382436643539150573341295349715643404050, 477382436643539150573341295349715643410060⟩⟩⟩,
  ⟨⟨-566096475483543614242254643338099868594, -566096475483543614242254643338099868592⟩, ⟨2821202143745538893776673882810523441284, 2821202143745538893776673882810523441295⟩, ⟨⟨878367322740110805853106357683556958414256, 878367322740110805853106357683556958419980⟩, ⟨477986240745871284762299965023199669940348, 477986240745871284762299965023199669946118⟩⟩⟩,
  ⟨⟨559334695728948077145043431190811863734, 559334695728948077145043431190811863736⟩, ⟨-2791322092481711739998517375345248707091, -2791322092481711739998517375345248707080⟩, ⟨⟨878040846394756466799965626669771113892068, 878040846394756466799965626669771113897622⟩, ⟨478585699809741159902963505241011119988144, 478585699809741159902963505241011119993822⟩⟩⟩,
  ⟨⟨-551655993888246843820679150816160136206, -551655993888246843820679150816160136204⟩, ⟨2756742103553888773030200806330114338339, 2756742103553888773030200806330114338350⟩, ⟨⟨877716178503551178255791250337897588901335, 877716178503551178255791250337897588906997⟩, ⟨479180873985097911622902684357101620868592, 479180873985097911622902684357101620874374⟩⟩⟩,
  ⟨⟨542304003577881806671529913798889311232, 542304003577881806671529913798889311233⟩, ⟨-2713660115402974723600225343661087643801, -2713660115402974723600225343661087643795⟩, ⟨⟨877393297575527525119587759706036402021863, 877393297575527525119587759706036402027577⟩, ⟨479771822192114368352805523626061115970458, 479771822192114368352805523626061115976426⟩⟩⟩,
  ⟨⟨-530207324419489491721678693698751910890, -530207324419489491721678693698751910888⟩, ⟨2656675532924637612357676158096825483120, 2656675532924637612357676158096825483131⟩, ⟨⟨877072182511970955988507515495428466131223, 877072182511970955988507515495428466136822⟩, ⟨480358602154357082518871103949261228771984, 480358602154357082518871103949261228777740⟩⟩⟩,
  ⟨⟨514017628562422165338678631647530406681, 514017628562422165338678631647530406683⟩, ⟨-2578970283553663868418875393026482414169, -2578970283553663868418875393026482414158⟩, ⟨⟨876752812596778665501063550530047700906315, 876752812596778665501063550530047700911986⟩, ⟨480941270430847834309265717868148839918472, 480941270430847834309265717868148839924398⟩⟩⟩,
  ⟨⟨-492266797888391627384290893979297822320, -492266797888391627384290893979297822318⟩, ⟨2473089576970861598724697338147588006041, 2473089576970861598724697338147588006052⟩, ⟨⟨876435167487115862531960840370010775883809, 876435167487115862531960840370010775889402⟩, ⟨481519882447060711305954520214449156444774, 481519882447060711305954520214449156450536⟩⟩⟩,
  ⟨⟨463654975777256406025821645135224964896, 463654975777256406025821645135224964897⟩, ⟨-2332387572592201729322425344370374404569, -2332387572592201729322425344370374404562⟩, ⟨⟨876119227204358407626124656401760795176914, 876119227204358407626124656401760795182610⟩, ⟨482094492524896835413355516475032562105988, 482094492524896835413355516475032562112008⟩⟩⟩,
  ⟨⟨-427427859046877301429749781569711498009, -427427859046877301429749781569711498008⟩, ⟨2152933866970254489104462764092616450400, 2152933866970254489104462764092616450407⟩, ⟨⟨875804972125311278683556325131589060683239, 875804972125311278683556325131589060688799⟩, ⟨482665153911676882871705735391502063180854, 482665153911676882871705735391502063186522⟩⟩⟩,
  ⟨⟨383742438307878941022036604159595048508, 383742438307878941022036604159595048510⟩, ⟨-1935376251789791131406452551342669608953, -1935376251789791131406452551342669608942⟩, ⟨⟨875492382973692776115877214702771094651993, 875492382973692776115877214702771094657615⟩, ⟨483231918808189717512604017195056799314168, 483231918808189717512604017195056799319972⟩⟩⟩,
  ⟨⟨-333886850353223599608427430101653923486, -333886850353223599608427430101653923484⟩, ⟨1686080516997853404726723307463560321620, 1686080516997853404726723307463560321632⟩, ⟨⟨875181440811874808782643146178499076533537, 875181440811874808782643146178499076539234⟩, ⟨483794838395833725993515462925400736264082, 483794838395833725993515462925400736270052⟩⟩⟩,
  ⟨⟨280239865916691760360422229115248714803, 280239865916691760360422229115248714804⟩, ⟨-1416961646532644996110780091050461902256, -1416961646532644996110780091050461902250⟩, ⟨⟨874872127032870011194513069151916569136037, 874872127032870011194513069151916569141759⟩, ⟨484353962862885801105341982872428854029430, 484353962862885801105341982872428854035436⟩⟩⟩,
  ⟨⟨-225933693494089970373062887785991775907, -225933693494089970373062887785991775905⟩, ⟨1143810794476617008402643857802975656642, 1143810794476617008402643857802975656653⟩, ⟨⟨874564423352556831881196128792618199775908, 874564423352556831881196128792618199781491⟩, ⟨484909341429931360296367349080319664148402, 484909341429931360296367349080319664154112⟩⟩⟩,
  ⟨⟨174292644813263288693000482473418548750, 174292644813263288693000482473418548752⟩, ⟨-883472719710028524445865793921254776342, -883472719710028524445865793921254776331⟩, ⟨⟨874258311802134103536014346558240611610684, 874258311802134103536014346558240611616295⟩, ⟨485461022374487306532459444913979287137188, 485461022374487306532459444913979287142962⟩⟩⟩,
  ⟨⟨-128210101566580197861103700550061792341, -128210101566580197861103700550061792340⟩, ⟨650688550319177272660673307538510203342, 650688550319177272660673307538510203348⟩, ⟨⟨873953774720796958572866085909621506999298, 873953774720796958572866085909621507005047⟩, ⟨486009053054848433052220793044752344651318, 486009053054848433052220793044752344657166⟩⟩⟩,
  ⟨⟨89652210691266633245466499972463943178, 89652210691266633245466499972463943179⟩, ⟨-455559134737109010788368607489577286349, -455559134737109010788368607489577286343⟩, ⟨⟨873650794748626290012273272481162691041107, 873650794748626290012273272481162691046802⟩, ⟨486553479933186438290505082172939093474536, 486553479933186438290505082172939093480478⟩⟩⟩,
  ⟨⟨-59425300697444833034156474959164004176, -59425300697444833034156474959164004175⟩, ⟨302331942048402769943327795303744919490, 302331942048402769943327795303744919496⟩, ⟨⟨873349354819684278041834292799480764384961, 873349354819684278041834292799480764390558⟩, ⟨487094348597929448307839254577403885592506, 487094348597929448307839254577403885598250⟩⟩⟩,
  ⟨⟨37241368429013518522946033181521922753, 37241368429013518522946033181521922754⟩, ⟨-189698227913606229096523090798378546066, -189698227913606229096523090798378546060⟩, ⟨⟨873049438155308808011097124216036826026833, 873049438155308808011097124216036826032574⟩, ⟨487631703785448737792457446449039963380380, 487631703785448737792457446449039963386416⟩⟩⟩,
  ⟨⟨-22012163478764790991048298628920297259, -22012163478764790991048298628920297257⟩, ⟨112259093529130475424358783875281253616, 112259093529130475424358783875281253627⟩, ⟨⟨872751028257599896810835025249852402461357, 872751028257599896810835025249852402466981⟩, ⟨488165589401078193637362460733798513711912, 488165589401078193637362460733798513717698⟩⟩⟩,
  ⟨⟨12242225208816148458650564360085132656, 12242225208816148458650564360085132657⟩, ⟨-62508134395426403558765215419657406375, -62508134395426403558765215419657406369⟩, ⟨⟨872454108903091522295230633715818124164518, 872454108903091522295230633715818124170101⟩, ⟨488696048539490973989296595413582515335470, 488696048539490973989296595413582515341184⟩⟩⟩,
  ⟨⟨-6391584118852471382357003331568482098, -6391584118852471382357003331568482097⟩, ⟨32673699963827450345269806877838275445, 32673699963827450345269806877838275451⟩, ⟨⟨872158664136602515332823843453292305878518, 872158664136602515332823843453292305884332⟩, ⟨489223123504456777468624265296204526234810, 489223123504456777468624265296204526240894⟩⟩⟩,
  ⟨⟨3125248167566872216686317566106459762, 3125248167566872216686317566106459763⟩, ⟨-15995000783874054236482967847765888902, -15995000783874054236482967847765888896⟩, ⟨⟨871864678265260426878241743906102230571981, 871864678265260426878241743906102230577591⟩, ⟨489746855828002149101465675059845563467624, 489746855828002149101465675059845563473372⟩⟩⟩,
  ⟨⟨-1427673986707316323446182914039681181, -1427673986707316323446182914039681180⟩, ⟨7315350082219335933873368146437783141, 7315350082219335933873368146437783147⟩, ⟨⟨871572135852692523763949250814885435492245, 871572135852692523763949250814885435497827⟩, ⟨490267286288995308692114327960948238081782, 490267286288995308692114327960948238087548⟩⟩⟩
]

private def cache168 : List Basis := [
  ⟨⟨607746081658412824360483935372683246, 607746081658412824360483935372683247⟩, ⟨-3117675843299025220723794622336256396, -3117675843299025220723794622336256390⟩, ⟨⟨871281021713378297306403111300113007002403, 871281021713378297306403111300113007008103⟩, ⟨490784454931176091359317573770096216663486, 490784454931176091359317573770096216669414⟩⟩⟩,
  ⟨⟨-240413246739604094263664079546148506, -240413246739604094263664079546148505⟩, ⟨1234713976851437647252543207756508448, 1234713976851437647252543207756508454⟩, ⟨⟨870991320907158088857752739298971820838827, 870991320907158088857752739298971820844401⟩, ⟨491298401080650736378823426366340271422452, 491298401080650736378823426366340271428142⟩⟩⟩,
  ⟨⟨88108888603064799900326951141141386, 88108888603064799900326951141141387⟩, ⟨-453026261534330831648400304293035429, -453026261534330831648400304293035423⟩, ⟨⟨870703018733892646635183784109638344564224, 870703018733892646635183784109638344569842⟩, ⟨491809163362870447071359760573626871521352, 491809163362870447071359760573626871527086⟩⟩⟩,
  ⟨⟨-29815704987209039277228832548033634, -29815704987209039277228832548033633⟩, ⟨153476176743957856267184779804181320, 153476176743957856267184779804181326⟩, ⟨⟨870416100728268629018518225303514003750623, 870416100728268629018518225303514003756256⟩, ⟨492316779719111869135798843817482037531444, 492316779719111869135798843817482037537212⟩⟩⟩,
  ⟨⟨9280991659812043759474572284114198, 9280991659812043759474572284114199⟩, ⟨-47827656309113394980580310228720357, -47827656309113394980580310228720351⟩, ⟨⟨870130552654745261488729256299122133468590, 870130552654745261488729256299122133474225⟩, ⟨492821287422476895560395361078931135972480, 492821287422476895560395361078931135978252⟩⟩⟩,
  ⟨⟨-2646090686243708459934549648605116, -2646090686243708459934549648605115⟩, ⟨13651328177067813798544935807273111, 13651328177067813798544935807273117⟩, ⟨⟨869846360502637537925818273357892141757702, 869846360502637537925818273357892141763326⟩, ⟨493322723093428501174429654675035392552928, 493322723093428501174429654675035392558676⟩⟩⟩,
  ⟨⟨687599176108630384082496264923448, 687599176108630384082496264923449⟩, ⟨-3551302580447218434817024902908602, -3551302580447218434817024902908596⟩, ⟨⟨869563510481331532510068816141118401423868, 869563510481331532510068816141118401429544⟩, ⟨493821122714878637259869363780018242291392, 493821122714878637259869363780018242297146⟩⟩⟩,
  ⟨⟨-161918465606016887692705552222327, -161918465606016887692705552222326⟩, ⟨837196834917045771472845007719175, 837196834917045771472845007719181⟩, ⟨⟨869281989015627556369344486781071019783983, 869281989015627556369344486781071019789752⟩, ⟨494316521646843574760312715790006387265472, 494316521646843574760312715790006387271492⟩⟩⟩,
  ⟨⟨34320528293859630207680811671623, 34320528293859630207680811671624⟩, ⟨-177648193350054061449346004470773, -177648193350054061449346004470767⟩, ⟨⟨869001782741207053758774254916272426666339, 869001782741207053758774254916272426671966⟩, ⟨494808954640681471929719872923196029157114, 494808954640681471929719872923196029162852⟩⟩⟩,
  ⟨⟨-6495314468975047623844628759766, -6495314468975047623844628759765⟩, ⟨33657313669309072023960854502956, 33657313669309072023960854502962⟩, ⟨⟨868722878500219286299714552554663239768962, 868722878500219286299714552554663239774713⟩, ⟨495298455852926357272313015125847965755292, 495298455852926357272313015125847965761302⟩⟩⟩,
  ⟨⟨1086848181351496850755224524442, 1086848181351496850755224524443⟩, ⟨-5637900829046593517667886658440, -5637900829046593517667886658434⟩, ⟨⟨868445263336984000975234588590114862825010, 868445263336984000975234588590114862830645⟩, ⟨495785058858732159936898645932118445870494, 495785058858732159936898645932118445876250⟩⟩⟩,
  ⟨⟨-158841951658387528234288096842, -158841951658387528234288096841⟩, ⟨824859401073195128245054622643, 824859401073195128245054622650⟩, ⟨⟨868168924493806418494690294891293341914908, 868168924493806418494690294891293341920581⟩, ⟨496268796664939886021316785524201442596490, 496268796664939886021316785524201442602328⟩⟩⟩,
  ⟨⟨19964145013557364602288667304, 19964145013557364602288667305⟩, ⟨-103783548584738398391414854668, -103783548584738398391414854662⟩, ⟨⟨867893849406901013598635917380487014523584, 867893849406901013598635917380487014529252⟩, ⟨496749701722780529266767426474264268202808, 496749701722780529266767426474264268208630⟩⟩⟩,
  ⟨⟨-2114324782667105579941429377, -2114324782667105579941429376⟩, ⟨11002960307651809445866809801, 11002960307651809445866809807⟩, ⟨⟨867620025702420688160000743842652383645980, 867620025702420688160000743842652383651777⟩, ⟨497227805940225817197397569887262845863994, 497227805940225817197397569887262845870100⟩⟩⟩,
  ⟨⟨183482474859685541507561225, 183482474859685541507561226⟩, ⟨-955849412070605968055129219, -955849412070605968055129213⟩, ⟨⟨867347441192588061815903718639622363034472, 867347441192588061815903718639622363040214⟩, ⟨497703140693998427772555557682732039109240, 497703140693998427772555557682732039115108⟩⟩⟩,
  ⟨⟨-12528262416912134683246675, -12528262416912134683246674⟩, ⟨65334083658663864330552888, 65334083658663864330552894⟩, ⟨⟨867076083871925723590460752613323672920702, 867076083871925723590460752613323672926665⟩, ⟨498175736841252866013253942262808475791614, 498175736841252866013253942262808475797732⟩⟩⟩,
  ⟨⟨631147711540333662384808, 631147711540333662384809⟩, ⟨-3294815632424435087123125, -3294815632424435087123119⟩, ⟨⟨866805941913582401783029333882775985076571, 866805941913582401783029333882775985082383⟩, ⟨498645624730937763843626492314213937422134, 498645624730937763843626492314213937428136⟩⟩⟩,
  ⟨⟨-20857424435242701315101, -20857424435242701315100⟩, ⟨108995616364693991455951, 108995616364693991455957⟩, ⟨⟨866537003665752118526657208123606216260809, 866537003665752118526657208123606216266491⟩, ⟨499112834214849958609392306761697312314062, 499112834214849958609392306761697312319910⟩⟩⟩,
  ⟨⟨339185946916524602971, 339185946916524602972⟩, ⟨-1774318529631014256773, -1774318529631014256766⟩, ⟨⟨866269257648183500084440832981031867627949, 866269257648183500084440832981031867633838⟩, ⟨499577394658390315506113900914584159481382, 499577394658390315506113900914584159487518⟩⟩⟩
]

def cachedBasis : List Basis := List.flatten [cache0, cache24, cache48, cache72, cache96, cache120, cache144, cache168]

end GoldbachChebyshevEndpoint.Rounded
namespace GoldbachChebyshevEndpoint.Rounded

def certifiedCaps : List ℤ := [
  207499657158963975359700405251036550761,
  -185960459542426953859027845347675954200,
  -23886730454763373210645065202269347136,
  1993490129992738510544250474259582487,
  340801151819950936424723416498937582,
  13240246024838223769341927297736758,
  1850867704998753812495592397940,
  -538397555040694550850403286813,
  -237282636274630546147297783,
  178668865439650221651,
  10410702824
]

end GoldbachChebyshevEndpoint.Rounded
open Finset

namespace GoldbachChebyshevEndpoint.Rounded

def BasisChecked : Prop :=
  ∀ i : Fin 8, basisBlockAccept cachedBasis (24 * i.val) (min 24 (187 - 24 * i.val)) = true

def CapsChecked : Prop :=
  ∀ i : Fin 11, fastBlockAccept cachedBasis (96 * i.val) (min 96 (997 - 96 * i.val))
    (certifiedCaps.getD i.val 0) = true

private theorem cached_length : cachedBasis.length = 187 := by decide +kernel

private theorem cached_quality : cachedBasis.all Basis.WidthOK = true := by decide +kernel

private theorem basis_row_agrees (hBasis : BasisChecked) (j : ℕ) (hj : j < 187) :
    cachedBasis.getD j default = basis j := by
  let block : Fin 8 := ⟨j / 24, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 24)).2
    omega⟩
  let offset := Nat.mod j 24
  have hIndex : 24 * block.val + offset = j := by
    exact Nat.div_add_mod j 24
  have hOffset : offset < min 24 (187 - 24 * block.val) := by
    have h := Nat.mod_lt j (by decide : 0 < 24)
    have hN : offset < 24 := h
    exact lt_min hN (by omega)
  have h := hBasis block
  unfold basisBlockAccept at h
  rw [List.all_eq_true] at h
  have hRow := h offset (List.mem_range.mpr hOffset)
  exact of_decide_eq_true (by simpa only [hIndex] using hRow)

private theorem cached_agrees (hBasis : BasisChecked) : cachedBasis = computedBasis := by
  apply List.ext_getElem
  · simp only [computedBasis, cached_length, List.length_map, List.length_range]
  · intro j hj _
    have hjB : j < 187 := by simpa only [cached_length] using hj
    have h := basis_row_agrees hBasis j hjB
    rw [List.getD_eq_getElem _ _ hj] at h
    simpa only [computedBasis, List.getElem_map, List.getElem_range] using h

private theorem cap_sound (hBasis : BasisChecked) (hBlocks : CapsChecked) {i : ℕ} (hi : i < 11) :
    (∑ k ∈ range (min 96 (997 - 96 * i)), weightedSample (96 * i + k)) ≤
      ((certifiedCaps.getD i 0 : ℤ) : ℝ) / (scale : ℝ) := by
  have hAccept := hBlocks ⟨i, hi⟩
  unfold fastBlockAccept at hAccept
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hAccept
  have hLength : 96 * i + min 96 (997 - 96 * i) ≤ 997 := by omega
  have hBounds := fastBlock_has (cached_agrees hBasis) cached_quality hLength hAccept.1
  have hCap : (((fastBlock cachedBasis (96 * i) (min 96 (997 - 96 * i))).1.hi : ℤ) : ℝ) ≤
      ((certifiedCaps.getD i 0 : ℤ) : ℝ) := by exact_mod_cast hAccept.2
  exact (le_div_iff₀ scale_real_pos).2 (hBounds.2.trans hCap)

private theorem sum_range_by_blocks (m count : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (m * count), f j) =
      ∑ i ∈ range count, ∑ k ∈ range m, f (m * i + k) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

private theorem final_sum_decomposition :
    finiteTransform =
      ∑ i ∈ range 11, ∑ k ∈ range (min 96 (997 - 96 * i)), weightedSample (96 * i + k) := by
  let part (i : ℕ) := ∑ k ∈ range (min 96 (997 - 96 * i)), weightedSample (96 * i + k)
  change (∑ j ∈ range 997, weightedSample j) = ∑ i ∈ range 11, part i
  have hSplit : (∑ j ∈ range 997, weightedSample j) =
      (∑ i ∈ range 10, ∑ k ∈ range 96, weightedSample (96 * i + k)) +
        ∑ k ∈ range 37, weightedSample (96 * 10 + k) := by
    change (∑ j ∈ range (96 * 10 + 37), weightedSample j) = _
    rw [sum_range_add, sum_range_by_blocks]
  have h :
      (∑ i ∈ range 10, ∑ k ∈ range 96, weightedSample (96 * i + k)) =
        ∑ i ∈ range 10, part i := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    unfold part
    rw [min_eq_left (by omega : 96 ≤ 997 - 96 * i)]
  rw [hSplit, h, show (range 11) = range (10 + 1) by rfl, sum_range_succ part 10]
  rfl

private theorem caps_total :
    (∑ i ∈ range 11, certifiedCaps.getD i 0) ≤ 22 * 10 ^ (26 : ℕ) := by decide +kernel

theorem finiteTransform_upper (hBasis : BasisChecked) (hBlocks : CapsChecked) :
    finiteTransform ≤ (22 : ℝ) / (10 ^ (16 : ℕ)) := by
  rw [final_sum_decomposition]
  refine (sum_le_sum (fun i hi => cap_sound hBasis hBlocks (Finset.mem_range.mp hi))).trans ?_
  rw [← sum_div]
  have h := (div_le_div_of_nonneg_right (show
    (∑ i ∈ range 11, (certifiedCaps.getD i 0 : ℝ)) ≤ ((22 * 10 ^ (26 : ℕ) : ℤ) : ℝ) by
      exact_mod_cast caps_total) scale_real_pos.le)
  exact h.trans_eq (by norm_num [scale])

end GoldbachChebyshevEndpoint.Rounded

theorem GoldbachChebyshevEndpoint.refuteFromChecks
    (hBasis : GoldbachChebyshevEndpoint.Rounded.BasisChecked)
    (hBlocks : GoldbachChebyshevEndpoint.Rounded.CapsChecked) :
    ¬ (∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 →
      |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, Real.log (↑x3 : ℝ) - (↑x1 : ℝ)| ≤
        (↑x1 : ℝ) / ((100000 : ℝ) * Real.log (↑x1 : ℝ))) := by
  change ¬ GoldbachChebyshevEndpoint.frozenBound
  intro h
  have hLower := GoldbachChebyshevEndpoint.testIntegral_lower h
  rw [GoldbachChebyshevEndpoint.testIntegral_eq_finiteTransform] at hLower
  linarith only [hLower, GoldbachChebyshevEndpoint.Rounded.finiteTransform_upper hBasis hBlocks]
namespace GoldbachChebyshevEndpoint.Rounded

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem baseBlock0 : basisBlockAccept cachedBasis 0 24 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem baseBlock1 : basisBlockAccept cachedBasis 24 24 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem baseBlock2 : basisBlockAccept cachedBasis 48 24 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem baseBlock3 : basisBlockAccept cachedBasis 72 24 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem baseBlock4 : basisBlockAccept cachedBasis 96 24 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem baseBlock5 : basisBlockAccept cachedBasis 120 24 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem baseBlock6 : basisBlockAccept cachedBasis 144 24 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem baseBlock7 : basisBlockAccept cachedBasis 168 19 = true := by
  decide +kernel

private theorem basisAccepted (i : Fin 8) :
    basisBlockAccept cachedBasis (24 * i.val) (min 24 (187 - 24 * i.val)) = true := by
  fin_cases i
  · exact baseBlock0
  · exact baseBlock1
  · exact baseBlock2
  · exact baseBlock3
  · exact baseBlock4
  · exact baseBlock5
  · exact baseBlock6
  · exact baseBlock7

end GoldbachChebyshevEndpoint.Rounded
namespace GoldbachChebyshevEndpoint.Rounded

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock0 : fastBlockAccept cachedBasis 0 96 (207499657158963975359700405251036550761) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock1 : fastBlockAccept cachedBasis 96 96 (-185960459542426953859027845347675954200) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock2 : fastBlockAccept cachedBasis 192 96 (-23886730454763373210645065202269347136) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock3 : fastBlockAccept cachedBasis 288 96 (1993490129992738510544250474259582487) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock4 : fastBlockAccept cachedBasis 384 96 (340801151819950936424723416498937582) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock5 : fastBlockAccept cachedBasis 480 96 (13240246024838223769341927297736758) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock6 : fastBlockAccept cachedBasis 576 96 (1850867704998753812495592397940) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock7 : fastBlockAccept cachedBasis 672 96 (-538397555040694550850403286813) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock8 : fastBlockAccept cachedBasis 768 96 (-237282636274630546147297783) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock9 : fastBlockAccept cachedBasis 864 96 (178668865439650221651) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sampleBlock10 : fastBlockAccept cachedBasis 960 37 (10410702824) = true := by
  decide +kernel

private theorem certificatesAccepted (i : Fin 11) :
    fastBlockAccept cachedBasis (96 * i.val) (min 96 (997 - 96 * i.val))
      (certifiedCaps.getD i.val 0) = true := by
  fin_cases i
  · exact sampleBlock0
  · exact sampleBlock1
  · exact sampleBlock2
  · exact sampleBlock3
  · exact sampleBlock4
  · exact sampleBlock5
  · exact sampleBlock6
  · exact sampleBlock7
  · exact sampleBlock8
  · exact sampleBlock9
  · exact sampleBlock10

end GoldbachChebyshevEndpoint.Rounded
theorem Conjectures.Cuts.Refuteb33bcb38c2d7d72e87fc4394 :
    ¬ (∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 →
      |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, Real.log (↑x3 : ℝ) - (↑x1 : ℝ)| ≤
        (↑x1 : ℝ) / ((100000 : ℝ) * Real.log (↑x1 : ℝ))) :=
  GoldbachChebyshevEndpoint.refuteFromChecks GoldbachChebyshevEndpoint.Rounded.basisAccepted
    GoldbachChebyshevEndpoint.Rounded.certificatesAccepted
-- Counterexample lead: M. Deleglise and J.-L. Nicolas, Table 1, DOI 10.1017/S1446788718000083.
-- The certified proof uses the Costa Pereira bound from Mathlib.
