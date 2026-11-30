import Mathlib
import Conjectures.Cuts.Task474580c269b155c270797611
import Conjectures.Goldbach.CosetLograngeAp

set_option maxHeartbeats 2000000 in
section

open Finset Filter MeasureTheory Complex
open scoped BigOperators Topology
open Conjectures.Goldbach
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux

/-! ### Section 1: Pointwise short-interval Siegel-Walfisz at exponent 72/100 -/

section PointwiseShortSW

private theorem hasDerivAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (ρ : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ ρ) (ρ * (t : ℂ) ^ (ρ - 1)) t := by
  have hlog : HasDerivAt (fun x : ℝ => ((Real.log x : ℝ) : ℂ) * ρ)
      (((t⁻¹ : ℝ) : ℂ) * ρ) t :=
    ((Real.hasDerivAt_log ht.ne').ofReal_comp).mul_const ρ
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((Real.log x : ℝ) : ℂ) * ρ))
      (Complex.exp (((Real.log t : ℝ) : ℂ) * ρ) * (((t⁻¹ : ℝ) : ℂ) * ρ)) t :=
    hlog.cexp
  have hloc : (fun x : ℝ => (x : ℂ) ^ ρ) =ᶠ[𝓝 t]
      (fun x : ℝ => Complex.exp (((Real.log x : ℝ) : ℂ) * ρ)) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
  have hderiv_eq : Complex.exp (((Real.log t : ℝ) : ℂ) * ρ) * (((t⁻¹ : ℝ) : ℂ) * ρ) =
      ρ * (t : ℂ) ^ (ρ - 1) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      Complex.ofReal_log ht.le, mul_sub, mul_one, Complex.exp_sub,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_inv, div_eq_mul_inv]
    ring
  rw [← hderiv_eq]
  exact hexp.congr_of_eventuallyEq hloc

private theorem continuousAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (ρ : ℂ) :
    ContinuousAt (fun x : ℝ => (x : ℂ) ^ ρ) t :=
  (hasDerivAt_ofReal_cpow ht ρ).continuousAt

/-- Bound (i): small-ordinate bound on `V1e.Ve u h ρ` via FTC. -/
theorem norm_Ve_le_mul_rpow {u h : ℝ} {ρ : ℂ}
    (hu : 0 < u) (hh : 0 ≤ h) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖V1e.Ve u h ρ‖ ≤ h * u ^ (ρ.re - 1) := by
  have hρne : ρ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hρ0
    exact lt_irrefl 0 hρ0
  have hderiv : ∀ t ∈ Set.uIcc u (u + h),
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ ρ) (ρ * (t : ℂ) ^ (ρ - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hasDerivAt_ofReal_cpow (lt_of_lt_of_le hu ht.1) ρ
  have hcont : ContinuousOn (fun t : ℝ => ρ * (t : ℂ) ^ (ρ - 1)) (Set.uIcc u (u + h)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact (continuousAt_const.mul
      (continuousAt_ofReal_cpow (lt_of_lt_of_le hu ht.1) (ρ - 1))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hVe : V1e.Ve u h ρ = ∫ t in u..(u + h), (t : ℂ) ^ (ρ - 1) := by
    unfold V1e.Ve
    rw [← hftc, intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ hρne]
  rw [hVe]
  have hnorm_le : ∀ t ∈ Set.uIoc u (u + h), ‖(t : ℂ) ^ (ρ - 1)‖ ≤ u ^ (ρ.re - 1) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have htpos : 0 < t := lt_of_lt_of_le hu ht.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos hu ht.1.le (by linarith)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
  rw [add_sub_cancel_left, abs_of_nonneg hh] at hb
  exact hb.trans_eq (by ring)

/-- Bound (i) for the smoothed zero term `V6i.V3q (fun u => V1e.Ve u h ρ) δ y`. -/
theorem norm_V3q_Ve_small {y h δ : ℝ} {ρ : ℂ}
    (hδ : 0 < δ) (hyδ : 0 < y - δ) (hh : 0 ≤ h) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖V6i.V3q (fun u => V1e.Ve u h ρ) δ y‖ ≤ h * (y - δ) ^ (ρ.re - 1) := by
  unfold V6i.V3q
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hle : ∀ u ∈ Set.uIoc (y - δ) y, ‖V1e.Ve u h ρ‖ ≤ h * (y - δ) ^ (ρ.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hupos : 0 < u := lt_of_lt_of_le hyδ hu.1.le
    exact (norm_Ve_le_mul_rpow hupos hh hρ0 hρ1).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hyδ hu.1.le (by linarith)) hh)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hsub : |y - (y - δ)| = δ := by rw [sub_sub_cancel, abs_of_pos hδ]
  rw [hsub] at hint
  calc
    δ⁻¹ * ‖∫ u in (y - δ)..y, V1e.Ve u h ρ‖
        ≤ δ⁻¹ * (h * (y - δ) ^ (ρ.re - 1) * δ) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hδ.le)
    _ = h * (y - δ) ^ (ρ.re - 1) := by field_simp

/-- Bound (ii): medium-ordinate bound on `V6i.V3q (fun u => V1e.Ve u h ρ) δ y`. -/
theorem norm_V3q_Ve_medium {y h δ : ℝ} {ρ : ℂ}
    (hδ : 0 < δ) (hyδ : 0 < y - δ) (hh : 0 ≤ h) (hρ0 : 0 < ρ.re) (him : 0 < |ρ.im|) :
    ‖V6i.V3q (fun u => V1e.Ve u h ρ) δ y‖ ≤ 2 * (y + h) ^ ρ.re / |ρ.im| := by
  unfold V6i.V3q
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hle : ∀ u ∈ Set.uIoc (y - δ) y, ‖V1e.Ve u h ρ‖ ≤ 2 * (y + h) ^ ρ.re / |ρ.im| := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hupos : 0 < u := lt_of_lt_of_le hyδ hu.1.le
    have huhpos : 0 < u + h := by linarith
    unfold V1e.Ve
    rw [norm_div]
    have hnum : ‖((u + h : ℝ) : ℂ) ^ ρ - (u : ℂ) ^ ρ‖ ≤ 2 * (y + h) ^ ρ.re := by
      calc
        ‖((u + h : ℝ) : ℂ) ^ ρ - (u : ℂ) ^ ρ‖
            ≤ ‖((u + h : ℝ) : ℂ) ^ ρ‖ + ‖(u : ℂ) ^ ρ‖ := norm_sub_le _ _
        _ = (u + h) ^ ρ.re + u ^ ρ.re := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos huhpos,
              Complex.norm_cpow_eq_rpow_re_of_pos hupos]
        _ ≤ (y + h) ^ ρ.re + (y + h) ^ ρ.re :=
            (add_le_add (Real.rpow_le_rpow huhpos.le (by linarith [hu.2]) hρ0.le)
              (Real.rpow_le_rpow hupos.le (by linarith [hu.2]) hρ0.le))
        _ = 2 * (y + h) ^ ρ.re := by ring
    have hden : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hyh0 : 0 ≤ y + h := by linarith
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg ρ)).trans
      (div_le_div_of_nonneg_left (by positivity) him hden)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hsub : |y - (y - δ)| = δ := by rw [sub_sub_cancel, abs_of_pos hδ]
  rw [hsub] at hint
  calc
    δ⁻¹ * ‖∫ u in (y - δ)..y, V1e.Ve u h ρ‖
        ≤ δ⁻¹ * (2 * (y + h) ^ ρ.re / |ρ.im| * δ) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hδ.le)
    _ = 2 * (y + h) ^ ρ.re / |ρ.im| := by field_simp

/-- Explicit primitive for `(u : ℂ) ^ ρ` on `[a, b]` with `0 < a ≤ b`. -/
private theorem integral_ofReal_cpow {a b : ℝ} {ρ : ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hρ0 : 0 < ρ.re) :
    (∫ u in a..b, (u : ℂ) ^ ρ) = ((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ + 1) := by
  have hne : ρ + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (ρ + 1) / (ρ + 1)) ((u : ℂ) ^ ρ) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hcomp := hasDerivAt_ofReal_cpow (lt_of_lt_of_le ha hu.1) (ρ + 1)
    rw [add_sub_cancel_right] at hcomp
    have hdiv := hcomp.div_const (ρ + 1)
    rwa [mul_div_cancel_left₀ _ hne] at hdiv
  have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ ρ) (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    exact (continuousAt_ofReal_cpow (lt_of_lt_of_le ha hu.1) ρ).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc, sub_div]

/-- Bound (iii): large-ordinate smoothed decay bound on `V6i.V3q (fun u => V1e.Ve u h ρ) δ y`. -/
theorem norm_V3q_Ve_large {y h δ : ℝ} {ρ : ℂ}
    (hδ : 0 < δ) (hyδ : 0 < y - δ) (hh : 0 ≤ h) (hρ0 : 0 < ρ.re) (him : 0 < |ρ.im|) :
    ‖V6i.V3q (fun u => V1e.Ve u h ρ) δ y‖ ≤ 4 * (y + h) ^ (ρ.re + 1) / (δ * |ρ.im| ^ 2) := by
  have hyhδ : 0 < y - δ + h := by linarith
  have hρne : ρ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hρ0; exact lt_irrefl 0 hρ0
  have hρ1ne : ρ + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hcont1 : ContinuousOn (fun u : ℝ => ((u + h : ℝ) : ℂ) ^ ρ) (Set.uIcc (y - δ) y) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hpos : 0 < u + h := by linarith [hu.1]
    exact ((continuousAt_ofReal_cpow hpos ρ).comp
      (f := fun x : ℝ => x + h) (continuous_id.add continuous_const).continuousAt).continuousWithinAt
  have hcont2 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ ρ) (Set.uIcc (y - δ) y) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact (continuousAt_ofReal_cpow (lt_of_lt_of_le hyδ hu.1) ρ).continuousWithinAt
  have hint_shift :
      (∫ u in (y - δ)..y, ((u + h : ℝ) : ℂ) ^ ρ) =
        (((y + h : ℝ) : ℂ) ^ (ρ + 1) - ((y - δ + h : ℝ) : ℂ) ^ (ρ + 1)) / (ρ + 1) := by
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => (x : ℂ) ^ ρ) h]
    exact integral_ofReal_cpow hyhδ (by linarith) hρ0
  have hint_plain :
      (∫ u in (y - δ)..y, (u : ℂ) ^ ρ) =
        ((y : ℂ) ^ (ρ + 1) - ((y - δ : ℝ) : ℂ) ^ (ρ + 1)) / (ρ + 1) :=
    integral_ofReal_cpow hyδ (by linarith) hρ0
  have heq :
      V6i.V3q (fun u => V1e.Ve u h ρ) δ y =
        (δ : ℂ)⁻¹ *
          ((((y + h : ℝ) : ℂ) ^ (ρ + 1) - ((y - δ + h : ℝ) : ℂ) ^ (ρ + 1)) -
            ((y : ℂ) ^ (ρ + 1) - ((y - δ : ℝ) : ℂ) ^ (ρ + 1))) /
          (ρ * (ρ + 1)) := by
    unfold V6i.V3q V1e.Ve
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
      hint_shift, hint_plain]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp
  rw [heq, norm_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hterm (z : ℝ) (hz0 : 0 < z) (hzle : z ≤ y + h) :
      ‖(z : ℂ) ^ (ρ + 1)‖ ≤ (y + h) ^ (ρ.re + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hz0]
    simp only [Complex.add_re, Complex.one_re]
    exact Real.rpow_le_rpow hz0.le hzle (by linarith)
  have hnum :
      ‖(((y + h : ℝ) : ℂ) ^ (ρ + 1) - ((y - δ + h : ℝ) : ℂ) ^ (ρ + 1)) -
          ((y : ℂ) ^ (ρ + 1) - ((y - δ : ℝ) : ℂ) ^ (ρ + 1))‖ ≤
        4 * (y + h) ^ (ρ.re + 1) := by
    have h1 := norm_sub_le (((y + h : ℝ) : ℂ) ^ (ρ + 1)) (((y - δ + h : ℝ) : ℂ) ^ (ρ + 1))
    have h2 := norm_sub_le ((y : ℂ) ^ (ρ + 1)) (((y - δ : ℝ) : ℂ) ^ (ρ + 1))
    have h0 := norm_sub_le
      (((y + h : ℝ) : ℂ) ^ (ρ + 1) - ((y - δ + h : ℝ) : ℂ) ^ (ρ + 1))
      ((y : ℂ) ^ (ρ + 1) - ((y - δ : ℝ) : ℂ) ^ (ρ + 1))
    have hb1 := hterm (y + h) (by linarith) le_rfl
    have hb2 := hterm (y - δ + h) hyhδ (by linarith)
    have hb3 := hterm y (by linarith) (by linarith)
    have hb4 := hterm (y - δ) hyδ (by linarith)
    linarith
  have hden : |ρ.im| ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
    rw [norm_mul, sq]
    have h1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have h2 : |ρ.im| ≤ ‖ρ + 1‖ := by
      have him1 : (ρ + 1).im = ρ.im := by simp
      simpa only [him1] using Complex.abs_im_le_norm (ρ + 1)
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hnum2 :
      δ⁻¹ * ‖(((y + h : ℝ) : ℂ) ^ (ρ + 1) - ((y - δ + h : ℝ) : ℂ) ^ (ρ + 1)) -
          ((y : ℂ) ^ (ρ + 1) - ((y - δ : ℝ) : ℂ) ^ (ρ + 1))‖ ≤
        δ⁻¹ * (4 * (y + h) ^ (ρ.re + 1)) :=
    mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hδ.le)
  have hyh0 : 0 ≤ y + h := by linarith
  have hres := (div_le_div_of_nonneg_right hnum2 (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos him) hden)
  exact hres.trans_eq (by field_simp)

/-- Linearity of `V6i.V3q` over finite sums of `V1e.Ve`. -/
theorem norm_V3q_sum_Ve_le {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {y h δ : ℝ} (hδ : 0 < δ) (hyδ : 0 < y - δ) (hh : 0 ≤ h) :
    ‖V6i.V3q (fun u => ∑ i ∈ S, V1e.Ve u h (ρ i)) δ y‖ ≤
      ∑ i ∈ S, ‖V6i.V3q (fun u => V1e.Ve u h (ρ i)) δ y‖ := by
  have hint (i : ι) (_hi : i ∈ S) :
      IntervalIntegrable (fun u => V1e.Ve u h (ρ i)) volume (y - δ) y := by
    have hcont : ContinuousOn (fun u => V1e.Ve u h (ρ i)) (Set.uIcc (y - δ) y) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hpos : 0 < u := lt_of_lt_of_le hyδ hu.1
      have hposh : 0 < u + h := by linarith
      have hc1 : ContinuousAt (fun x : ℝ => ((x + h : ℝ) : ℂ) ^ (ρ i)) u :=
        (continuousAt_ofReal_cpow hposh (ρ i)).comp
          (f := fun x : ℝ => x + h) (continuous_id.add continuous_const).continuousAt
      have hc2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (ρ i)) u :=
        continuousAt_ofReal_cpow hpos (ρ i)
      exact ((hc1.sub hc2).div_const (ρ i)).continuousWithinAt
    exact hcont.intervalIntegrable
  unfold V6i.V3q
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  exact norm_sum_le _ _

/-- Unified zeta zero-density bound with exponent `3 * (1 - σ)` for all `1/2 ≤ σ ≤ 1`. -/
theorem zeta_density_three :
    ∃ C : ℝ, 0 < C ∧ ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset Vx.V1o,
      (∀ c ∈ S, σ ≤ c.val.1.re) → (∀ c ∈ S, |c.val.1.im| ≤ T) →
      (S.card : ℝ) ≤ C * T ^ (3 * (1 - σ)) * (Real.log T) ^ 13 := by
  obtain ⟨C0, hC0, hkk⟩ := Vl0.V1kk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog14 : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hlog4096 : 0 < Real.log (4096 : ℝ) := Real.log_pos (by norm_num)
  let Dlow := (39 / Real.log (14 / 13)) * 4096 * Real.log 4096
  let Cnear := (39 / Real.log (14 / 13)) * Real.exp 2 * 8 * 2 * (Real.log 2)⁻¹ ^ 9
  let Eshell := 8 * 2 ^ 10 * C0 + Cnear
  let Ctot := Dlow * (Real.log 2)⁻¹ ^ 13 + 4 * Eshell * (Real.log 2)⁻¹ ^ 2
  refine ⟨Ctot, by dsimp [Ctot, Dlow, Eshell, Cnear]; positivity, ?_⟩
  intro T σ hT hσ hσ1 S hr ht
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hL0 : 0 ≤ Real.log T := hlog2.le.trans hL2
  have hVy_le : OAI.Ostmann.Vy σ ≤ 3 * (1 - σ) := by
    unfold OAI.Ostmann.Vy
    exact div_le_self (by linarith) (by linarith)
  have hpow_nonneg : 0 ≤ T ^ (3 * (1 - σ)) := by positivity
  obtain ⟨J, _hJlo, hJhi, hJlog⟩ := Vio.V1vr T hT
  let Lset := S.filter (fun c => |c.val.1.im| ≤ 4096)
  let U : ℕ → Finset Vx.V1o := fun j => S.filter (fun c =>
    4096 < |c.val.1.im| ∧ (2 : ℝ) ^ j ≤ |c.val.1.im| ∧ |c.val.1.im| ≤ (2 : ℝ) ^ (j + 1))
  have hcover : S ⊆ Lset ∪ (Finset.range (J + 1)).biUnion U := by
    intro c hc
    by_cases hlow : |c.val.1.im| ≤ 4096
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hlow⟩)
    · have hhigh : 4096 < |c.val.1.im| := lt_of_not_ge hlow
      obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near
        (by linarith : (1 : ℝ) ≤ |c.val.1.im|) (by norm_num : (1 : ℝ) < 2)
      have hj : j < J + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
        (hlo.trans (ht c hc) |>.trans_lt hJhi)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hc, hhigh, hlo, hhi.le⟩⟩)
  have hcard : (S.card : ℝ) ≤ (Lset.card : ℝ) + ∑ j ∈ Finset.range (J + 1), ((U j).card : ℝ) := by
    have hn := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast hn
  have hlow : (Lset.card : ℝ) ≤ Dlow :=
    Vam.Vdt 4096 (by norm_num) Lset
      (fun c hc => hσ.trans (hr c (Finset.mem_filter.mp hc).1))
      (fun c hc => (Finset.mem_filter.mp hc).2)
  have hblock (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
      ((U j).card : ℝ) ≤ Eshell * T ^ (3 * (1 - σ)) * (Real.log T) ^ 10 := by
    have hjle : j ≤ J := by have := Finset.mem_range.mp hj; omega
    let H := (2 : ℝ) ^ (j + 1)
    have hHT : H ≤ 2 * T := by
      have hh : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjle
      dsimp [H]; rw [pow_succ]; nlinarith
    by_cases hH : 4096 ≤ H
    · have hHpos : 0 < H := by linarith
      have hL_H : Real.log H ≤ 2 * Real.log T := by
        calc
          Real.log H ≤ Real.log (2 * T) := Real.log_le_log hHpos hHT
          _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 2 * Real.log T := by linarith
      have hLH0 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
      have hHpow : H ^ OAI.Ostmann.Vy σ ≤ 8 * T ^ (3 * (1 - σ)) := by
        have h1 : H ^ OAI.Ostmann.Vy σ ≤ H ^ (3 * (1 - σ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hVy_le
        have h2 : H ^ (3 * (1 - σ)) ≤ (2 * T) ^ (3 * (1 - σ)) :=
          Real.rpow_le_rpow hHpos.le hHT (by linarith)
        have h3 : (2 * T) ^ (3 * (1 - σ)) = (2 : ℝ) ^ (3 * (1 - σ)) * T ^ (3 * (1 - σ)) :=
          Real.mul_rpow (by norm_num) (by linarith)
        have h4 : (2 : ℝ) ^ (3 * (1 - σ)) ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h5 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
        rw [h5] at h4
        calc
          H ^ OAI.Ostmann.Vy σ ≤ (2 : ℝ) ^ (3 * (1 - σ)) * T ^ (3 * (1 - σ)) := by
            rw [← h3]; exact h1.trans h2
          _ ≤ 8 * T ^ (3 * (1 - σ)) := mul_le_mul_of_nonneg_right h4 hpow_nonneg
      by_cases hgapH : 1 / Real.log H ≤ σ - 1 / 2
      · have hσgt : 1 / 2 < σ := by
          have hLHp : 0 < Real.log H :=
            hlog2.trans_le (Real.log_le_log (by norm_num) (by linarith))
          have : 0 < 1 / Real.log H := div_pos one_pos hLHp
          linarith
        have hh := hkk H σ hH hσgt hσ1 hgapH (U j)
          (fun c hc => hr c (Finset.mem_filter.mp hc).1)
          (fun c hc => (Finset.mem_filter.mp hc).2.2.2)
          (fun c hc => by
            have hp : H / 2 = (2 : ℝ) ^ j := by dsimp [H]; rw [pow_succ]; ring
            rw [hp]
            exact (Finset.mem_filter.mp hc).2.2.1)
        calc
          ((U j).card : ℝ) ≤ C0 * H ^ OAI.Ostmann.Vy σ * (Real.log H) ^ 10 := hh
          _ ≤ C0 * (8 * T ^ (3 * (1 - σ))) * (2 * Real.log T) ^ 10 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hHpow hC0.le)
                (pow_le_pow_left₀ hLH0 hL_H 10) (by positivity) (by positivity)
          _ = (8 * 2 ^ 10 * C0) * T ^ (3 * (1 - σ)) * (Real.log T) ^ 10 := by ring
          _ ≤ Eshell * T ^ (3 * (1 - σ)) * (Real.log T) ^ 10 := by
              have hCnear_nn : 0 ≤ Cnear := by dsimp [Cnear]; positivity
              nlinarith [mul_nonneg hpow_nonneg (pow_nonneg hL0 10)]
      · have hnearH : σ ≤ 1 / 2 + 1 / Real.log H := by linarith [not_le.mp hgapH]
        have hcount := Vam.Vdt H (by linarith) (U j)
          (fun c hc => hσ.trans (hr c (Finset.mem_filter.mp hc).1))
          (fun c hc => (Finset.mem_filter.mp hc).2.2.2)
        have hH_le := OAI.Ostmann.V1g7 H σ (by linarith) hσ hσ1 hnearH
        have hlog_raise : Real.log T ≤ (Real.log 2)⁻¹ ^ 9 * (Real.log T) ^ 10 := by
          have hp := pow_le_pow_left₀ hlog2.le hL2 9
          calc
            Real.log T = (Real.log 2)⁻¹ ^ 9 * ((Real.log 2) ^ 9 * Real.log T) := by
              rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlog2.ne', one_pow, one_mul]
            _ ≤ (Real.log 2)⁻¹ ^ 9 * ((Real.log T) ^ 9 * Real.log T) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hL0) (by positivity)
            _ = (Real.log 2)⁻¹ ^ 9 * (Real.log T) ^ 10 := by ring
        calc
          ((U j).card : ℝ) ≤ (39 / Real.log (14 / 13)) * H * Real.log H := hcount
          _ ≤ (39 / Real.log (14 / 13)) * (Real.exp 2 * (8 * T ^ (3 * (1 - σ)))) *
                (2 * Real.log T) := by
              apply mul_le_mul
              · apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact hH_le.trans (mul_le_mul_of_nonneg_left hHpow (Real.exp_pos 2).le)
              · exact hL_H
              · exact hLH0
              · positivity
          _ ≤ (39 / Real.log (14 / 13)) * (Real.exp 2 * (8 * T ^ (3 * (1 - σ)))) *
                (2 * ((Real.log 2)⁻¹ ^ 9 * (Real.log T) ^ 10)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left hlog_raise (by norm_num)
          _ = Cnear * T ^ (3 * (1 - σ)) * (Real.log T) ^ 10 := by dsimp [Cnear]; ring
          _ ≤ Eshell * T ^ (3 * (1 - σ)) * (Real.log T) ^ 10 := by
              have hC0_nn : 0 ≤ 8 * 2 ^ 10 * C0 := by positivity
              nlinarith [mul_nonneg hpow_nonneg (pow_nonneg hL0 10)]
    · have hu : U j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        have hc' := (Finset.mem_filter.mp hc).2
        linarith [hc'.1, hc'.2.2]
      rw [hu, Finset.card_empty, Nat.cast_zero]
      dsimp [Eshell, Cnear]; positivity
  have hsum : (∑ j ∈ Finset.range (J + 1), ((U j).card : ℝ)) ≤
      4 * Eshell * T ^ (3 * (1 - σ)) * (Real.log T) ^ 11 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (J + 1), Eshell * T ^ (3 * (1 - σ)) * (Real.log T) ^ 10 :=
          Finset.sum_le_sum hblock
      _ = ((J + 1 : ℕ) : ℝ) * (Eshell * T ^ (3 * (1 - σ)) * (Real.log T) ^ 10) := by simp
      _ ≤ (4 * Real.log T) * (Eshell * T ^ (3 * (1 - σ)) * (Real.log T) ^ 10) := by
          push_cast
          exact mul_le_mul_of_nonneg_right hJlog (by dsimp [Eshell, Cnear]; positivity)
      _ = 4 * Eshell * T ^ (3 * (1 - σ)) * (Real.log T) ^ 11 := by ring
  have h1_le : 1 ≤ (Real.log 2)⁻¹ ^ 13 * (T ^ (3 * (1 - σ)) * (Real.log T) ^ 13) := by
    have hp : 1 ≤ T ^ (3 * (1 - σ)) := Real.one_le_rpow (by linarith) (by linarith)
    have hl : (Real.log 2) ^ 13 ≤ (Real.log T) ^ 13 := pow_le_pow_left₀ hlog2.le hL2 13
    have hm : (Real.log 2) ^ 13 ≤ T ^ (3 * (1 - σ)) * (Real.log T) ^ 13 :=
      hl.trans (le_mul_of_one_le_left (by positivity) hp)
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ (Real.log 2)⁻¹ ^ 13 by positivity)
    simpa only [← mul_pow, inv_mul_cancel₀ hlog2.ne', one_pow] using hh
  have hraise := Vio.V1r9 (Real.log T) hL2
  calc
    (S.card : ℝ) ≤ Dlow + 4 * Eshell * T ^ (3 * (1 - σ)) * (Real.log T) ^ 11 :=
        hcard.trans (add_le_add hlow hsum)
    _ ≤ Dlow * ((Real.log 2)⁻¹ ^ 13 * (T ^ (3 * (1 - σ)) * (Real.log T) ^ 13)) +
          4 * Eshell * T ^ (3 * (1 - σ)) * ((Real.log 2)⁻¹ ^ 2 * (Real.log T) ^ 13) := by
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le (by dsimp [Dlow]; positivity)
        · exact mul_le_mul_of_nonneg_left hraise (by dsimp [Eshell, Cnear]; positivity)
    _ = Ctot * T ^ (3 * (1 - σ)) * (Real.log T) ^ 13 := by dsimp [Ctot]; ring

/-- Strip discretization for `∑ i ∈ S, X ^ (β i - 1)` under a `3*(1-σ)` zero-density bound. -/
theorem strip_sum_rpow_le {ι : Type*} (S : Finset ι) (β : ι → ℝ)
    (X B_base N₀ δ : ℝ)
    (hX : Real.exp 1 ≤ X) (hB : 1 ≤ B_base) (hN₀ : 0 ≤ N₀)
    (hδ0 : 0 ≤ δ) (_hδhalf : δ ≤ 1 / 2)
    (hβ : ∀ i ∈ S, 1 / 2 ≤ β i ∧ β i ≤ 1 - δ)
    (hdens : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 - δ →
      ((S.filter (fun i => σ ≤ β i)).card : ℝ) ≤ N₀ * B_base ^ (3 * (1 - σ))) :
    (∑ i ∈ S, X ^ (β i - 1)) ≤
      3 * (1 + Real.log X) * N₀ *
        max ((B_base ^ 3 / X) ^ δ) ((B_base ^ 3 / X) ^ (1 / 2 : ℝ)) := by
  classical
  have hXpos : 0 < X := (Real.exp_pos 1).trans_le hX
  have hL1 : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hX
  have hLpos : 0 < Real.log X := by linarith
  let M : ℕ := ⌊Real.log X⌋₊ + 1
  have hMpos : 0 < M := Nat.succ_pos _
  have hMposR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hL_lt_M : Real.log X < (M : ℝ) := by
    dsimp [M]; push_cast; exact Nat.lt_floor_add_one (Real.log X)
  have hM_le : (M : ℝ) ≤ 1 + Real.log X := by
    have hfl : (⌊Real.log X⌋₊ : ℝ) ≤ Real.log X := Nat.floor_le hLpos.le
    dsimp [M]; push_cast; linarith
  let σpt : ℕ → ℝ := fun j => 1 / 2 + (j : ℝ) / (2 * (M : ℝ))
  let cell : ℕ → Finset ι := fun j =>
    S.filter (fun i => σpt j ≤ β i ∧ if j + 1 = M then β i ≤ 1 else β i < σpt (j + 1))
  have hcover : S ⊆ (Finset.range M).biUnion cell := by
    intro i hi
    have hbi := hβ i hi
    let k0 : ℕ := ⌊(β i - 1 / 2) * (2 * (M : ℝ))⌋₊
    let j : ℕ := min (M - 1) k0
    have hjM : j < M := by dsimp [j]; omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjM, Finset.mem_filter.mpr ⟨hi, ?_, ?_⟩⟩
    · have hjle : (j : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast Nat.min_le_right (M - 1) k0
      have hk0le : (k0 : ℝ) ≤ (β i - 1 / 2) * (2 * (M : ℝ)) :=
        Nat.floor_le (mul_nonneg (by linarith [hbi.1]) (by positivity))
      dsimp [σpt]
      have hdiv : (j : ℝ) / (2 * (M : ℝ)) ≤ β i - 1 / 2 :=
        (div_le_iff₀ (by positivity)).mpr (hjle.trans hk0le)
      linarith
    · split_ifs with hlast
      · linarith [hbi.2]
      · have hjk : j = k0 := by
          dsimp [j] at hlast ⊢
          omega
        rw [hjk]
        have hlt : (β i - 1 / 2) * (2 * (M : ℝ)) < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [σpt]
        push_cast
        have hdiv : β i - 1 / 2 < ((k0 : ℝ) + 1) / (2 * (M : ℝ)) :=
          (lt_div_iff₀ (by positivity)).mpr hlt
        linarith
  let a : ℝ := B_base ^ 3 / X
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hcell_bound (j : ℕ) (_hj : j ∈ Finset.range M) :
      (∑ i ∈ cell j, X ^ (β i - 1)) ≤ 3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ)) := by
    by_cases hemp : (cell j).Nonempty
    · obtain ⟨i0, hi0⟩ := hemp
      have hi0S := (Finset.mem_filter.mp hi0).1
      have hi0ge := (Finset.mem_filter.mp hi0).2.1
      have hσlo : 1 / 2 ≤ σpt j := by
        dsimp [σpt]
        have : 0 ≤ (j : ℝ) / (2 * (M : ℝ)) := by positivity
        linarith
      have hσhi : σpt j ≤ 1 - δ := hi0ge.trans (hβ i0 hi0S).2
      have hstep : 1 / (2 * (M : ℝ)) ≤ 1 / (2 * Real.log X) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hXstep : X ^ (1 / (2 * (M : ℝ))) ≤ 3 := by
        calc
          X ^ (1 / (2 * (M : ℝ))) ≤ X ^ (1 / (2 * Real.log X)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_one_gt_d9]) hstep
          _ = Real.exp (Real.log X * (1 / (2 * Real.log X))) := Real.rpow_def_of_pos hXpos _
          _ = Real.exp (1 / 2) := by congr 1; field_simp
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hterm (i : ι) (hi : i ∈ cell j) :
          X ^ (β i - 1) ≤ 3 * X ^ (σpt j - 1) := by
        have hbi_le : β i ≤ σpt j + 1 / (2 * (M : ℝ)) := by
          have h2 := (Finset.mem_filter.mp hi).2.2
          split_ifs at h2 with hlast
          · have : σpt j + 1 / (2 * (M : ℝ)) = 1 := by
              dsimp [σpt]
              have hM_eq : (j : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hlast
              field_simp
              linarith
            linarith
          · have : σpt (j + 1) = σpt j + 1 / (2 * (M : ℝ)) := by
              dsimp [σpt]; push_cast; ring
            linarith
        calc
          X ^ (β i - 1) ≤ X ^ ((σpt j - 1) + 1 / (2 * (M : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_one_gt_d9]) (by linarith)
          _ = X ^ (σpt j - 1) * X ^ (1 / (2 * (M : ℝ))) := Real.rpow_add hXpos _ _
          _ ≤ X ^ (σpt j - 1) * 3 := mul_le_mul_of_nonneg_left hXstep (by positivity)
          _ = 3 * X ^ (σpt j - 1) := by ring
      have hcard_j : ((cell j).card : ℝ) ≤ N₀ * B_base ^ (3 * (1 - σpt j)) := by
        have hsub : cell j ⊆ S.filter (fun i => σpt j ≤ β i) := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.1⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : ((cell j).card : ℝ) ≤ _).trans
          (hdens (σpt j) hσlo hσhi)
      have hcomb : B_base ^ (3 * (1 - σpt j)) * X ^ (σpt j - 1) = a ^ (1 - σpt j) := by
        dsimp [a]
        rw [Real.div_rpow (by positivity) hXpos.le,
          ← Real.rpow_natCast B_base 3, ← Real.rpow_mul (by positivity),
          div_eq_mul_inv, ← Real.rpow_neg hXpos.le]
        congr 1; congr 1; ring
      have ha_t : a ^ (1 - σpt j) ≤ max (a ^ δ) (a ^ (1 / 2 : ℝ)) := by
        have ht1 : δ ≤ 1 - σpt j := by linarith
        have ht2 : 1 - σpt j ≤ 1 / 2 := by linarith
        by_cases ha1 : 1 ≤ a
        · exact (Real.rpow_le_rpow_of_exponent_le ha1 ht2).trans (le_max_right _ _)
        · have ha_le : a ≤ 1 := le_of_not_ge ha1
          exact (Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le ht1).trans (le_max_left _ _)
      calc
        (∑ i ∈ cell j, X ^ (β i - 1)) ≤ ∑ _i ∈ cell j, (3 * X ^ (σpt j - 1)) :=
          Finset.sum_le_sum hterm
        _ = ((cell j).card : ℝ) * (3 * X ^ (σpt j - 1)) := by simp
        _ ≤ (N₀ * B_base ^ (3 * (1 - σpt j))) * (3 * X ^ (σpt j - 1)) :=
          mul_le_mul_of_nonneg_right hcard_j (by positivity)
        _ = 3 * N₀ * (B_base ^ (3 * (1 - σpt j)) * X ^ (σpt j - 1)) := by ring
        _ = 3 * N₀ * a ^ (1 - σpt j) := by rw [hcomb]
        _ ≤ 3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left ha_t (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
      have : 0 ≤ max (a ^ δ) (a ^ (1 / 2 : ℝ)) :=
        (Real.rpow_nonneg ha_pos.le δ).trans (le_max_left _ _)
      positivity
  have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) cell := by
    intro j1 hj1 j2 hj2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    have hj1' : j1 < M := Finset.mem_range.mp hj1
    have hj2' : j2 < M := Finset.mem_range.mp hj2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hne1 : j1 + 1 ≠ M := by omega
      have h1' : β i < σpt (j1 + 1) := by simpa [hne1] using h1.2
      have hle : σpt (j1 + 1) ≤ σpt j2 := by
        dsimp [σpt]
        have hcast : ((j1 + 1 : ℕ) : ℝ) ≤ (j2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        gcongr
      linarith [h2.1]
    · have hne2 : j2 + 1 ≠ M := by omega
      have h2' : β i < σpt (j2 + 1) := by simpa [hne2] using h2.2
      have hle : σpt (j2 + 1) ≤ σpt j1 := by
        dsimp [σpt]
        have hcast : ((j2 + 1 : ℕ) : ℝ) ≤ (j1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        gcongr
      linarith [h1.1]
  calc
    (∑ i ∈ S, X ^ (β i - 1))
        ≤ ∑ i ∈ (Finset.range M).biUnion cell, X ^ (β i - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range M, ∑ i ∈ cell j, X ^ (β i - 1) :=
      Finset.sum_biUnion hdisj
    _ ≤ ∑ _j ∈ Finset.range M, (3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ))) :=
      Finset.sum_le_sum hcell_bound
    _ = (M : ℝ) * (3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ))) := by simp
    _ ≤ (1 + Real.log X) * (3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ))) := by
      have : 0 ≤ max (a ^ δ) (a ^ (1 / 2 : ℝ)) :=
        (Real.rpow_nonneg ha_pos.le δ).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hM_le (by positivity)
    _ = 3 * (1 + Real.log X) * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ)) := by ring

/-- Helper: polylog divided by positive power tends to 0. -/
theorem eventually_polylog_le_rpow (C : ℝ) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, C * (Real.log X) ^ k ≤ X ^ α := by
  have h1 : Tendsto (fun X : ℝ => (Real.log X) ^ k / X ^ α) atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hα).tendsto_div_nhds_zero
    exact ht.congr' (by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (0 : ℝ)] with X _
      rw [Real.rpow_natCast])
  have h2 : Tendsto (fun X : ℝ => C * ((Real.log X) ^ k / X ^ α)) atTop (𝓝 0) := by
    simpa [mul_zero] using h1.const_mul C
  filter_upwards [h2.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)]
    with X hlt hXp
  have hdiv : C * (Real.log X) ^ k / X ^ α ≤ 1 := by
    rw [mul_div_assoc]; exact hlt.le
  exact (div_le_one (Real.rpow_pos_of_pos hXp α)).mp hdiv

/-- Abstract pointwise bound on the smoothed zero sum over critical-strip zeros up to `X^(3/4)`. -/
theorem zero_sum_bound_abstract (K C₀ : ℕ) (K₀ K₁ : ℝ) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ Q y h : ℝ, 1 ≤ Q → Q ≤ (Real.log X) ^ K →
      X / 4 ≤ y → y ≤ X → X ^ (72 / 100 : ℝ) ≤ h → h ≤ X / 2 →
      ∀ {ι : Type*} (S : Finset ι) (ρ : ι → ℂ),
      (∀ i ∈ S, 0 < (ρ i).re ∧ (ρ i).re < 1) →
      (∀ i ∈ S, |(ρ i).im| ≤ X ^ (3 / 4 : ℝ)) →
      (∀ i ∈ S, (ρ i).re ≤ 1 - V1l.V2j (10 * (C₀ + 20)) X) →
      (∀ t : ℝ, 2 ≤ t →
        ((S.filter (fun i => |(ρ i).im| ≤ t)).card : ℝ) ≤
          K₀ * (t + 1) * Real.log (Q * (t + 2))) →
      (∀ t σ : ℝ, 2 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
        ((S.filter (fun i => |(ρ i).im| ≤ t ∧ σ ≤ (ρ i).re)).card : ℝ) ≤
          K₁ * (Q ^ 2 * t) ^ (3 * (1 - σ)) * (Real.log (Q * t)) ^ 13) →
      (∑ i ∈ S, ‖V6i.V3q (fun u => V1e.Ve u h (ρ i)) (X ^ (3 / 5 : ℝ)) y‖) ≤
        h / (4 * (Real.log X) ^ C₀) := by
  let A₀ : ℕ := 10 * (C₀ + 20)
  have hev_log_big := Real.tendsto_log_atTop.eventually_ge_atTop (4 : ℝ)
  have hev_vk := V1l.Vgn A₀
  have hev_Q_pow : ∀ᶠ X : ℝ in atTop, ((Real.log X) ^ K) ^ 6 ≤ X ^ (3 / 100 : ℝ) := by
    filter_upwards [eventually_polylog_le_rpow 1 (6 * K) (by norm_num : (0 : ℝ) < 3 / 100)] with X hX
    rw [one_mul] at hX
    rw [← pow_mul, Nat.mul_comm K 6]
    exact hX
  have hev_Q_X : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ K ≤ X ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_polylog_le_rpow 1 K (by norm_num : (0 : ℝ) < 1 / 4)] with X hX
    simpa using hX
  have hev_δ : ∀ᶠ X : ℝ in atTop, 8 * X ^ (3 / 5 : ℝ) ≤ X := by
    filter_upwards [eventually_polylog_le_rpow 8 0 (by norm_num : (0 : ℝ) < 2 / 5),
      eventually_gt_atTop (0 : ℝ)] with X hX hXp
    simp only [pow_zero, mul_one] at hX
    calc
      8 * X ^ (3 / 5 : ℝ) ≤ X ^ (2 / 5 : ℝ) * X ^ (3 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ ((2 / 5 : ℝ) + 3 / 5) := (Real.rpow_add hXp _ _).symm
      _ = X := by norm_num
  -- Budget constants for the 5 sub-sums (each bounded by h / (20 * (log X)^C₀)):
  have hB1 : ∀ᶠ X : ℝ in atTop,
      20 * (120 * K₀ * (Real.log X) ^ (C₀ + 1)) ≤ (Real.log X) ^ (3 * (A₀ + 14)) := by
    have hlt : C₀ + 1 < 3 * (A₀ + 14) := by dsimp [A₀]; omega
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
        (max 1 (20 * (120 * K₀)))] with X hX
    have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hX
    have hLc : 20 * (120 * K₀) ≤ Real.log X := (le_max_right _ _).trans hX
    calc
      20 * (120 * K₀ * (Real.log X) ^ (C₀ + 1))
          = (20 * (120 * K₀)) * (Real.log X) ^ (C₀ + 1) := by ring
      _ ≤ (Real.log X) * (Real.log X) ^ (C₀ + 1) :=
          mul_le_mul_of_nonneg_right hLc (by positivity)
      _ = (Real.log X) ^ (C₀ + 2) := by rw [← pow_succ']
      _ ≤ (Real.log X) ^ (3 * (A₀ + 14)) := pow_le_pow_right₀ hL1 (by dsimp [A₀]; omega)
  have hB2 : ∀ᶠ X : ℝ in atTop,
      20 * (10000 * K₀ * (Real.log X) ^ (C₀ + 2)) ≤ X ^ (22 / 100 : ℝ) := by
    filter_upwards [eventually_polylog_le_rpow (20 * (10000 * K₀)) (C₀ + 2) (by norm_num : (0 : ℝ) < 22 / 100)]
      with X hX
    linarith [hX]
  have hB3 : ∀ᶠ X : ℝ in atTop,
      20 * (2500000 * K₁ * (Real.log X) ^ (C₀ + 15)) ≤ (Real.log X) ^ (3 * (C₀ + 20)) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
        (max 1 (20 * (2500000 * K₁)))] with X hX
    have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hX
    have hLc : 20 * (2500000 * K₁) ≤ Real.log X := (le_max_right _ _).trans hX
    calc
      20 * (2500000 * K₁ * (Real.log X) ^ (C₀ + 15))
          = (20 * (2500000 * K₁)) * (Real.log X) ^ (C₀ + 15) := by ring
      _ ≤ (Real.log X) * (Real.log X) ^ (C₀ + 15) :=
          mul_le_mul_of_nonneg_right hLc (by positivity)
      _ = (Real.log X) ^ (C₀ + 16) := by rw [← pow_succ']
      _ ≤ (Real.log X) ^ (3 * (C₀ + 20)) := pow_le_pow_right₀ hL1 (by omega)
  have hB4 : ∀ᶠ X : ℝ in atTop,
      20 * (10000000 * K₁ * (Real.log X) ^ (C₀ + 3 * K + 15)) ≤ X ^ (1 / 100 : ℝ) := by
    filter_upwards [eventually_polylog_le_rpow (20 * (10000000 * K₁)) (C₀ + 3 * K + 15) (by norm_num : (0 : ℝ) < 1 / 100)]
      with X hX
    linarith [hX]
  have hB5 : ∀ᶠ X : ℝ in atTop,
      20 * (100000000 * K₁ * (Real.log X) ^ (C₀ + 3 * K + 15)) ≤ X ^ (2 / 100 : ℝ) := by
    filter_upwards [eventually_polylog_le_rpow (20 * (100000000 * K₁)) (C₀ + 3 * K + 15) (by norm_num : (0 : ℝ) < 2 / 100)]
      with X hX
    linarith [hX]
  have hall := ((((((((hev_log_big.and hev_vk).and hev_Q_pow).and hev_Q_X).and hev_δ).and
    hB1).and hB2).and hB3).and hB4).and hB5
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hall
  refine ⟨max X₀ (max 16 (Real.exp 4)), le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro X hX Q y h hQ1 hQK hy_lo hy_hi hh_lo hh_hi ι S ρ hstrip hheight hvk htriv hdens
  classical
  have hXX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXe4 : Real.exp 4 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXe1 : Real.exp 1 ≤ X := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 4)).trans hXe4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hL4, ⟨_, _, hvk0, hvkhalf⟩⟩, hQ6⟩, hQX⟩, hδ8⟩,
    hB1X⟩, hB2X⟩, hB3X⟩, hB4X⟩, hB5X⟩ := hX₀ X hXX₀
  have hLpos : 0 < Real.log X := by linarith
  have hLp_nn : 0 ≤ Real.log X := hLpos.le
  let δsm : ℝ := X ^ (3 / 5 : ℝ)
  have hδpos : 0 < δsm := Real.rpow_pos_of_pos hXp _
  have hyδ_ge : X / 8 ≤ y - δsm := by dsimp [δsm]; linarith
  have hyδ_pos : 0 < y - δsm := by linarith
  have hyh_le : y + h ≤ 2 * X := by linarith
  have hhp : 0 < h := (Real.rpow_pos_of_pos hXp _).trans_le hh_lo
  have hU_ge : 2 ≤ X ^ (3 / 4 : ℝ) := by
    have h1 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 := Real.rpow_le_rpow (by norm_num) hX16 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith
  -- Choose dyadic cover 2^J ≥ X^(3/4)
  obtain ⟨J, hJlo, hJhi, hJlog⟩ := Vio.V1vr (X ^ (3 / 4 : ℝ)) hU_ge
  have hJ_le : ((J + 1 : ℕ) : ℝ) ≤ 3 * Real.log X := by
    have hlogU : Real.log (X ^ (3 / 4 : ℝ)) = (3 / 4 : ℝ) * Real.log X := by
      rw [Real.log_rpow hXp]
    push_cast
    linarith [hJlog, hlogU]
  let term : ι → ℝ := fun i => ‖V6i.V3q (fun u => V1e.Ve u h (ρ i)) δsm y‖
  have hterm_nn : ∀ i, 0 ≤ term i := fun _ => norm_nonneg _
  -- Helper: X^(-V2j A₀ X) ≤ (log X)^(-(3*(A₀+14)))
  have hvk_full : X ^ (-V1l.V2j A₀ X) = ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹ := by
    have h1 := V1l.V20i A₀ (show 1 < X by linarith)
    calc
      X ^ (-V1l.V2j A₀ X) = X ^ ((-V1l.V2j A₀ X / 3) * (3 : ℕ)) := by congr 1; push_cast; ring
      _ = (X ^ (-V1l.V2j A₀ X / 3)) ^ (3 : ℕ) := Real.rpow_mul_natCast hXp.le _ 3
      _ = (((Real.log X) ^ (A₀ + 14))⁻¹) ^ 3 := by rw [h1]
      _ = ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹ := by
          rw [inv_pow, ← pow_mul, Nat.mul_comm (A₀ + 14) 3]
  have hvk_tenth : X ^ (-V1l.V2j A₀ X / 10) ≤ ((Real.log X) ^ (3 * (C₀ + 20)))⁻¹ := by
    have hloglog_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
    have hexp_le : -V1l.V2j A₀ X / 10 ≤
        -((3 * (C₀ + 20) : ℕ) : ℝ) * Real.log (Real.log X) / Real.log X := by
      unfold V1l.V2j
      dsimp [A₀]
      have hnum : ((3 * (C₀ + 20) : ℕ) : ℝ) * 10 ≤ (3 * (10 * (C₀ + 20) + 14 : ℕ) : ℝ) := by
        push_cast; linarith
      have hm := mul_le_mul_of_nonneg_right hnum hloglog_nn
      rw [neg_div, div_div, ← neg_div]
      apply (div_le_div_iff₀ (by positivity) hLpos).mpr
      nlinarith only [hm, hLpos]
    calc
      X ^ (-V1l.V2j A₀ X / 10)
          ≤ X ^ (-((3 * (C₀ + 20) : ℕ) : ℝ) * Real.log (Real.log X) / Real.log X) :=
        Real.rpow_le_rpow_of_exponent_le hX1 hexp_le
      _ = (Real.log X) ^ (-((3 * (C₀ + 20) : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos hXp, Real.rpow_def_of_pos hLpos]
        congr 1
        field_simp
      _ = ((Real.log X) ^ (3 * (C₀ + 20)))⁻¹ := by
        rw [Real.rpow_neg hLp_nn, Real.rpow_natCast]
  -- Partition S into S_low (|im| ≤ 2), S_left_hi (|im| > 2, re < 1/2), S_right_hi (|im| > 2, re ≥ 1/2)
  let S_low := S.filter (fun i => |(ρ i).im| ≤ 2)
  let S_left := S.filter (fun i => 2 < |(ρ i).im| ∧ (ρ i).re < 1 / 2)
  let S_right := S.filter (fun i => 2 < |(ρ i).im| ∧ 1 / 2 ≤ (ρ i).re)
  have hpart : S ⊆ S_low ∪ (S_left ∪ S_right) := by
    intro i hi
    by_cases h1 : |(ρ i).im| ≤ 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
    · have h1' : 2 < |(ρ i).im| := lt_of_not_ge h1
      by_cases h2 : (ρ i).re < 1 / 2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1', h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hi, h1', le_of_not_gt h2⟩))
  -- 1. Bound on S_low
  have hS_low : (∑ i ∈ S_low, term i) ≤ h / (20 * (Real.log X) ^ C₀) := by
    have h4Q_le : 4 * Q ≤ X := by
      have hQle : Q ≤ X ^ (1 / 4 : ℝ) := hQK.trans hQX
      have h4le : (4 : ℝ) ≤ X ^ (3 / 4 : ℝ) := by
        have h1 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        have h2 := Real.rpow_le_rpow (by norm_num) hX16 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        linarith
      calc
        4 * Q ≤ X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := mul_le_mul h4le hQle (by positivity) (by positivity)
        _ = X ^ ((3 / 4 : ℝ) + 1 / 4) := (Real.rpow_add hXp _ _).symm
        _ = X := by norm_num
    have hcard_low : (S_low.card : ℝ) ≤ 3 * K₀ * Real.log X := by
      have h1 := htriv 2 le_rfl
      have hlog4Q : Real.log (Q * (2 + 2)) ≤ Real.log X :=
        Real.log_le_log (by positivity) (by linarith)
      calc
        (S_low.card : ℝ) ≤ K₀ * (2 + 1) * Real.log (Q * (2 + 2)) := h1
        _ = (K₀ * 3) * Real.log (Q * (2 + 2)) := by ring
        _ ≤ (K₀ * 3) * Real.log X := mul_le_mul_of_nonneg_left hlog4Q (by positivity)
        _ = 3 * K₀ * Real.log X := by ring
    have hpt (i : ι) (hi : i ∈ S_low) :
        term i ≤ 8 * h * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹ := by
      have hiS := (Finset.mem_filter.mp hi).1
      have hs := hstrip i hiS
      have hv := hvk i hiS
      have h1 := norm_V3q_Ve_small hδpos hyδ_pos hhp.le hs.1 hs.2.le
      have h2 : (y - δsm) ^ ((ρ i).re - 1) ≤ (X / 8) ^ ((ρ i).re - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hyδ_ge (by linarith)
      have h3 : (X / 8) ^ ((ρ i).re - 1) ≤ 8 * X ^ ((ρ i).re - 1) := by
        rw [Real.div_rpow hXp.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
        have h8 : (8 : ℝ) ^ (-((ρ i).re - 1)) ≤ (8 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_one] at h8
        calc
          X ^ ((ρ i).re - 1) * (8 : ℝ) ^ (-((ρ i).re - 1))
              ≤ X ^ ((ρ i).re - 1) * 8 := mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = 8 * X ^ ((ρ i).re - 1) := by ring
      have h4 : X ^ ((ρ i).re - 1) ≤ X ^ (-V1l.V2j A₀ X) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      rw [hvk_full] at h4
      calc
        term i ≤ h * (y - δsm) ^ ((ρ i).re - 1) := h1
        _ ≤ h * (8 * X ^ ((ρ i).re - 1)) := mul_le_mul_of_nonneg_left (h2.trans h3) hhp.le
        _ ≤ h * (8 * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by norm_num)) hhp.le
        _ = 8 * h * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹ := by ring
    calc
      (∑ i ∈ S_low, term i) ≤ ∑ _i ∈ S_low, (8 * h * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹) :=
          Finset.sum_le_sum hpt
      _ = (S_low.card : ℝ) * (8 * h * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹) := by simp
      _ ≤ (3 * K₀ * Real.log X) * (8 * h * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹) :=
          mul_le_mul_of_nonneg_right hcard_low (by positivity)
      _ = 24 * K₀ * h * Real.log X / (Real.log X) ^ (3 * (A₀ + 14)) := by ring
      _ ≤ h / (20 * (Real.log X) ^ C₀) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 20 * (24 * K₀ * (Real.log X) ^ (C₀ + 1)) ≤ (Real.log X) ^ (3 * (A₀ + 14)) := by
            have : 0 ≤ K₀ * (Real.log X) ^ (C₀ + 1) := by positivity
            linarith [hB1X]
          have hm := mul_le_mul_of_nonneg_right h1 hhp.le
          convert hm using 1
          · rw [pow_succ]; ring
          · ring
  -- Helper: dyadic shell cover for |im| > 2
  let shell (Uset : Finset ι) (j : ℕ) : Finset ι :=
    Uset.filter (fun i => (2 : ℝ) ^ j < |(ρ i).im| ∧ |(ρ i).im| ≤ (2 : ℝ) ^ (j + 1))
  have hshell_disj (Uset : Finset ι) :
      Set.PairwiseDisjoint (Finset.range (J + 1) : Set ℕ) (shell Uset) := by
    intro j1 _ j2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith [h1.2, h2.1]
    · have hpow : (2 : ℝ) ^ (j2 + 1) ≤ (2 : ℝ) ^ j1 :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      linarith [h2.2, h1.1]
  have hshell_cover (Uset : Finset ι) (hUsub : Uset ⊆ S) (hUgt : ∀ i ∈ Uset, 2 < |(ρ i).im|) :
      Uset ⊆ (Finset.range (J + 1)).biUnion (shell Uset) := by
    intro i hi
    have hgt := hUgt i hi
    have hle := hheight i (hUsub hi)
    obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ |(ρ i).im|) (by norm_num : (1 : ℝ) < 2)
    have hlt_or_eq : (2 : ℝ) ^ j < |(ρ i).im| ∨ (2 : ℝ) ^ j = |(ρ i).im| := lt_or_eq_of_le hlo
    rcases hlt_or_eq with hstrict | heq
    · have hj : j < J + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
        (hlo.trans hle |>.trans_lt hJhi)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_filter.mpr ⟨hi, hstrict, hhi.le⟩⟩
    · have hjpos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero] at heq
        linarith
      have hprev : (2 : ℝ) ^ (j - 1) < |(ρ i).im| := by
        rw [← heq]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
      have hcur : |(ρ i).im| ≤ (2 : ℝ) ^ ((j - 1) + 1) := by
        rw [show (j - 1) + 1 = j by omega, heq]
      have hj : j - 1 < J + 1 := by
        have h1 : j < J + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
          (hlo.trans hle |>.trans_lt hJhi)
        omega
      exact Finset.mem_biUnion.mpr ⟨j - 1, Finset.mem_range.mpr hj,
        Finset.mem_filter.mpr ⟨hi, hprev, hcur⟩⟩
  -- 2. Bound on S_left
  have hS_left : (∑ i ∈ S_left, term i) ≤ h / (20 * (Real.log X) ^ C₀) := by
    have hcov := hshell_cover S_left (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2.1)
    have hsh (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
        (∑ i ∈ shell S_left j, term i) ≤ 256 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X := by
      have hjle : j ≤ J := by have := Finset.mem_range.mp hj; omega
      let T : ℝ := (2 : ℝ) ^ (j + 1)
      have hT2 : 2 ≤ T := by
        dsimp [T]; rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        linarith
      have hTp : 0 < T := by linarith
      have hT_le : T ≤ 2 * X ^ (3 / 4 : ℝ) := by
        dsimp [T]; rw [pow_succ]
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjle
        linarith [h2j.trans hJlo]
      have hQT2 : Q * (T + 2) ≤ X ^ 2 := by
        have hQle : Q ≤ X ^ (1 / 4 : ℝ) := hQK.trans hQX
        have hT2le : T + 2 ≤ 4 * X ^ (3 / 4 : ℝ) := by linarith
        calc
          Q * (T + 2) ≤ X ^ (1 / 4 : ℝ) * (4 * X ^ (3 / 4 : ℝ)) :=
            mul_le_mul hQle hT2le (by positivity) (by positivity)
          _ = 4 * (X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ)) := by ring
          _ = 4 * X := by rw [← Real.rpow_add hXp]; norm_num
          _ ≤ X ^ 2 := by nlinarith only [hX16]
      have hlogQT2 : Real.log (Q * (T + 2)) ≤ 2 * Real.log X := by
        calc
          Real.log (Q * (T + 2)) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) hQT2
          _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
      have hcard_j : ((shell S_left j).card : ℝ) ≤ 4 * K₀ * T * Real.log X := by
        have hsub : shell S_left j ⊆ S.filter (fun i => |(ρ i).im| ≤ T) := by
          intro i hi
          obtain ⟨hiL, _, hiT⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiL).1, hiT⟩
        have h1 := (by exact_mod_cast Finset.card_le_card hsub : ((shell S_left j).card : ℝ) ≤ _).trans
          (htriv T hT2)
        have hlog_nn : 0 ≤ Real.log (Q * (T + 2)) := Real.log_nonneg (by nlinarith only [hQ1, hT2])
        calc
          ((shell S_left j).card : ℝ) ≤ K₀ * (T + 1) * Real.log (Q * (T + 2)) := h1
          _ ≤ K₀ * (2 * T) * (2 * Real.log X) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left (by linarith) hK₀.le
              · exact hlogQT2
              · exact hlog_nn
              · positivity
          _ = 4 * K₀ * T * Real.log X := by ring
      by_cases hTsplit : T ≤ X ^ (2 / 5 : ℝ)
      · have hpt (i : ι) (hi : i ∈ shell S_left j) :
            term i ≤ 8 * X ^ (1 / 2 : ℝ) / T := by
          obtain ⟨hiL, hi_lo, _⟩ := Finset.mem_filter.mp hi
          obtain ⟨hiS, _, hre_lt⟩ := Finset.mem_filter.mp hiL
          have hs := hstrip i hiS
          have him_gt : T / 2 < |(ρ i).im| := by dsimp [T]; rw [pow_succ]; linarith
          have him_pos : 0 < |(ρ i).im| := by linarith
          have hm := norm_V3q_Ve_medium hδpos hyδ_pos hhp.le hs.1 him_pos
          have h2X : (y + h) ^ (ρ i).re ≤ 2 * X ^ (1 / 2 : ℝ) := by
            calc
              (y + h) ^ (ρ i).re ≤ (2 * X) ^ (ρ i).re :=
                Real.rpow_le_rpow (by linarith) hyh_le hs.1.le
              _ ≤ (2 * X) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hre_lt.le
              _ = (2 : ℝ) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hXp.le
              _ ≤ 2 * X ^ (1 / 2 : ℝ) := by
                have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                rw [Real.rpow_one] at h2
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
          calc
            term i ≤ 2 * (y + h) ^ (ρ i).re / |(ρ i).im| := hm
            _ ≤ 2 * (2 * X ^ (1 / 2 : ℝ)) / (T / 2) :=
                div_le_div₀ (by positivity) (by linarith) (by positivity) him_gt.le
            _ = 8 * X ^ (1 / 2 : ℝ) / T := by ring
        calc
          (∑ i ∈ shell S_left j, term i) ≤ ∑ _i ∈ shell S_left j, (8 * X ^ (1 / 2 : ℝ) / T) :=
            Finset.sum_le_sum hpt
          _ = ((shell S_left j).card : ℝ) * (8 * X ^ (1 / 2 : ℝ) / T) := by simp
          _ ≤ (4 * K₀ * T * Real.log X) * (8 * X ^ (1 / 2 : ℝ) / T) :=
            mul_le_mul_of_nonneg_right hcard_j (by positivity)
          _ = 32 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X := by field_simp; ring
          _ ≤ 256 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X := by
            have : 0 ≤ K₀ * X ^ (1 / 2 : ℝ) * Real.log X := by positivity
            linarith
      · have hTgt : X ^ (2 / 5 : ℝ) < T := lt_of_not_ge hTsplit
        have hpt (i : ι) (hi : i ∈ shell S_left j) :
            term i ≤ 64 * X ^ (9 / 10 : ℝ) / T ^ 2 := by
          obtain ⟨hiL, hi_lo, _⟩ := Finset.mem_filter.mp hi
          obtain ⟨hiS, _, hre_lt⟩ := Finset.mem_filter.mp hiL
          have hs := hstrip i hiS
          have him_gt : T / 2 < |(ρ i).im| := by dsimp [T]; rw [pow_succ]; linarith
          have him_pos : 0 < |(ρ i).im| := by linarith
          have hl := norm_V3q_Ve_large hδpos hyδ_pos hhp.le hs.1 him_pos
          have h2X : (y + h) ^ ((ρ i).re + 1) ≤ 4 * X ^ (3 / 2 : ℝ) := by
            calc
              (y + h) ^ ((ρ i).re + 1) ≤ (2 * X) ^ ((ρ i).re + 1) :=
                Real.rpow_le_rpow (by linarith) hyh_le (by linarith [hs.1])
              _ ≤ (2 * X) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = (2 : ℝ) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hXp.le
              _ ≤ 4 * X ^ (3 / 2 : ℝ) := by
                have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                have h24 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
                rw [h24] at h2
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
          have hsq : (T / 2) ^ 2 ≤ |(ρ i).im| ^ 2 :=
            pow_le_pow_left₀ (by positivity) him_gt.le 2
          have hexp : X ^ (3 / 2 : ℝ) / δsm = X ^ (9 / 10 : ℝ) := by
            dsimp [δsm]
            rw [← Real.rpow_sub hXp]
            norm_num
          calc
            term i ≤ 4 * (y + h) ^ ((ρ i).re + 1) / (δsm * |(ρ i).im| ^ 2) := hl
            _ ≤ 4 * (4 * X ^ (3 / 2 : ℝ)) / (δsm * (T / 2) ^ 2) :=
                div_le_div₀ (by positivity) (by linarith) (by positivity)
                  (mul_le_mul_of_nonneg_left hsq hδpos.le)
            _ = 64 * (X ^ (3 / 2 : ℝ) / δsm) / T ^ 2 := by ring
            _ = 64 * X ^ (9 / 10 : ℝ) / T ^ 2 := by rw [hexp]
        have hXT : X ^ (9 / 10 : ℝ) / T ≤ X ^ (1 / 2 : ℝ) := by
          rw [div_le_iff₀ hTp]
          calc
            X ^ (9 / 10 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (2 / 5 : ℝ) := by
              rw [← Real.rpow_add hXp]; norm_num
            _ ≤ X ^ (1 / 2 : ℝ) * T := mul_le_mul_of_nonneg_left hTgt.le (by positivity)
        calc
          (∑ i ∈ shell S_left j, term i) ≤ ∑ _i ∈ shell S_left j, (64 * X ^ (9 / 10 : ℝ) / T ^ 2) :=
            Finset.sum_le_sum hpt
          _ = ((shell S_left j).card : ℝ) * (64 * X ^ (9 / 10 : ℝ) / T ^ 2) := by simp
          _ ≤ (4 * K₀ * T * Real.log X) * (64 * X ^ (9 / 10 : ℝ) / T ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_j (by positivity)
          _ = 256 * K₀ * (X ^ (9 / 10 : ℝ) / T) * Real.log X := by field_simp; ring
          _ ≤ 256 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X := by
            have := mul_le_mul_of_nonneg_left hXT (by positivity : 0 ≤ 256 * K₀)
            exact mul_le_mul_of_nonneg_right this hLp_nn
    calc
      (∑ i ∈ S_left, term i)
          ≤ ∑ i ∈ (Finset.range (J + 1)).biUnion (shell S_left), term i :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => hterm_nn _)
      _ = ∑ j ∈ Finset.range (J + 1), ∑ i ∈ shell S_left j, term i :=
        Finset.sum_biUnion (hshell_disj S_left)
      _ ≤ ∑ _j ∈ Finset.range (J + 1), (256 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X) :=
        Finset.sum_le_sum hsh
      _ = ((J + 1 : ℕ) : ℝ) * (256 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X) := by simp
      _ ≤ (3 * Real.log X) * (256 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X) :=
        mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 768 * K₀ * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by ring
      _ ≤ X ^ (72 / 100 : ℝ) / (20 * (Real.log X) ^ C₀) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 20 * (768 * K₀ * (Real.log X) ^ (C₀ + 2)) ≤ X ^ (22 / 100 : ℝ) := by
            have : 0 ≤ K₀ * (Real.log X) ^ (C₀ + 2) := by positivity
            linarith [hB2X]
          have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ X ^ (1 / 2 : ℝ))
          have hexp : X ^ (1 / 2 : ℝ) * X ^ (22 / 100 : ℝ) = X ^ (72 / 100 : ℝ) := by
            rw [← Real.rpow_add hXp]; norm_num
          rw [hexp] at hm
          convert hm using 1
          rw [pow_add]; ring
      _ ≤ h / (20 * (Real.log X) ^ C₀) := div_le_div_of_nonneg_right hh_lo (by positivity)
  -- 3. Bound on S_right (split dyadic shells into 3 ranges of T = 2^(j+1))
  have hS_right : (∑ i ∈ S_right, term i) ≤ 3 * (h / (20 * (Real.log X) ^ C₀)) := by
    have hcov := hshell_cover S_right (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2.1)
    let R1 := (Finset.range (J + 1)).filter (fun j => (2 : ℝ) ^ (j + 1) ≤ X ^ (29 / 100 : ℝ))
    let R2 := (Finset.range (J + 1)).filter (fun j =>
      X ^ (29 / 100 : ℝ) < (2 : ℝ) ^ (j + 1) ∧ (2 : ℝ) ^ (j + 1) ≤ X ^ (2 / 5 : ℝ))
    let R3 := (Finset.range (J + 1)).filter (fun j => X ^ (2 / 5 : ℝ) < (2 : ℝ) ^ (j + 1))
    have hRcov : Finset.range (J + 1) ⊆ R1 ∪ (R2 ∪ R3) := by
      intro j hj
      by_cases h1 : (2 : ℝ) ^ (j + 1) ≤ X ^ (29 / 100 : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
      · by_cases h2 : (2 : ℝ) ^ (j + 1) ≤ X ^ (2 / 5 : ℝ)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hj, lt_of_not_ge h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hj, lt_of_not_ge h2⟩))
    -- Shared shell density helper
    have hshell_dens (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
        let T := (2 : ℝ) ^ (j + 1)
        2 ≤ T ∧ T ≤ 2 * X ^ (3 / 4 : ℝ) ∧
        ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
          (((shell S_right j).filter (fun i => σ ≤ (ρ i).re)).card : ℝ) ≤
            (8192 * K₁ * (Real.log X) ^ 13) * (Q ^ 2 * T) ^ (3 * (1 - σ)) := by
      intro T
      have hjle : j ≤ J := by have := Finset.mem_range.mp hj; omega
      have hT2 : 2 ≤ T := by
        dsimp [T]; rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        linarith
      have hT_le : T ≤ 2 * X ^ (3 / 4 : ℝ) := by
        dsimp [T]; rw [pow_succ]
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjle
        linarith [h2j.trans hJlo]
      refine ⟨hT2, hT_le, ?_⟩
      intro σ hσ hσ1
      have hQT : Q * T ≤ X ^ 2 := by
        have hQle : Q ≤ X ^ (1 / 4 : ℝ) := hQK.trans hQX
        calc
          Q * T ≤ X ^ (1 / 4 : ℝ) * (2 * X ^ (3 / 4 : ℝ)) :=
            mul_le_mul hQle hT_le (by positivity) (by positivity)
          _ = 2 * (X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ)) := by ring
          _ = 2 * X := by rw [← Real.rpow_add hXp]; norm_num
          _ ≤ X ^ 2 := by nlinarith only [hX16]
      have hlogQT : Real.log (Q * T) ≤ 2 * Real.log X := by
        calc
          Real.log (Q * T) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) hQT
          _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
      have hsub : (shell S_right j).filter (fun i => σ ≤ (ρ i).re) ⊆
          S.filter (fun i => |(ρ i).im| ≤ T ∧ σ ≤ (ρ i).re) := by
        intro i hi
        obtain ⟨hiSh, hiσ⟩ := Finset.mem_filter.mp hi
        obtain ⟨hiR, _, hiT⟩ := Finset.mem_filter.mp hiSh
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiR).1, hiT, hiσ⟩
      have h1 := (by exact_mod_cast Finset.card_le_card hsub :
          (((shell S_right j).filter (fun i => σ ≤ (ρ i).re)).card : ℝ) ≤ _).trans
        (hdens T σ hT2 hσ hσ1)
      have hlog_nn : 0 ≤ Real.log (Q * T) := Real.log_nonneg (by nlinarith only [hQ1, hT2])
      calc
        (((shell S_right j).filter (fun i => σ ≤ (ρ i).re)).card : ℝ)
            ≤ K₁ * (Q ^ 2 * T) ^ (3 * (1 - σ)) * (Real.log (Q * T)) ^ 13 := h1
        _ ≤ K₁ * (Q ^ 2 * T) ^ (3 * (1 - σ)) * (2 * Real.log X) ^ 13 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlogQT 13) (by positivity)
        _ = (8192 * K₁ * (Real.log X) ^ 13) * (Q ^ 2 * T) ^ (3 * (1 - σ)) := by ring
    -- 3a. R1: T ≤ X^(29/100)
    have hR1 : (∑ j ∈ R1, ∑ i ∈ shell S_right j, term i) ≤ h / (20 * (Real.log X) ^ C₀) := by
      have hsh (j : ℕ) (hj : j ∈ R1) :
          (∑ i ∈ shell S_right j, term i) ≤
            400000 * K₁ * h * (Real.log X) ^ 14 / (Real.log X) ^ (3 * (C₀ + 20)) := by
        obtain ⟨hj_rng, hT29⟩ := Finset.mem_filter.mp hj
        obtain ⟨hT2, _, hd_j⟩ := hshell_dens j hj_rng
        let T := (2 : ℝ) ^ (j + 1)
        have hB1' : 1 ≤ Q ^ 2 * T := by nlinarith only [hQ1, hT2]
        have hstrip_j := strip_sum_rpow_le (shell S_right j) (fun i => (ρ i).re) X
          (Q ^ 2 * T) (8192 * K₁ * (Real.log X) ^ 13) (V1l.V2j A₀ X) hXe1 hB1' (by positivity)
          hvk0 hvkhalf
          (fun i hi => by
            have hiR := (Finset.mem_filter.mp hi).1
            exact ⟨(Finset.mem_filter.mp hiR).2.2, hvk i (Finset.mem_filter.mp hiR).1⟩)
          (fun σ hσ hσδ => hd_j σ hσ (by linarith))
        have ha_le : (Q ^ 2 * T) ^ 3 / X ≤ X ^ (-(1 / 10 : ℝ)) := by
          have hQ6' : Q ^ 6 ≤ X ^ (3 / 100 : ℝ) :=
            (pow_le_pow_left₀ (by positivity) hQK 6).trans hQ6
          have hT3 : T ^ 3 ≤ X ^ (87 / 100 : ℝ) := by
            calc
              T ^ 3 ≤ (X ^ (29 / 100 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hT29 3
              _ = X ^ (87 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; norm_num
          rw [div_le_iff₀ hXp]
          calc
            (Q ^ 2 * T) ^ 3 = Q ^ 6 * T ^ 3 := by ring
            _ ≤ X ^ (3 / 100 : ℝ) * X ^ (87 / 100 : ℝ) :=
              mul_le_mul hQ6' hT3 (by positivity) (by positivity)
            _ = X ^ (-(1 / 10 : ℝ)) * X := by
              rw [← Real.rpow_add hXp, ← Real.rpow_add_one hXp.ne']; norm_num
        have ha_le1 : (Q ^ 2 * T) ^ 3 / X ≤ 1 :=
          ha_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num))
        have hmax : max (((Q ^ 2 * T) ^ 3 / X) ^ V1l.V2j A₀ X)
            (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ)) ≤ ((Real.log X) ^ (3 * (C₀ + 20)))⁻¹ := by
          have hle_left : ((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ) ≤
              ((Q ^ 2 * T) ^ 3 / X) ^ V1l.V2j A₀ X :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) ha_le1 hvkhalf
          rw [max_eq_left hle_left]
          calc
            ((Q ^ 2 * T) ^ 3 / X) ^ V1l.V2j A₀ X
                ≤ (X ^ (-(1 / 10 : ℝ))) ^ V1l.V2j A₀ X :=
              Real.rpow_le_rpow (by positivity) ha_le hvk0
            _ = X ^ (-V1l.V2j A₀ X / 10) := by
              rw [← Real.rpow_mul hXp.le]; congr 1; ring
            _ ≤ ((Real.log X) ^ (3 * (C₀ + 20)))⁻¹ := hvk_tenth
        have hpt (i : ι) (hi : i ∈ shell S_right j) :
            term i ≤ 8 * h * X ^ ((ρ i).re - 1) := by
          have hiS := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
          have hs := hstrip i hiS
          have h1 := norm_V3q_Ve_small hδpos hyδ_pos hhp.le hs.1 hs.2.le
          have h2 : (y - δsm) ^ ((ρ i).re - 1) ≤ (X / 8) ^ ((ρ i).re - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hyδ_ge (by linarith)
          have h3 : (X / 8) ^ ((ρ i).re - 1) ≤ 8 * X ^ ((ρ i).re - 1) := by
            rw [Real.div_rpow hXp.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
            have h8 : (8 : ℝ) ^ (-((ρ i).re - 1)) ≤ 8 := by
              simpa [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by linarith : -((ρ i).re - 1) ≤ 1)
            calc
              X ^ ((ρ i).re - 1) * (8 : ℝ) ^ (-((ρ i).re - 1))
                  ≤ X ^ ((ρ i).re - 1) * 8 := mul_le_mul_of_nonneg_left h8 (by positivity)
              _ = 8 * X ^ ((ρ i).re - 1) := by ring
          calc
            term i ≤ h * (8 * X ^ ((ρ i).re - 1)) :=
              h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hhp.le)
            _ = 8 * h * X ^ ((ρ i).re - 1) := by ring
        calc
          (∑ i ∈ shell S_right j, term i)
              ≤ ∑ i ∈ shell S_right j, (8 * h * X ^ ((ρ i).re - 1)) := Finset.sum_le_sum hpt
          _ = 8 * h * ∑ i ∈ shell S_right j, X ^ ((ρ i).re - 1) := by rw [← Finset.mul_sum]
          _ ≤ 8 * h * (3 * (1 + Real.log X) * (8192 * K₁ * (Real.log X) ^ 13) *
                ((Real.log X) ^ (3 * (C₀ + 20)))⁻¹) :=
              mul_le_mul_of_nonneg_left
                (hstrip_j.trans (mul_le_mul_of_nonneg_left hmax (by positivity))) (by positivity)
          _ ≤ 8 * h * (3 * (2 * Real.log X) * (8192 * K₁ * (Real.log X) ^ 13) *
                ((Real.log X) ^ (3 * (C₀ + 20)))⁻¹) := by gcongr; linarith
          _ = 393216 * K₁ * h * (Real.log X) ^ 14 / (Real.log X) ^ (3 * (C₀ + 20)) := by ring
          _ ≤ 400000 * K₁ * h * (Real.log X) ^ 14 / (Real.log X) ^ (3 * (C₀ + 20)) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have : 0 ≤ K₁ * h * (Real.log X) ^ 14 := by positivity
              linarith
      have hcard_R1 : (R1.card : ℝ) ≤ 3 * Real.log X := by
        have hle : R1.card ≤ J + 1 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range (J + 1))
        exact (by exact_mod_cast hle : (R1.card : ℝ) ≤ ((J + 1 : ℕ) : ℝ)).trans hJ_le
      calc
        (∑ j ∈ R1, ∑ i ∈ shell S_right j, term i)
            ≤ ∑ _j ∈ R1, (400000 * K₁ * h * (Real.log X) ^ 14 / (Real.log X) ^ (3 * (C₀ + 20))) :=
          Finset.sum_le_sum hsh
        _ = (R1.card : ℝ) * (400000 * K₁ * h * (Real.log X) ^ 14 / (Real.log X) ^ (3 * (C₀ + 20))) := by simp
        _ ≤ (3 * Real.log X) * (400000 * K₁ * h * (Real.log X) ^ 14 / (Real.log X) ^ (3 * (C₀ + 20))) :=
          mul_le_mul_of_nonneg_right hcard_R1 (by positivity)
        _ = 1200000 * K₁ * h * (Real.log X) ^ 15 / (Real.log X) ^ (3 * (C₀ + 20)) := by ring
        _ ≤ h / (20 * (Real.log X) ^ C₀) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 20 * (1200000 * K₁ * (Real.log X) ^ (C₀ + 15)) ≤ (Real.log X) ^ (3 * (C₀ + 20)) := by
            have : 0 ≤ K₁ * (Real.log X) ^ (C₀ + 15) := by positivity
            linarith [hB3X]
          have hm := mul_le_mul_of_nonneg_right h1 hhp.le
          convert hm using 1
          · rw [pow_add]; ring
          · ring
    -- 3b. R2: X^(29/100) < T ≤ X^(2/5)
    have hR2 : (∑ j ∈ R2, ∑ i ∈ shell S_right j, term i) ≤ h / (20 * (Real.log X) ^ C₀) := by
      have hsh (j : ℕ) (hj : j ∈ R2) :
          (∑ i ∈ shell S_right j, term i) ≤
            400000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (71 / 100 : ℝ) := by
        obtain ⟨hj_rng, hTgt, hTle⟩ := Finset.mem_filter.mp hj
        obtain ⟨hT2, _, hd_j⟩ := hshell_dens j hj_rng
        let T := (2 : ℝ) ^ (j + 1)
        have hTp : 0 < T := by linarith
        have hB1' : 1 ≤ Q ^ 2 * T := by nlinarith only [hQ1, hT2]
        have hstrip_j := strip_sum_rpow_le (shell S_right j) (fun i => (ρ i).re) X
          (Q ^ 2 * T) (8192 * K₁ * (Real.log X) ^ 13) 0 hXe1 hB1' (by positivity)
          le_rfl (by norm_num)
          (fun i hi => by
            have hiR := (Finset.mem_filter.mp hi).1
            exact ⟨(Finset.mem_filter.mp hiR).2.2, by linarith [(hstrip i (Finset.mem_filter.mp hiR).1).2]⟩)
          (fun σ hσ hσ1 => hd_j σ hσ (by linarith))
        have hmax : (X / T) * max (((Q ^ 2 * T) ^ 3 / X) ^ (0 : ℝ))
            (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ)) ≤
            (Real.log X) ^ (3 * K) * X ^ (71 / 100 : ℝ) := by
          rw [Real.rpow_zero]
          have h1 : (X / T) * 1 ≤ (Real.log X) ^ (3 * K) * X ^ (71 / 100 : ℝ) := by
            have hL3K : 1 ≤ (Real.log X) ^ (3 * K) := one_le_pow₀ (by linarith)
            have hXT : X / T ≤ X ^ (71 / 100 : ℝ) := by
              rw [div_le_iff₀ hTp]
              calc
                X = X ^ (71 / 100 : ℝ) * X ^ (29 / 100 : ℝ) := by
                  rw [← Real.rpow_add hXp]; norm_num
                _ ≤ X ^ (71 / 100 : ℝ) * T := mul_le_mul_of_nonneg_left hTgt.le (by positivity)
            nlinarith only [hXT, hL3K, Real.rpow_nonneg hXp.le (71 / 100 : ℝ)]
          have h2 : (X / T) * (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ)) ≤
              (Real.log X) ^ (3 * K) * X ^ (71 / 100 : ℝ) := by
            have heq : (X / T) * (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ)) =
                Q ^ 3 * X ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by
              rw [Real.div_rpow (by positivity) hXp.le,
                show (Q ^ 2 * T) ^ 3 = (Q ^ 3) ^ 2 * T ^ 3 by ring,
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (Q ^ 3) 2, ← Real.rpow_mul (by positivity),
                Nat.cast_ofNat, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
                ← Real.rpow_natCast T 3, ← Real.rpow_mul hTp.le,
                Nat.cast_ofNat, show (3 : ℝ) * (1 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hTp,
                Real.rpow_one]
              have hXdiv : X / X ^ (1 / 2 : ℝ) = X ^ (1 / 2 : ℝ) := by
                rw [div_eq_iff (by positivity), ← Real.rpow_add hXp]; norm_num
              calc
                X / T * (Q ^ 3 * (T * T ^ (1 / 2 : ℝ)) / X ^ (1 / 2 : ℝ))
                    = Q ^ 3 * (X / X ^ (1 / 2 : ℝ)) * (T / T) * T ^ (1 / 2 : ℝ) := by ring
                _ = Q ^ 3 * X ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by
                    rw [hXdiv, div_self hTp.ne', mul_one]
            rw [heq]
            have hQ3 : Q ^ 3 ≤ (Real.log X) ^ (3 * K) := by
              rw [Nat.mul_comm 3 K, pow_mul]
              exact pow_le_pow_left₀ (by positivity) hQK 3
            have hT12 : T ^ (1 / 2 : ℝ) ≤ X ^ (1 / 5 : ℝ) := by
              calc
                T ^ (1 / 2 : ℝ) ≤ (X ^ (2 / 5 : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow hTp.le hTle (by norm_num)
                _ = X ^ (1 / 5 : ℝ) := by rw [← Real.rpow_mul hXp.le]; norm_num
            calc
              Q ^ 3 * X ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)
                  ≤ (Real.log X) ^ (3 * K) * (X ^ (1 / 2 : ℝ) * X ^ (1 / 5 : ℝ)) := by
                    rw [mul_assoc]
                    exact mul_le_mul hQ3 (mul_le_mul_of_nonneg_left hT12 (by positivity))
                      (by positivity) (by positivity)
              _ = (Real.log X) ^ (3 * K) * X ^ (70 / 100 : ℝ) := by
                    rw [← Real.rpow_add hXp]; norm_num
              _ ≤ (Real.log X) ^ (3 * K) * X ^ (71 / 100 : ℝ) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by positivity)
          rw [mul_max_of_nonneg _ _ (by positivity)]
          exact max_le h1 h2
        have hpt (i : ι) (hi : i ∈ shell S_right j) :
            term i ≤ (8 * (X / T)) * X ^ ((ρ i).re - 1) := by
          obtain ⟨hiR, hi_lo, _⟩ := Finset.mem_filter.mp hi
          have hiS := (Finset.mem_filter.mp hiR).1
          have hs := hstrip i hiS
          have him_gt : T / 2 < |(ρ i).im| := by dsimp [T]; rw [pow_succ]; linarith
          have hm := norm_V3q_Ve_medium hδpos hyδ_pos hhp.le hs.1 (by linarith)
          have h2X : (y + h) ^ (ρ i).re ≤ 2 * X * X ^ ((ρ i).re - 1) := by
            calc
              (y + h) ^ (ρ i).re ≤ (2 * X) ^ (ρ i).re :=
                Real.rpow_le_rpow (by linarith) hyh_le hs.1.le
              _ = (2 : ℝ) ^ (ρ i).re * X ^ (ρ i).re := Real.mul_rpow (by norm_num) hXp.le
              _ ≤ 2 * X ^ (ρ i).re := by
                have h2 : (2 : ℝ) ^ (ρ i).re ≤ 2 := by
                  simpa [Real.rpow_one] using
                    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs.2.le
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
              _ = 2 * X * X ^ ((ρ i).re - 1) := by
                rw [mul_assoc, ← Real.rpow_one_add' hXp.le (by linarith)]
                congr 2; ring
          calc
            term i ≤ 2 * (2 * X * X ^ ((ρ i).re - 1)) / (T / 2) :=
              hm.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) him_gt.le)
            _ = (8 * (X / T)) * X ^ ((ρ i).re - 1) := by ring
        calc
          (∑ i ∈ shell S_right j, term i)
              ≤ ∑ i ∈ shell S_right j, ((8 * (X / T)) * X ^ ((ρ i).re - 1)) := Finset.sum_le_sum hpt
          _ = 8 * (X / T) * ∑ i ∈ shell S_right j, X ^ ((ρ i).re - 1) := by rw [← Finset.mul_sum]
          _ ≤ 8 * (X / T) * (3 * (1 + Real.log X) * (8192 * K₁ * (Real.log X) ^ 13) *
                max (((Q ^ 2 * T) ^ 3 / X) ^ (0 : ℝ)) (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hstrip_j (by positivity)
          _ = 8 * (3 * (1 + Real.log X) * (8192 * K₁ * (Real.log X) ^ 13)) *
                ((X / T) * max (((Q ^ 2 * T) ^ 3 / X) ^ (0 : ℝ)) (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ))) := by
              ring
          _ ≤ 8 * (3 * (2 * Real.log X) * (8192 * K₁ * (Real.log X) ^ 13)) *
                ((Real.log X) ^ (3 * K) * X ^ (71 / 100 : ℝ)) := by
              apply mul_le_mul _ hmax (by positivity) (by positivity)
              gcongr; linarith
          _ = 393216 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (71 / 100 : ℝ) := by
              rw [pow_add]; ring
          _ ≤ 400000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (71 / 100 : ℝ) := by
              have : 0 ≤ K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (71 / 100 : ℝ) := by positivity
              linarith
      have hcard_R2 : (R2.card : ℝ) ≤ 3 * Real.log X := by
        have hle : R2.card ≤ J + 1 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range (J + 1))
        exact (by exact_mod_cast hle : (R2.card : ℝ) ≤ ((J + 1 : ℕ) : ℝ)).trans hJ_le
      calc
        (∑ j ∈ R2, ∑ i ∈ shell S_right j, term i)
            ≤ ∑ _j ∈ R2, (400000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (71 / 100 : ℝ)) :=
          Finset.sum_le_sum hsh
        _ = (R2.card : ℝ) * (400000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (71 / 100 : ℝ)) := by simp
        _ ≤ (3 * Real.log X) * (400000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (71 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_R2 (by positivity)
        _ = 1200000 * K₁ * (Real.log X) ^ (3 * K + 15) * X ^ (71 / 100 : ℝ) := by
          rw [show 3 * K + 15 = (3 * K + 14) + 1 by omega, pow_succ]; ring
        _ ≤ X ^ (72 / 100 : ℝ) / (20 * (Real.log X) ^ C₀) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 20 * (1200000 * K₁ * (Real.log X) ^ (C₀ + 3 * K + 15)) ≤ X ^ (1 / 100 : ℝ) := by
            have : 0 ≤ K₁ * (Real.log X) ^ (C₀ + 3 * K + 15) := by positivity
            linarith [hB4X]
          have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ X ^ (71 / 100 : ℝ))
          have hexp : X ^ (1 / 100 : ℝ) * X ^ (71 / 100 : ℝ) = X ^ (72 / 100 : ℝ) := by
            rw [← Real.rpow_add hXp]; norm_num
          rw [hexp] at hm
          convert hm using 1
          rw [show C₀ + 3 * K + 15 = C₀ + (3 * K + 15) by omega, pow_add]; ring
        _ ≤ h / (20 * (Real.log X) ^ C₀) := div_le_div_of_nonneg_right hh_lo (by positivity)
    -- 3c. R3: T > X^(2/5)
    have hR3 : (∑ j ∈ R3, ∑ i ∈ shell S_right j, term i) ≤ h / (20 * (Real.log X) ^ C₀) := by
      have hsh (j : ℕ) (hj : j ∈ R3) :
          (∑ i ∈ shell S_right j, term i) ≤
            4000000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (70 / 100 : ℝ) := by
        obtain ⟨hj_rng, hTgt⟩ := Finset.mem_filter.mp hj
        obtain ⟨hT2, _, hd_j⟩ := hshell_dens j hj_rng
        let T := (2 : ℝ) ^ (j + 1)
        have hTp : 0 < T := by linarith
        have hB1' : 1 ≤ Q ^ 2 * T := by nlinarith only [hQ1, hT2]
        have hstrip_j := strip_sum_rpow_le (shell S_right j) (fun i => (ρ i).re) X
          (Q ^ 2 * T) (8192 * K₁ * (Real.log X) ^ 13) 0 hXe1 hB1' (by positivity)
          le_rfl (by norm_num)
          (fun i hi => by
            have hiR := (Finset.mem_filter.mp hi).1
            exact ⟨(Finset.mem_filter.mp hiR).2.2, by linarith [(hstrip i (Finset.mem_filter.mp hiR).1).2]⟩)
          (fun σ hσ hσ1 => hd_j σ hσ (by linarith))
        have hmax : (X ^ (7 / 5 : ℝ) / T ^ 2) * max (((Q ^ 2 * T) ^ 3 / X) ^ (0 : ℝ))
            (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ)) ≤
            (Real.log X) ^ (3 * K) * X ^ (70 / 100 : ℝ) := by
          rw [Real.rpow_zero]
          have h1 : (X ^ (7 / 5 : ℝ) / T ^ 2) * 1 ≤ (Real.log X) ^ (3 * K) * X ^ (70 / 100 : ℝ) := by
            have hL3K : 1 ≤ (Real.log X) ^ (3 * K) := one_le_pow₀ (by linarith)
            have hTsq : X ^ (4 / 5 : ℝ) ≤ T ^ 2 := by
              calc
                X ^ (4 / 5 : ℝ) = (X ^ (2 / 5 : ℝ)) ^ 2 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; norm_num
                _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTgt.le 2
            have hdiv : X ^ (7 / 5 : ℝ) / T ^ 2 ≤ X ^ (3 / 5 : ℝ) := by
              rw [div_le_iff₀ (sq_pos_of_pos hTp)]
              calc
                X ^ (7 / 5 : ℝ) = X ^ (3 / 5 : ℝ) * X ^ (4 / 5 : ℝ) := by
                  rw [← Real.rpow_add hXp]; norm_num
                _ ≤ X ^ (3 / 5 : ℝ) * T ^ 2 := mul_le_mul_of_nonneg_left hTsq (by positivity)
            have h35 : X ^ (3 / 5 : ℝ) ≤ X ^ (70 / 100 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
            nlinarith only [hdiv, h35, hL3K, Real.rpow_nonneg hXp.le (70 / 100 : ℝ)]
          have h2 : (X ^ (7 / 5 : ℝ) / T ^ 2) * (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ)) ≤
              (Real.log X) ^ (3 * K) * X ^ (70 / 100 : ℝ) := by
            have heq : (X ^ (7 / 5 : ℝ) / T ^ 2) * (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ)) =
                Q ^ 3 * (X ^ (9 / 10 : ℝ) / T ^ (1 / 2 : ℝ)) := by
              rw [Real.div_rpow (by positivity) hXp.le,
                show (Q ^ 2 * T) ^ 3 = (Q ^ 3) ^ 2 * T ^ 3 by ring,
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (Q ^ 3) 2, ← Real.rpow_mul (by positivity),
                Nat.cast_ofNat, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
                ← Real.rpow_natCast T 3, ← Real.rpow_mul hTp.le, Nat.cast_ofNat]
              have hX75 : X ^ (7 / 5 : ℝ) = X ^ (9 / 10 : ℝ) * X ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hXp]; norm_num
              have hT2' : T ^ 2 = T ^ (3 * (1 / 2 : ℝ)) * T ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hTp, ← Real.rpow_natCast T 2]; congr 1; norm_num
              rw [hX75, hT2']
              field_simp
            rw [heq]
            have hQ3 : Q ^ 3 ≤ (Real.log X) ^ (3 * K) := by
              rw [Nat.mul_comm 3 K, pow_mul]
              exact pow_le_pow_left₀ (by positivity) hQK 3
            have hT12 : X ^ (1 / 5 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
              calc
                X ^ (1 / 5 : ℝ) = (X ^ (2 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_mul hXp.le]; norm_num
                _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hTgt.le (by norm_num)
            have hdiv : X ^ (9 / 10 : ℝ) / T ^ (1 / 2 : ℝ) ≤ X ^ (70 / 100 : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              calc
                X ^ (9 / 10 : ℝ) = X ^ (70 / 100 : ℝ) * X ^ (1 / 5 : ℝ) := by
                  rw [← Real.rpow_add hXp]; norm_num
                _ ≤ X ^ (70 / 100 : ℝ) * T ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_left hT12 (by positivity)
            exact mul_le_mul hQ3 hdiv (by positivity) (by positivity)
          rw [mul_max_of_nonneg _ _ (by positivity)]
          exact max_le h1 h2
        have hpt (i : ι) (hi : i ∈ shell S_right j) :
            term i ≤ (64 * (X ^ (7 / 5 : ℝ) / T ^ 2)) * X ^ ((ρ i).re - 1) := by
          obtain ⟨hiR, hi_lo, _⟩ := Finset.mem_filter.mp hi
          have hiS := (Finset.mem_filter.mp hiR).1
          have hs := hstrip i hiS
          have him_gt : T / 2 < |(ρ i).im| := by dsimp [T]; rw [pow_succ]; linarith
          have hl := norm_V3q_Ve_large hδpos hyδ_pos hhp.le hs.1 (by linarith)
          have h2X : (y + h) ^ ((ρ i).re + 1) ≤ 4 * X ^ 2 * X ^ ((ρ i).re - 1) := by
            calc
              (y + h) ^ ((ρ i).re + 1) ≤ (2 * X) ^ ((ρ i).re + 1) :=
                Real.rpow_le_rpow (by linarith) hyh_le (by linarith [hs.1])
              _ = (2 : ℝ) ^ ((ρ i).re + 1) * X ^ ((ρ i).re + 1) :=
                Real.mul_rpow (by norm_num) hXp.le
              _ ≤ 4 * X ^ ((ρ i).re + 1) := by
                have h2 : (2 : ℝ) ^ ((ρ i).re + 1) ≤ 4 := by
                  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
                  rw [← h22]
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs.2])
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
              _ = 4 * X ^ 2 * X ^ ((ρ i).re - 1) := by
                rw [mul_assoc, ← Real.rpow_natCast X 2, ← Real.rpow_add hXp]
                congr 2; ring
          have hsq : (T / 2) ^ 2 ≤ |(ρ i).im| ^ 2 :=
            pow_le_pow_left₀ (by positivity) him_gt.le 2
          have hexp : X ^ 2 / δsm = X ^ (7 / 5 : ℝ) := by
            dsimp [δsm]
            rw [← Real.rpow_natCast X 2, ← Real.rpow_sub hXp]; norm_num
          calc
            term i ≤ 4 * (4 * X ^ 2 * X ^ ((ρ i).re - 1)) / (δsm * (T / 2) ^ 2) :=
              hl.trans (div_le_div₀ (by positivity) (by linarith) (by positivity)
                (mul_le_mul_of_nonneg_left hsq hδpos.le))
            _ = 64 * ((X ^ 2 / δsm) / T ^ 2) * X ^ ((ρ i).re - 1) := by ring
            _ = (64 * (X ^ (7 / 5 : ℝ) / T ^ 2)) * X ^ ((ρ i).re - 1) := by rw [hexp]
        calc
          (∑ i ∈ shell S_right j, term i)
              ≤ ∑ i ∈ shell S_right j, ((64 * (X ^ (7 / 5 : ℝ) / T ^ 2)) * X ^ ((ρ i).re - 1)) :=
            Finset.sum_le_sum hpt
          _ = 64 * (X ^ (7 / 5 : ℝ) / T ^ 2) * ∑ i ∈ shell S_right j, X ^ ((ρ i).re - 1) := by
            rw [← Finset.mul_sum]
          _ ≤ 64 * (X ^ (7 / 5 : ℝ) / T ^ 2) * (3 * (1 + Real.log X) * (8192 * K₁ * (Real.log X) ^ 13) *
                max (((Q ^ 2 * T) ^ 3 / X) ^ (0 : ℝ)) (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hstrip_j (by positivity)
          _ = 64 * (3 * (1 + Real.log X) * (8192 * K₁ * (Real.log X) ^ 13)) *
                ((X ^ (7 / 5 : ℝ) / T ^ 2) * max (((Q ^ 2 * T) ^ 3 / X) ^ (0 : ℝ))
                  (((Q ^ 2 * T) ^ 3 / X) ^ (1 / 2 : ℝ))) := by ring
          _ ≤ 64 * (3 * (2 * Real.log X) * (8192 * K₁ * (Real.log X) ^ 13)) *
                ((Real.log X) ^ (3 * K) * X ^ (70 / 100 : ℝ)) := by
              apply mul_le_mul _ hmax (by positivity) (by positivity)
              gcongr; linarith
          _ = 3145728 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (70 / 100 : ℝ) := by
              rw [pow_add]; ring
          _ ≤ 4000000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (70 / 100 : ℝ) := by
              have : 0 ≤ K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (70 / 100 : ℝ) := by positivity
              linarith
      have hcard_R3 : (R3.card : ℝ) ≤ 3 * Real.log X := by
        have hle : R3.card ≤ J + 1 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range (J + 1))
        exact (by exact_mod_cast hle : (R3.card : ℝ) ≤ ((J + 1 : ℕ) : ℝ)).trans hJ_le
      calc
        (∑ j ∈ R3, ∑ i ∈ shell S_right j, term i)
            ≤ ∑ _j ∈ R3, (4000000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (70 / 100 : ℝ)) :=
          Finset.sum_le_sum hsh
        _ = (R3.card : ℝ) * (4000000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (70 / 100 : ℝ)) := by simp
        _ ≤ (3 * Real.log X) * (4000000 * K₁ * (Real.log X) ^ (3 * K + 14) * X ^ (70 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_R3 (by positivity)
        _ = 12000000 * K₁ * (Real.log X) ^ (3 * K + 15) * X ^ (70 / 100 : ℝ) := by
          rw [show 3 * K + 15 = (3 * K + 14) + 1 by omega, pow_succ]; ring
        _ ≤ X ^ (72 / 100 : ℝ) / (20 * (Real.log X) ^ C₀) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 20 * (12000000 * K₁ * (Real.log X) ^ (C₀ + 3 * K + 15)) ≤ X ^ (2 / 100 : ℝ) := by
            have : 0 ≤ K₁ * (Real.log X) ^ (C₀ + 3 * K + 15) := by positivity
            linarith [hB5X]
          have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ X ^ (70 / 100 : ℝ))
          have hexp : X ^ (2 / 100 : ℝ) * X ^ (70 / 100 : ℝ) = X ^ (72 / 100 : ℝ) := by
            rw [← Real.rpow_add hXp]; norm_num
          rw [hexp] at hm
          convert hm using 1
          rw [show C₀ + 3 * K + 15 = C₀ + (3 * K + 15) by omega, pow_add]; ring
        _ ≤ h / (20 * (Real.log X) ^ C₀) := div_le_div_of_nonneg_right hh_lo (by positivity)
    have hRdisj23 : Disjoint R2 R3 := by
      rw [Finset.disjoint_left]
      intro j hj2 hj3
      linarith [(Finset.mem_filter.mp hj2).2.2, (Finset.mem_filter.mp hj3).2]
    have hRdisj1 : Disjoint R1 (R2 ∪ R3) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj23
      have h1 := (Finset.mem_filter.mp hj1).2
      rcases Finset.mem_union.mp hj23 with hj2 | hj3
      · linarith [(Finset.mem_filter.mp hj2).2.1]
      · have h29 : X ^ (29 / 100 : ℝ) ≤ X ^ (2 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        linarith [(Finset.mem_filter.mp hj3).2]
    calc
      (∑ i ∈ S_right, term i)
          ≤ ∑ i ∈ (Finset.range (J + 1)).biUnion (shell S_right), term i :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => hterm_nn _)
      _ = ∑ j ∈ Finset.range (J + 1), ∑ i ∈ shell S_right j, term i :=
        Finset.sum_biUnion (hshell_disj S_right)
      _ ≤ ∑ j ∈ R1 ∪ (R2 ∪ R3), ∑ i ∈ shell S_right j, term i :=
        Finset.sum_le_sum_of_subset_of_nonneg hRcov (fun _ _ _ => Finset.sum_nonneg (fun _ _ => hterm_nn _))
      _ = (∑ j ∈ R1, ∑ i ∈ shell S_right j, term i) +
            ((∑ j ∈ R2, ∑ i ∈ shell S_right j, term i) +
              (∑ j ∈ R3, ∑ i ∈ shell S_right j, term i)) := by
          rw [Finset.sum_union hRdisj1, Finset.sum_union hRdisj23]
      _ ≤ 3 * (h / (20 * (Real.log X) ^ C₀)) := by linarith only [hR1, hR2, hR3]
  -- Combine all 5 parts
  have hSdisj_lr : Disjoint S_left S_right := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    linarith [(Finset.mem_filter.mp hi1).2.2, (Finset.mem_filter.mp hi2).2.2]
  have hSdisj_low : Disjoint S_low (S_left ∪ S_right) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi23
    have h1 := (Finset.mem_filter.mp hi1).2
    rcases Finset.mem_union.mp hi23 with hi2 | hi3
    · linarith [(Finset.mem_filter.mp hi2).2.1]
    · linarith [(Finset.mem_filter.mp hi3).2.1]
  have hsum_all :
      (∑ i ∈ S, term i) ≤
        (∑ i ∈ S_low, term i) + ((∑ i ∈ S_left, term i) + (∑ i ∈ S_right, term i)) := by
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg (f := term) hpart (fun i _ _ => hterm_nn i)
    rwa [Finset.sum_union hSdisj_low, Finset.sum_union hSdisj_lr] at h0
  have h5 : h / (20 * (Real.log X) ^ C₀) +
      (h / (20 * (Real.log X) ^ C₀) + 3 * (h / (20 * (Real.log X) ^ C₀))) =
      h / (4 * (Real.log X) ^ C₀) := by ring
  linarith only [hsum_all, hS_low, hS_left, hS_right, h5]

/-- Pointwise short-interval bound for the principal sum `V7e.V42 h y`. -/
theorem pointwise_V42 (C₀ : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ y h : ℕ, X / 2 ≤ y → y ≤ X →
      (X : ℝ) ^ (72 / 100 : ℝ) ≤ (h : ℝ) → h ≤ X / 4 →
      ‖V7e.V42 h (y : ℝ)‖ ≤ (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) := by
  obtain ⟨Dp, hDp, hV10s⟩ := V86.V10s
  obtain ⟨Cz, hCz, hzdens⟩ := zeta_density_three
  let K₀ : ℝ := 78 / Real.log (14 / 13)
  have hK₀ : 0 < K₀ := div_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨Xabs, hXabs16, habs⟩ := zero_sum_bound_abstract 0 C₀ K₀ Cz hK₀ hCz
  obtain ⟨Xvk, hvk⟩ := Vqx.Vwg (10 * (C₀ + 20))
  have htr : ∀ᶠ X : ℝ in atTop,
      Dp * (X ^ (3 / 5 : ℝ) * Real.log X + Real.sqrt X * Real.log X / X ^ (3 / 5 : ℝ) +
        X ^ 2 * Real.log (X ^ (3 / 4 : ℝ)) / (X ^ (3 / 5 : ℝ) * X ^ (3 / 4 : ℝ))) ≤
      X ^ (72 / 100 : ℝ) / (4 * (Real.log X) ^ C₀) := by
    filter_upwards [eventually_polylog_le_rpow (12 * Dp) (C₀ + 1) (by norm_num : (0 : ℝ) < 7 / 100),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (16 : ℝ)] with X hpoly hL1 hX16
    have hXp : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have h1 : X ^ (3 / 5 : ℝ) * Real.log X ≤ X ^ (65 / 100 : ℝ) * Real.log X :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by linarith)
    have h2 : Real.sqrt X * Real.log X / X ^ (3 / 5 : ℝ) ≤ X ^ (65 / 100 : ℝ) * Real.log X := by
      rw [Real.sqrt_eq_rpow, mul_div_right_comm, ← Real.rpow_sub hXp]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by linarith)
    have h3 : X ^ 2 * Real.log (X ^ (3 / 4 : ℝ)) / (X ^ (3 / 5 : ℝ) * X ^ (3 / 4 : ℝ)) ≤
        X ^ (65 / 100 : ℝ) * Real.log X := by
      rw [Real.log_rpow hXp, ← Real.rpow_add hXp, mul_div_right_comm,
        ← Real.rpow_natCast X 2, ← Real.rpow_sub hXp]
      simp only [Nat.cast_ofNat]
      have hexp : (2 : ℝ) - (3 / 5 + 3 / 4) = 65 / 100 := by norm_num
      rw [hexp]
      nlinarith [Real.rpow_nonneg hXp.le (65 / 100 : ℝ), hL1]
    have hsum : Dp * (X ^ (3 / 5 : ℝ) * Real.log X + Real.sqrt X * Real.log X / X ^ (3 / 5 : ℝ) +
        X ^ 2 * Real.log (X ^ (3 / 4 : ℝ)) / (X ^ (3 / 5 : ℝ) * X ^ (3 / 4 : ℝ))) ≤
        3 * Dp * X ^ (65 / 100 : ℝ) * Real.log X := by
      nlinarith [hDp, h1, h2, h3]
    apply hsum.trans
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ X ^ (65 / 100 : ℝ))
    have hexp : X ^ (7 / 100 : ℝ) * X ^ (65 / 100 : ℝ) = X ^ (72 / 100 : ℝ) := by
      rw [← Real.rpow_add hXp]; norm_num
    rw [hexp] at hm
    convert hm using 1
    rw [pow_succ]; ring
  have hδ_le : ∀ᶠ X : ℝ in atTop, 8 * X ^ (3 / 5 : ℝ) ≤ X := by
    filter_upwards [eventually_polylog_le_rpow 8 0 (by norm_num : (0 : ℝ) < 2 / 5),
      eventually_gt_atTop (0 : ℝ)] with X hX hXp
    simp only [pow_zero, mul_one] at hX
    calc
      8 * X ^ (3 / 5 : ℝ) ≤ X ^ (2 / 5 : ℝ) * X ^ (3 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X := by rw [← Real.rpow_add hXp]; norm_num
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (htr.and hδ_le)
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max (max Xabs Xvk) (max X1 100))
  refine ⟨N0, ?_⟩
  intro X hX y h hy_lo hy_hi hh_lo hh_hi
  have hXR : max (max Xabs Xvk) (max X1 100) ≤ (X : ℝ) :=
    hN0.trans (by exact_mod_cast hX)
  have hXabs_le : Xabs ≤ (X : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hXR)
  have hXvk_le : Xvk ≤ (X : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hXR)
  have hX1_le : X1 ≤ (X : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hXR)
  have hX100 : (100 : ℝ) ≤ (X : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hXR)
  have hX100N : 100 ≤ X := by exact_mod_cast hX100
  have hXp : (0 : ℝ) < (X : ℝ) := by linarith
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  obtain ⟨htrX, hδX⟩ := hX1 (X : ℝ) hX1_le
  let δ : ℝ := (X : ℝ) ^ (3 / 5 : ℝ)
  let U : ℝ := (X : ℝ) ^ (3 / 4 : ℝ)
  have hy_ge : (X : ℝ) / 4 ≤ (y : ℝ) := by
    have : X ≤ 4 * y := by omega
    have hR : (X : ℝ) ≤ 4 * (y : ℝ) := by exact_mod_cast this
    linarith
  have hy_le : (y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hy_hi
  have hy4 : 4 ≤ (y : ℝ) := by linarith
  have hh_le_y : (h : ℝ) ≤ (y : ℝ) := by
    have : h ≤ y := by omega
    exact_mod_cast this
  have hh_le_half : (h : ℝ) ≤ (X : ℝ) / 2 := by
    have : 2 * h ≤ X := by omega
    have hR : 2 * (h : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
    linarith
  have hδ1 : 1 ≤ δ := Real.one_le_rpow (by linarith) (by norm_num)
  have hδhalf_y : δ ≤ (y : ℝ) / 2 := by dsimp [δ]; linarith
  have hU2 : 2 ≤ U := by
    have h1 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 := Real.rpow_le_rpow (by norm_num) (by linarith : (16 : ℝ) ≤ X) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    dsimp [U]; linarith
  have hexp_err := hV10s (y : ℝ) (y : ℝ) δ U h hy4 ⟨le_rfl, by linarith⟩ hh_le_y hδ1 hδhalf_y hU2
  have hexp_le :
      Dp * (δ * Real.log (y : ℝ) + Real.sqrt (y : ℝ) * Real.log (y : ℝ) / δ +
          (y : ℝ) ^ 2 * Real.log U / (δ * U)) ≤
        (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) := by
    have hlogy : Real.log (y : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith) hy_le
    have hlogy0 : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by linarith)
    have hsqrty : Real.sqrt (y : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hy_le
    have hysq : (y : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hy_le 2
    have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
    have hmono :
        Dp * (δ * Real.log (y : ℝ) + Real.sqrt (y : ℝ) * Real.log (y : ℝ) / δ +
            (y : ℝ) ^ 2 * Real.log U / (δ * U)) ≤
          Dp * (δ * Real.log (X : ℝ) + Real.sqrt (X : ℝ) * Real.log (X : ℝ) / δ +
            (X : ℝ) ^ 2 * Real.log U / (δ * U)) := by
      gcongr
    exact hmono.trans (htrX.trans (div_le_div_of_nonneg_right hh_lo (by positivity)))
  have hzero_sum :
      ‖V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ)‖ ≤
        (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) := by
    have hlin := norm_V3q_sum_Ve_le (Vx.V3b U) (fun c => c.val.1)
      (by linarith : 0 < δ) (by linarith : 0 < (y : ℝ) - δ) (Nat.cast_nonneg h)
    refine hlin.trans ?_
    refine habs (X : ℝ) hXabs_le 1 (y : ℝ) (h : ℝ) le_rfl (by simp)
      hy_ge hy_le hh_lo hh_le_half (Vx.V3b U) (fun c => c.val.1)
      (fun c _ => ⟨c.property.1.1, c.property.1.2.1⟩)
      (fun c hc => (Vx.V5l U c).mp hc)
      (fun c hc => hvk (X : ℝ) hXvk_le c (by
        have h1 : |c.val.1.im| ≤ U := (Vx.V5l U c).mp hc
        have h2 : U ≤ (X : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (X : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans h2))
      (fun t ht => by
        have hv := V5s.Vhe t ht ((Vx.V3b U).filter (fun c => |c.val.1.im| ≤ t))
          (fun c hc => (Finset.mem_filter.mp hc).2)
        have hlogt : Real.log t ≤ Real.log (1 * (t + 2)) :=
          Real.log_le_log (by linarith) (by linarith)
        have ht1 : t ≤ t + 1 := by linarith
        have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
        calc
          (((Vx.V3b U).filter (fun c => |c.val.1.im| ≤ t)).card : ℝ)
              ≤ K₀ * t * Real.log t := hv
          _ ≤ K₀ * (t + 1) * Real.log (1 * (t + 2)) := by
              gcongr)
      (fun t σ ht hσ hσ1 => by
        have hd := hzdens t σ ht hσ hσ1
          ((Vx.V3b U).filter (fun c => |c.val.1.im| ≤ t ∧ σ ≤ c.val.1.re))
          (fun c hc => (Finset.mem_filter.mp hc).2.2)
          (fun c hc => (Finset.mem_filter.mp hc).2.1)
        simpa only [one_pow, one_mul] using hd)
  have htri : ‖V7e.V42 h (y : ℝ)‖ ≤
      ‖V7e.V42 h (y : ℝ) + V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ)‖ +
      ‖V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ)‖ := by
    have h1 := norm_sub_le
      (V7e.V42 h (y : ℝ) + V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ))
      (V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ))
    simpa only [add_sub_cancel_right] using h1
  have hhalf : (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) + (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) =
      (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) := by ring
  linarith [htri, hexp_err, hexp_le, hzero_sum, hhalf]

/-- Pointwise short-interval bound for primitive character sums `V7e.V4q χ h y`. -/
theorem pointwise_V4q (K C₀ : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ y h : ℕ, X / 2 ≤ y → y ≤ X →
      (X : ℝ) ^ (72 / 100 : ℝ) ≤ (h : ℝ) → h ≤ X / 4 →
      ∀ χ : OAI.Ostmann.PrimitiveComplexCharacter,
      (χ.modulus : ℝ) ≤ (Real.log (X : ℝ)) ^ K →
      ‖V7e.V4q χ h (y : ℝ)‖ ≤ (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) := by
  obtain ⟨Dn, hDn, hV10t⟩ := BeaumontPolylogBoundary.largeModulus_V10t
  obtain ⟨Cχ, hCχ, hχdens⟩ := OAI.Ostmann.V1f0
  let K₀ : ℝ := 32 / Real.log (14 / 13)
  have hK₀ : 0 < K₀ := div_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨Xabs, _hXabs16, habs⟩ := zero_sum_bound_abstract K C₀ K₀ Cχ hK₀ hCχ
  obtain ⟨Xvk, hvk⟩ := GoldbachPolylogZeroFree.actual_all_zero_gap_polylog (10 * (C₀ + 20)) K
  have htr : ∀ᶠ X : ℝ in atTop,
      Dn * (X ^ (3 / 5 : ℝ) * Real.log X + Real.sqrt X * Real.log X / X ^ (3 / 5 : ℝ) +
        ((Real.log X) ^ K) ^ 2 * X ^ 2 * Real.log ((Real.log X) ^ K * X ^ (3 / 4 : ℝ)) /
          (X ^ (3 / 5 : ℝ) * X ^ (3 / 4 : ℝ))) ≤
      X ^ (72 / 100 : ℝ) / (4 * (Real.log X) ^ C₀) := by
    filter_upwards [
      eventually_polylog_le_rpow (24 * Dn) (2 * K + C₀ + 1) (by norm_num : (0 : ℝ) < 7 / 100),
      eventually_polylog_le_rpow 1 K (by norm_num : (0 : ℝ) < 1 / 4),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (16 : ℝ)] with X hpoly hQX hL1 hX16
    have hXp : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hLK1 : 1 ≤ (Real.log X) ^ K := one_le_pow₀ hL1
    have hL2K1 : 1 ≤ (Real.log X) ^ (2 * K) := one_le_pow₀ hL1
    have h1 : X ^ (3 / 5 : ℝ) * Real.log X ≤
        (Real.log X) ^ (2 * K) * X ^ (65 / 100 : ℝ) * Real.log X := by
      have ha : X ^ (3 / 5 : ℝ) ≤ X ^ (65 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hb : X ^ (3 / 5 : ℝ) * Real.log X ≤ X ^ (65 / 100 : ℝ) * Real.log X :=
        mul_le_mul_of_nonneg_right ha (by linarith)
      nlinarith [mul_nonneg (Real.rpow_nonneg hXp.le (65 / 100 : ℝ)) (by linarith : 0 ≤ Real.log X)]
    have h2 : Real.sqrt X * Real.log X / X ^ (3 / 5 : ℝ) ≤
        (Real.log X) ^ (2 * K) * X ^ (65 / 100 : ℝ) * Real.log X := by
      rw [Real.sqrt_eq_rpow, mul_div_right_comm, ← Real.rpow_sub hXp]
      have ha : X ^ ((1 / 2 : ℝ) - 3 / 5) ≤ X ^ (65 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hb : X ^ ((1 / 2 : ℝ) - 3 / 5) * Real.log X ≤ X ^ (65 / 100 : ℝ) * Real.log X :=
        mul_le_mul_of_nonneg_right ha (by linarith)
      nlinarith [mul_nonneg (Real.rpow_nonneg hXp.le (65 / 100 : ℝ)) (by linarith : 0 ≤ Real.log X)]
    have hlogQU : Real.log ((Real.log X) ^ K * X ^ (3 / 4 : ℝ)) ≤ Real.log X := by
      apply Real.log_le_log (by positivity)
      calc
        (Real.log X) ^ K * X ^ (3 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
          rw [one_mul] at hQX
          exact mul_le_mul_of_nonneg_right hQX (by positivity)
        _ = X := by rw [← Real.rpow_add hXp]; norm_num
    have h3 : ((Real.log X) ^ K) ^ 2 * X ^ 2 * Real.log ((Real.log X) ^ K * X ^ (3 / 4 : ℝ)) /
          (X ^ (3 / 5 : ℝ) * X ^ (3 / 4 : ℝ)) ≤
        (Real.log X) ^ (2 * K) * X ^ (65 / 100 : ℝ) * Real.log X := by
      rw [← pow_mul, Nat.mul_comm K 2, ← Real.rpow_add hXp]
      have hexp : X ^ 2 / X ^ ((3 / 5 : ℝ) + 3 / 4) = X ^ (65 / 100 : ℝ) := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_sub hXp]; norm_num
      calc
        (Real.log X) ^ (2 * K) * X ^ 2 * Real.log ((Real.log X) ^ K * X ^ (3 / 4 : ℝ)) /
            X ^ ((3 / 5 : ℝ) + 3 / 4)
            = (Real.log X) ^ (2 * K) * (X ^ 2 / X ^ ((3 / 5 : ℝ) + 3 / 4)) *
              Real.log ((Real.log X) ^ K * X ^ (3 / 4 : ℝ)) := by ring
        _ = (Real.log X) ^ (2 * K) * X ^ (65 / 100 : ℝ) *
              Real.log ((Real.log X) ^ K * X ^ (3 / 4 : ℝ)) := by rw [hexp]
        _ ≤ (Real.log X) ^ (2 * K) * X ^ (65 / 100 : ℝ) * Real.log X :=
              mul_le_mul_of_nonneg_left hlogQU (by positivity)
    have hsum : Dn * (X ^ (3 / 5 : ℝ) * Real.log X + Real.sqrt X * Real.log X / X ^ (3 / 5 : ℝ) +
        ((Real.log X) ^ K) ^ 2 * X ^ 2 * Real.log ((Real.log X) ^ K * X ^ (3 / 4 : ℝ)) /
          (X ^ (3 / 5 : ℝ) * X ^ (3 / 4 : ℝ))) ≤
        3 * Dn * (Real.log X) ^ (2 * K) * X ^ (65 / 100 : ℝ) * Real.log X := by
      nlinarith [hDn, h1, h2, h3]
    apply hsum.trans
    rw [le_div_iff₀ (by positivity)]
    have hpoly' : 12 * Dn * (Real.log X) ^ (2 * K + C₀ + 1) ≤ X ^ (7 / 100 : ℝ) := by
      have : 0 ≤ Dn * (Real.log X) ^ (2 * K + C₀ + 1) := by positivity
      linarith [hpoly]
    have hm := mul_le_mul_of_nonneg_right hpoly' (by positivity : 0 ≤ X ^ (65 / 100 : ℝ))
    have hexp : X ^ (7 / 100 : ℝ) * X ^ (65 / 100 : ℝ) = X ^ (72 / 100 : ℝ) := by
      rw [← Real.rpow_add hXp]; norm_num
    rw [hexp] at hm
    convert hm using 1
    rw [pow_succ, pow_add]; ring
  have hδ_le : ∀ᶠ X : ℝ in atTop, 8 * X ^ (3 / 5 : ℝ) ≤ X := by
    filter_upwards [eventually_polylog_le_rpow 8 0 (by norm_num : (0 : ℝ) < 2 / 5),
      eventually_gt_atTop (0 : ℝ)] with X hX hXp
    simp only [pow_zero, mul_one] at hX
    calc
      8 * X ^ (3 / 5 : ℝ) ≤ X ^ (2 / 5 : ℝ) * X ^ (3 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X := by rw [← Real.rpow_add hXp]; norm_num
  have hQ_le_y : ∀ᶠ X : ℝ in atTop, 4 * (Real.log X) ^ K ≤ X := by
    filter_upwards [eventually_polylog_le_rpow 4 K (by norm_num : (0 : ℝ) < 1)] with X hX
    simpa [Real.rpow_one] using hX
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp ((htr.and hδ_le).and hQ_le_y)
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max (max Xabs Xvk) (max X1 100))
  refine ⟨N0, ?_⟩
  intro X hX y h hy_lo hy_hi hh_lo hh_hi χ hχK
  have hXR : max (max Xabs Xvk) (max X1 100) ≤ (X : ℝ) :=
    hN0.trans (by exact_mod_cast hX)
  have hXabs_le : Xabs ≤ (X : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hXR)
  have hXvk_le : Xvk ≤ (X : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hXR)
  have hX1_le : X1 ≤ (X : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hXR)
  have hX100 : (100 : ℝ) ≤ (X : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hXR)
  have hX100N : 100 ≤ X := by exact_mod_cast hX100
  have hXp : (0 : ℝ) < (X : ℝ) := by linarith
  obtain ⟨⟨htrX, hδX⟩, hQyX⟩ := hX1 (X : ℝ) hX1_le
  let δ : ℝ := (X : ℝ) ^ (3 / 5 : ℝ)
  let U : ℝ := (X : ℝ) ^ (3 / 4 : ℝ)
  have hy_ge : (X : ℝ) / 4 ≤ (y : ℝ) := by
    have : X ≤ 4 * y := by omega
    have hR : (X : ℝ) ≤ 4 * (y : ℝ) := by exact_mod_cast this
    linarith
  have hy_le : (y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hy_hi
  have hy4 : 4 ≤ (y : ℝ) := by linarith
  have hh_le_y : (h : ℝ) ≤ (y : ℝ) := by
    have : h ≤ y := by omega
    exact_mod_cast this
  have hh_le_half : (h : ℝ) ≤ (X : ℝ) / 2 := by
    have : 2 * h ≤ X := by omega
    have hR : 2 * (h : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
    linarith
  have hδ1 : 1 ≤ δ := Real.one_le_rpow (by linarith) (by norm_num)
  have hδhalf_y : δ ≤ (y : ℝ) / 2 := by dsimp [δ]; linarith
  have hU2 : 2 ≤ U := by
    have h1 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 := Real.rpow_le_rpow (by norm_num) (by linarith : (16 : ℝ) ≤ X) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    dsimp [U]; linarith
  have hχ1 : (1 : ℝ) ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hχ_le_y : (χ.modulus : ℝ) ≤ (y : ℝ) := hχK.trans (by linarith)
  have hexp_err := hV10t χ.modulus χ.positive (y : ℝ) (y : ℝ) δ U h hy4 ⟨le_rfl, by linarith⟩
    hh_le_y hδ1 hδhalf_y hU2 hχ_le_y χ le_rfl
  have hexp_le :
      Dn * (δ * Real.log (y : ℝ) + Real.sqrt (y : ℝ) * Real.log (y : ℝ) / δ +
          (χ.modulus : ℝ) ^ 2 * (y : ℝ) ^ 2 * Real.log ((χ.modulus : ℝ) * U) / (δ * U)) ≤
        (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) := by
    have hlogy : Real.log (y : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith) hy_le
    have hlogy0 : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by linarith)
    have hsqrty : Real.sqrt (y : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hy_le
    have hysq : (y : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hy_le 2
    have hlogχU : Real.log ((χ.modulus : ℝ) * U) ≤ Real.log ((Real.log (X : ℝ)) ^ K * U) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hχK (by positivity))
    have hlogχU0 : 0 ≤ Real.log ((χ.modulus : ℝ) * U) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hχ1 (by linarith))
    have hχsq : (χ.modulus : ℝ) ^ 2 ≤ ((Real.log (X : ℝ)) ^ K) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hχK 2
    have hmono :
        Dn * (δ * Real.log (y : ℝ) + Real.sqrt (y : ℝ) * Real.log (y : ℝ) / δ +
            (χ.modulus : ℝ) ^ 2 * (y : ℝ) ^ 2 * Real.log ((χ.modulus : ℝ) * U) / (δ * U)) ≤
          Dn * (δ * Real.log (X : ℝ) + Real.sqrt (X : ℝ) * Real.log (X : ℝ) / δ +
            ((Real.log (X : ℝ)) ^ K) ^ 2 * (X : ℝ) ^ 2 *
              Real.log ((Real.log (X : ℝ)) ^ K * U) / (δ * U)) := by
      gcongr
    exact hmono.trans (htrX.trans (div_le_div_of_nonneg_right hh_lo (by positivity)))
  have hzero_sum :
      ‖V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ)‖ ≤
        (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) := by
    have hlin := norm_V3q_sum_Ve_le ((OAI.Ostmann.V1 χ).V14 U) (OAI.Ostmann.V1 χ).zeros
      (by linarith : 0 < δ) (by linarith : 0 < (y : ℝ) - δ) (Nat.cast_nonneg h)
    refine hlin.trans ?_
    refine habs (X : ℝ) hXabs_le (χ.modulus : ℝ) (y : ℝ) (h : ℝ) hχ1 hχK
      hy_ge hy_le hh_lo hh_le_half ((OAI.Ostmann.V1 χ).V14 U) (OAI.Ostmann.V1 χ).zeros
      (fun i _ => (OAI.Ostmann.V1 χ).in_strip i)
      (fun i hi => ((OAI.Ostmann.V1 χ).V2r U i).mp hi)
      (fun i hi => hvk (X : ℝ) hXvk_le χ hχK i (by
        have h1 : |((OAI.Ostmann.V1 χ).zeros i).im| ≤ U := ((OAI.Ostmann.V1 χ).V2r U i).mp hi
        have h2 : U ≤ (X : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (X : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans h2))
      (fun t ht => by
        have hsub : ((OAI.Ostmann.V1 χ).V14 U).filter (fun i => |((OAI.Ostmann.V1 χ).zeros i).im| ≤ t) ⊆
            ((OAI.Ostmann.V1 χ).V14 t).filter (fun i => (0 : ℝ) ≤ ((OAI.Ostmann.V1 χ).zeros i).re) := by
          intro i hi
          obtain ⟨_, hit⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨((OAI.Ostmann.V1 χ).V2r t i).mpr hit,
            ((OAI.Ostmann.V1 χ).in_strip i).1.le⟩
        have hcount := (OAI.Ostmann.V1 χ).Vd8 (OAI.Ostmann.V52 χ) t (by linarith)
        have hle_c : ((((OAI.Ostmann.V1 χ).V14 U).filter
            (fun i => |((OAI.Ostmann.V1 χ).zeros i).im| ≤ t)).card : ℝ) ≤
            ((OAI.Ostmann.V1 χ).count 0 t : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        exact hle_c.trans hcount)
      (fun t σ ht hσ hσ1 => by
        have hsub : ((OAI.Ostmann.V1 χ).V14 U).filter
            (fun i => |((OAI.Ostmann.V1 χ).zeros i).im| ≤ t ∧ σ ≤ ((OAI.Ostmann.V1 χ).zeros i).re) ⊆
            ((OAI.Ostmann.V1 χ).V14 t).filter (fun i => σ ≤ ((OAI.Ostmann.V1 χ).zeros i).re) := by
          intro i hi
          obtain ⟨_, hit, hiσ⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨((OAI.Ostmann.V1 χ).V2r t i).mpr hit, hiσ⟩
        have hd := hχdens χ.modulus χ.positive t σ ht hσ hσ1 {χ} (by simp)
        rw [Finset.sum_singleton] at hd
        have hVy : OAI.Ostmann.Vy σ ≤ 3 * (1 - σ) := by
          unfold OAI.Ostmann.Vy
          exact div_le_self (by linarith) (by linarith)
        have hbase1 : 1 ≤ (χ.modulus : ℝ) ^ 2 * t := by nlinarith only [hχ1, ht]
        have hpow_le : ((χ.modulus : ℝ) ^ 2 * t) ^ OAI.Ostmann.Vy σ ≤
            ((χ.modulus : ℝ) ^ 2 * t) ^ (3 * (1 - σ)) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 hVy
        have hlog0 : 0 ≤ Real.log ((χ.modulus : ℝ) * t) := Real.log_nonneg (by nlinarith only [hχ1, ht])
        calc
          ((((OAI.Ostmann.V1 χ).V14 U).filter
              (fun i => |((OAI.Ostmann.V1 χ).zeros i).im| ≤ t ∧ σ ≤ ((OAI.Ostmann.V1 χ).zeros i).re)).card : ℝ)
              ≤ ((OAI.Ostmann.V1 χ).count σ t : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
          _ ≤ Cχ * ((χ.modulus : ℝ) ^ 2 * t) ^ OAI.Ostmann.Vy σ *
                (Real.log ((χ.modulus : ℝ) * t)) ^ 13 := hd
          _ ≤ Cχ * ((χ.modulus : ℝ) ^ 2 * t) ^ (3 * (1 - σ)) *
                (Real.log ((χ.modulus : ℝ) * t)) ^ 13 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCχ.le) (pow_nonneg hlog0 13))
  have htri : ‖V7e.V4q χ h (y : ℝ)‖ ≤
      ‖V7e.V4q χ h (y : ℝ) + V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ)‖ +
      ‖V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ)‖ := by
    have h1 := norm_sub_le
      (V7e.V4q χ h (y : ℝ) + V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ))
      (V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ))
    simpa only [add_sub_cancel_right] using h1
  have hhalf : (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) + (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) =
      (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) := by ring
  linarith [htri, hexp_err, hexp_le, hzero_sum, hhalf]

/-- Pointwise short-interval Siegel-Walfisz for primes in arithmetic progressions
    on `Finset.Ioc y (y + h)` with `X / 2 ≤ y ≤ X`, `X^(72/100) ≤ h ≤ X / 4`, `d ≤ (log X)^K`. -/
theorem pointwise_short_ap (K C₀ : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ y h : ℕ, X / 2 ≤ y → y ≤ X →
      (X : ℝ) ^ (72 / 100 : ℝ) ≤ (h : ℝ) → h ≤ X / 4 →
      ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (Real.log (X : ℝ)) ^ K →
      ∀ r : ZMod d, IsUnit r →
      ‖(∑ k ∈ (Finset.Ioc y (y + h)).filter (fun k : ℕ => (k : ZMod d) = r),
          (GoldbachMajorArc.primeWeight k : ℂ)) -
        (h : ℂ) / (d.totient : ℂ)‖ ≤ (h : ℝ) / (Real.log (X : ℝ)) ^ C₀ := by
  obtain ⟨X42, h42⟩ := pointwise_V42 C₀
  obtain ⟨X4q, h4q⟩ := pointwise_V4q K C₀
  have hpp_err : ∀ᶠ X : ℝ in atTop,
      Real.log ((Real.log X) ^ K) + 4 * Real.sqrt (2 * X) * Real.log (2 * X) ≤
        X ^ (72 / 100 : ℝ) / (2 * (Real.log X) ^ C₀) := by
    filter_upwards [
      eventually_polylog_le_rpow 32 (C₀ + 1) (by norm_num : (0 : ℝ) < 22 / 100),
      eventually_polylog_le_rpow 1 K (by norm_num : (0 : ℝ) < 1),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (16 : ℝ)] with X hpoly hQX hL1 hX16
    have hXp : 0 < X := by linarith
    have hlog2X : Real.log (2 * X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hXp.ne']
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlogLK : Real.log ((Real.log X) ^ K) ≤ Real.log X := by
      apply Real.log_le_log (by positivity)
      simpa [Real.rpow_one] using hQX
    have hsqrt_ge1 : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hsum : Real.log ((Real.log X) ^ K) + 4 * Real.sqrt (2 * X) * Real.log (2 * X) ≤
        16 * X ^ (1 / 2 : ℝ) * Real.log X := by
      have hsqrt2' : Real.sqrt (2 * X) ≤ (3 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hXp.le]
        have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have h1' : 4 * Real.sqrt (2 * X) * Real.log (2 * X) ≤ 12 * X ^ (1 / 2 : ℝ) * Real.log X := by
        have h0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
        calc
          4 * Real.sqrt (2 * X) * Real.log (2 * X)
              ≤ 4 * ((3 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) * (2 * Real.log X) := by gcongr
          _ = 12 * X ^ (1 / 2 : ℝ) * Real.log X := by ring
      nlinarith [hlogLK, h1', hsqrt_ge1, hL1]
    apply hsum.trans
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ X ^ (1 / 2 : ℝ))
    have hexp : X ^ (22 / 100 : ℝ) * X ^ (1 / 2 : ℝ) = X ^ (72 / 100 : ℝ) := by
      rw [← Real.rpow_add hXp]; norm_num
    rw [hexp] at hm
    convert hm using 1
    rw [pow_succ]; ring
  obtain ⟨Xpp, hXpp⟩ := eventually_atTop.mp hpp_err
  obtain ⟨Npp, hNpp⟩ := exists_nat_ge (max Xpp 16)
  refine ⟨max (max X42 X4q) Npp, ?_⟩
  intro X hX y h hy_lo hy_hi hh_lo hh_hi d _ hdK r hr
  have hX42 : X42 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX4q : X4q ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXNpp : Npp ≤ X := (le_max_right _ _).trans hX
  have hXR : max Xpp 16 ≤ (X : ℝ) := hNpp.trans (by exact_mod_cast hXNpp)
  have hXpp_le : Xpp ≤ (X : ℝ) := (le_max_left _ _).trans hXR
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := (le_max_right _ _).trans hXR
  have hX16N : 16 ≤ X := by exact_mod_cast hX16
  have hXp : (0 : ℝ) < (X : ℝ) := by linarith
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  let I : Finset ℕ := Finset.Ioc y (y + h)
  have hI_eq : V2h.V9a h (y : ℝ) = I := by
    unfold V2h.V9a
    simp [I]
  have hI_card : I.card = h := by simp [I]
  have hI_sub : I ⊆ Finset.range (2 * X + 1) := by
    intro k hk
    have hk' := Finset.mem_Ioc.mp hk
    exact Finset.mem_range.mpr (by omega)
  have hprime_eq :
      ‖(∑ k ∈ I.filter (fun k : ℕ => (k : ZMod d) = r), (GoldbachMajorArc.primeWeight k : ℂ)) -
          (h : ℂ) / (d.totient : ℂ)‖ = V7d.V6t d I r := by
    unfold V7d.V6t
    rw [hI_card]
    rfl
  rw [hprime_eq]
  have hstep1 := V5d.V1c6 d I r
  have hstep2 : V5d.V6w d I r ≤ V5d.V8m d I :=
    Finset.le_sup' (V5d.V6w d I) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  have hstep3 := Vel.V19w (q := d) I
  have hstep4 : (∑ k ∈ I, V5d.V7j k) ≤ 2 * Real.sqrt ((2 * X : ℕ) : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
    V5d.V1cp (2 * X) (by omega) I hI_sub
  have hstep5 : (∑ k ∈ I.filter (fun k => ¬ k.Coprime d), ArithmeticFunction.vonMangoldt k) ≤
      Real.log (d : ℝ) + 2 * Real.sqrt ((2 * X : ℕ) : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
    Vel.V1ne (q := d) (2 * X) (by omega) I hI_sub
  have hV8t : Vel.V8t d I ≤ (d.totient : ℝ) * ((h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀)) := by
    rw [← Vel.V116 (q := d) I, ← hI_eq]
    have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    calc
      (∑ χ : DirichletCharacter ℂ d,
          ‖Vel.V3n (V2h.V9a h (y : ℝ)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
            χ.primitiveCharacter‖)
          ≤ ∑ _χ : DirichletCharacter ℂ d, ((h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀)) := by
            apply Finset.sum_le_sum
            intro χ _
            by_cases hχ1 : χ = 1
            · subst hχ1
              rw [V7e.V1jt]
              exact h42 X hX42 y h hy_lo hy_hi hh_lo hh_hi
            · rw [V7e.V1ju χ hχ1]
              have hmod : ((V7e.Vni χ hχ1).modulus : ℝ) ≤ (Real.log (X : ℝ)) ^ K :=
                (by exact_mod_cast V7e.V18g χ hχ1 : ((V7e.Vni χ hχ1).modulus : ℝ) ≤ (d : ℝ)).trans hdK
              exact h4q X hX4q y h hy_lo hy_hi hh_lo hh_hi (V7e.Vni χ hχ1) hmod
      _ = (d.totient : ℝ) * ((h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hφpos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have hdiv : Vel.V8t d I / (d.totient : ℝ) ≤ (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) := by
    rw [div_le_iff₀ hφpos]
    linarith [hV8t]
  have hlogd : Real.log (d : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ K) :=
    Real.log_le_log (by exact_mod_cast NeZero.pos d) hdK
  have hpp := (hXpp (X : ℝ) hXpp_le).trans (div_le_div_of_nonneg_right hh_lo (by positivity))
  have hcast2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
  rw [hcast2X] at hstep4 hstep5
  have hhalf : (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) + (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) =
      (h : ℝ) / (Real.log (X : ℝ)) ^ C₀ := by ring
  linarith [hstep1, hstep2, hstep3, hstep4, hstep5, hdiv, hlogd, hpp, hhalf]

end PointwiseShortSW

/-! ### Section 2: 11/24-scale minor-arc cell bound and AP twist lift -/

section Scale1124MinorArc

open GoldbachBeaumontParameters GoldbachBeaumont GoldbachBeaumontMainArc
open GoldbachBeaumontFourier GoldbachBeaumontCompletion GoldbachBeaumontHigh
open GoldbachBeaumontSharpBoxes BeaumontHighScales GoldbachBeaumontFinish

noncomputable def win11 (Z : ℕ) : ℕ := ⌊(Z : ℝ) ^ (11 / 24 : ℝ)⌋₊
noncomputable def physWin11 (Z : ℕ) : ℕ := win11 Z / 24
def denCut11 (m Z : ℕ) : ℕ := logScale Z ^ (1000 * m)
noncomputable def appBound11 (m Z : ℕ) : ℕ := win11 Z / logScale Z ^ (2000 * m)
noncomputable def progWin11 (m Z : ℕ) : ℕ := appBound11 m Z / 24
def lowFac11 (m Z : ℕ) : ℕ := logScale Z ^ (101 * m)
noncomputable def upFac11 (m Z : ℕ) : ℕ := physWin11 Z / logScale Z ^ (100 * m)
def majCut11 (m Z : ℕ) : ℕ := logScale Z ^ (18 * m)
noncomputable def pktRad11 (m Z : ℕ) : ℝ :=
  1 / (appBound11 m Z : ℝ) + 1 / (win11 Z : ℝ)

/-- Upper and lower power bounds for `win11 Z = ⌊Z^(11/24)⌋₊`. -/
theorem win11_bounds {Z : ℕ} (hZ : 16 ≤ Z) :
    (Z : ℝ) ^ (11 / 24 : ℝ) / 2 ≤ (win11 Z : ℝ) ∧ (win11 Z : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) := by
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have hZ16 : (16 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hup : (win11 Z : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hZ0 _)
  have hlt : (Z : ℝ) ^ (11 / 24 : ℝ) < (win11 Z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow2 : (2 : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) := by
    have h1 : (2 : ℝ) ≤ (16 : ℝ) ^ (11 / 24 : ℝ) := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16, ← Real.rpow_mul (by norm_num)]
      have : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      conv_lhs => rw [this]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow (by norm_num) hZ16 (by norm_num))
  exact ⟨by linarith, hup⟩

/-- Divided 11/24-scale window still dominates `Z^(65/144)` (strictly above `Z^(4/9)`). -/
theorem eventually_divided_win11_power (k : ℕ) :
    ∀ᶠ Z : ℕ in Filter.atTop,
      (Z : ℝ) ^ (65 / 144 : ℝ) ≤ ((win11 Z / (24 * logScale Z ^ k) : ℕ) : ℝ) := by
  filter_upwards [
    eventually_mul_logScale_power_le_rpow 96 (by norm_num) k (1 / 144) (by norm_num),
    eventually_ge_atTop (16 : ℕ)] with Z hgap hZ
  have hZp : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hZ1 : (1 : ℝ) ≤ Z := by exact_mod_cast (by omega : 1 ≤ Z)
  have hDpos : 0 < 24 * logScale Z ^ k :=
    Nat.mul_pos (by decide) (pow_pos (logScale_pos Z) k)
  have hDR : (0 : ℝ) < ((24 * logScale Z ^ k : ℕ) : ℝ) := by exact_mod_cast hDpos
  have hwin := (win11_bounds hZ).1
  have hpow1 : (1 : ℝ) ≤ (Z : ℝ) ^ (65 / 144 : ℝ) := Real.one_le_rpow hZ1 (by norm_num)
  have hprod : ((24 * logScale Z ^ k : ℕ) : ℝ) * ((Z : ℝ) ^ (65 / 144 : ℝ) + 1) ≤ (win11 Z : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hZp.le (65 / 144 : ℝ))
    rw [← Real.rpow_add hZp] at hmul
    norm_num only [show (1 / 144 : ℝ) + 65 / 144 = 11 / 24 by norm_num] at hmul
    have h2 : (Z : ℝ) ^ (65 / 144 : ℝ) + 1 ≤ 2 * (Z : ℝ) ^ (65 / 144 : ℝ) := by linarith
    have hcast : ((24 * logScale Z ^ k : ℕ) : ℝ) = 24 * (logScale Z : ℝ) ^ k := by push_cast; ring
    rw [hcast]
    calc
      24 * (logScale Z : ℝ) ^ k * ((Z : ℝ) ^ (65 / 144 : ℝ) + 1)
          ≤ 24 * (logScale Z : ℝ) ^ k * (2 * (Z : ℝ) ^ (65 / 144 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (96 * (logScale Z : ℝ) ^ k * (Z : ℝ) ^ (65 / 144 : ℝ)) / 2 := by ring
      _ ≤ (Z : ℝ) ^ (11 / 24 : ℝ) / 2 := div_le_div_of_nonneg_right hmul (by norm_num)
      _ ≤ (win11 Z : ℝ) := hwin
  have hlt : (win11 Z : ℝ) <
      ((24 * logScale Z ^ k : ℕ) : ℝ) * (((win11 Z / (24 * logScale Z ^ k) : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (win11 Z) hDpos
  nlinarith only [hprod, hlt, hDR]

/-- Admissibility of the 11/24-scale packet radius. -/
theorem pktRad11_bounds (m Z : ℕ) (hR : 4 ≤ appBound11 m Z) :
    0 ≤ pktRad11 m Z ∧ pktRad11 m Z ≤ 1 / 2 ∧
      6 * (progWin11 m Z : ℝ) * pktRad11 m Z ≤ 1 := by
  have hRH : appBound11 m Z ≤ win11 Z := Nat.div_le_self _ _
  have hRp : 0 < (appBound11 m Z : ℝ) := by exact_mod_cast (by omega : 0 < appBound11 m Z)
  have hHp : 0 < (win11 Z : ℝ) := by exact_mod_cast (by omega : 0 < win11 Z)
  have hRHr : (appBound11 m Z : ℝ) ≤ win11 Z := by exact_mod_cast hRH
  have hR4 : (4 : ℝ) ≤ appBound11 m Z := by exact_mod_cast hR
  have hrec : 1 / (win11 Z : ℝ) ≤ 1 / (appBound11 m Z : ℝ) :=
    one_div_le_one_div_of_le hRp hRHr
  have hδ : pktRad11 m Z ≤ 2 / (appBound11 m Z : ℝ) := by
    dsimp [pktRad11]
    calc
      1 / (appBound11 m Z : ℝ) + 1 / (win11 Z : ℝ)
          ≤ 1 / (appBound11 m Z : ℝ) + 1 / (appBound11 m Z : ℝ) := add_le_add le_rfl hrec
      _ = _ := by ring
  have hhR : 24 * (progWin11 m Z : ℝ) ≤ (appBound11 m Z : ℝ) := by
    exact_mod_cast Nat.mul_div_le (appBound11 m Z) 24
  refine ⟨by unfold pktRad11; positivity, ?_, ?_⟩
  · exact hδ.trans ((div_le_iff₀ hRp).2 (by linarith))
  · calc
      _ ≤ 6 * (progWin11 m Z : ℝ) * (2 / (appBound11 m Z : ℝ)) := by gcongr
      _ ≤ 1 := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hRp).2 (by nlinarith only [hhR])

/-- Prefix small-modulus error at scale `win11 Z`. -/
theorem prefix_error11 (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ Z : ℕ in Filter.atTop, ∀ n : ℕ, scale Z ≤ 10 * n → n ≤ scale Z →
      BeaumontSmallModuliPolylog.totalError n (denCut11 m Z) (pktRad11 m Z) ≤
        (8 : ℝ) ^ (4 * m) * (scale Z : ℝ) / (logScale Z : ℝ) ^ (4 * m) := by
  obtain ⟨C, _hC, T, hT⟩ :=
    Conjectures.Cuts.Task474580c269b155c270797611_aux.totalError_smallK (2000 * m) (12000 * m) (4 * m)
  have hgC : ∀ᶠ Z : ℕ in Filter.atTop,
      8 * (96 * (C * 3 ^ (12000 * m))) ≤ (logScale Z : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp logScale_tendsto).eventually_ge_atTop _
  have hpowM : ∀ᶠ Z : ℕ in Filter.atTop,
      (Z : ℝ) ^ (65 / 144 : ℝ) ≤ (progWin11 m Z : ℝ) := by
    simpa only [progWin11, appBound11, Nat.div_div_eq_div_mul, Nat.mul_comm] using
      eventually_divided_win11_power (2000 * m)
  filter_upwards [hpowM,
      logScale_tendsto.eventually_ge_atTop (max 1000000 T),
      eventually_ge_atTop (100 : ℕ), hgC,
      eventually_mul_logScale_power_le_rpow 3 (by norm_num) (2000 * m) (1 / 144) (by norm_num),
      eventually_mul_logScale_power_le_rpow 1600 (by norm_num) (3006 * m) (1 / 2) (by norm_num),
      eventually_mul_logScale_power_le_rpow 6 (by norm_num) (1003 * m) (65 / 144) (by norm_num)]
    with Z hpow hg hZ hgC hAP hEP hDG
  intro n hnlo hnhi
  let g : ℝ := logScale Z
  let h : ℝ := progWin11 m Z
  let L : ℝ := Real.log (n : ℝ)
  have hgN : 1000000 ≤ logScale Z := (le_max_left _ _).trans hg
  have hgT : T ≤ logScale Z := (le_max_right _ _).trans hg
  have hgR : (1000000 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hgN
  have hg0 : 0 < g := by linarith only [hgR]
  have hg1 : 1 ≤ g := by linarith only [hgR]
  have hZp : 0 < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
  have hZ1 : (1 : ℝ) ≤ Z := by exact_mod_cast (by omega : 1 ≤ Z)
  have hn : 2 ≤ n := by dsimp [scale] at hnlo; omega
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnlor : 3 * (Z : ℝ) ≤ 10 * (n : ℝ) := by exact_mod_cast hnlo
  have hnhir : (n : ℝ) ≤ 3 * (Z : ℝ) := by exact_mod_cast hnhi
  obtain ⟨hgL, hLg⟩ := BeaumontLowScales.prefix_log_bounds hZ (by omega : 32 ≤ logScale Z) hnlo hnhi
  change g ≤ 8 * L at hgL
  change L ≤ g at hLg
  have hL : 16 ≤ L := by linarith only [hgR, hgL]
  have hL0 : 0 < L := by linarith only [hL]
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hpow1 : 1 ≤ (Z : ℝ) ^ (65 / 144 : ℝ) := Real.one_le_rpow hZ1 (by norm_num)
  have hh1 : 1 ≤ h := hpow1.trans hpow
  have hh0 : 0 < h := by linarith only [hh1]
  have hh : 0 < progWin11 m Z := by
    have he : (0 : ℝ) < progWin11 m Z := hh0
    exact_mod_cast he
  have hwin_le_sqrt : (win11 Z : ℝ) ≤ (Z : ℝ) ^ (1 / 2 : ℝ) :=
    (win11_bounds (by omega)).2.trans
      (Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num))
  have hwin_le_n : win11 Z ≤ n := by
    have h1 : (win11 Z : ℝ) ≤ (Z : ℝ) ^ (1 / 2 : ℝ) := hwin_le_sqrt
    have h2 : (Z : ℝ) ^ (1 / 2 : ℝ) ≤ (Z : ℝ) / 10 := by
      have hZ100 : (100 : ℝ) ≤ Z := by exact_mod_cast hZ
      have hsq : ((Z : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (Z : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sq_sqrt hZp.le
      nlinarith only [hZ100, hsq, Real.rpow_nonneg hZp.le (1 / 2 : ℝ)]
    have h3 : (win11 Z : ℝ) ≤ (n : ℝ) := by linarith only [h1, h2, hnlor]
    exact_mod_cast h3
  have hprogW : progWin11 m Z ≤ win11 Z := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hhn : progWin11 m Z ≤ n := hprogW.trans hwin_le_n
  have hQc : (denCut11 m Z : ℝ) = g ^ (1000 * m) := by simp only [denCut11, Nat.cast_pow, g]
  have hQh : (denCut11 m Z : ℝ) ≤ h := by
    rw [hQc]
    have hmono := pow_le_pow_right₀ hg1 (by omega : 1000 * m ≤ 1003 * m)
    have hcap : g ^ (1003 * m) ≤ (Z : ℝ) ^ (65 / 144 : ℝ) := by
      change 6 * g ^ (1003 * m) ≤ _ at hDG
      linarith only [hDG, pow_nonneg hg0.le (1003 * m)]
    exact hmono.trans (hcap.trans hpow)
  have hQhn : denCut11 m Z ≤ progWin11 m Z := by
    have he : (denCut11 m Z : ℝ) ≤ (progWin11 m Z : ℝ) := hQh
    exact_mod_cast he
  have hQn : denCut11 m Z ≤ n := hQhn.trans hhn
  have hgQ : logScale Z ≤ denCut11 m Z := by
    dsimp [denCut11]; exact Nat.le_self_pow (by omega : 1000 * m ≠ 0) _
  have hTh : T ≤ 2 * progWin11 m Z := by
    have := hgT.trans (hgQ.trans hQhn); omega
  have hhW : h ≤ (win11 Z : ℝ) := by
    change (progWin11 m Z : ℝ) ≤ (win11 Z : ℝ); exact_mod_cast hprogW
  have hhroot : h ≤ (Z : ℝ) ^ (1 / 2 : ℝ) := hhW.trans hwin_le_sqrt
  have hcubelow : (Z : ℝ) ^ (1 / 3 : ℝ) ≤ h :=
    (Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num : (1 / 3 : ℝ) ≤ 65 / 144)).trans hpow
  have hcubeZ : (Z : ℝ) ≤ h ^ 3 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hZp.le (1 / 3 : ℝ)) hcubelow 3
    have he : ((Z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (Z : ℝ) := by
      simpa only [one_div, Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow hZp.le (by norm_num : (3 : ℕ) ≠ 0)
    rwa [he] at hp
  have hcube : (n : ℝ) ≤ (2 * h) ^ 3 := by
    nlinarith only [hnhir, hcubeZ, pow_nonneg hh0.le 3]
  have hnpow : (n : ℝ) ^ (4 / 9 : ℝ) ≤ 3 * (Z : ℝ) ^ (4 / 9 : ℝ) := by
    calc
      _ ≤ (3 * (Z : ℝ)) ^ (4 / 9 : ℝ) := Real.rpow_le_rpow hnp.le hnhir (by norm_num)
      _ = (3 : ℝ) ^ (4 / 9 : ℝ) * (Z : ℝ) ^ (4 / 9 : ℝ) := Real.mul_rpow (by norm_num) hZp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num))
        (Real.rpow_nonneg hZp.le _)
  have hAP' := mul_le_mul_of_nonneg_right hAP (Real.rpow_nonneg hZp.le (4 / 9 : ℝ))
  rw [← Real.rpow_add hZp] at hAP'
  norm_num only [show (1 / 144 : ℝ) + 4 / 9 = 65 / 144 by norm_num] at hAP'
  have hg2 : (g ^ (1000 * m)) ^ 2 = g ^ (2000 * m) := by
    rw [← pow_mul, show (1000 * m) * 2 = 2000 * m by ring]
  have hg3 : (g ^ (1000 * m)) ^ 3 = g ^ (3000 * m) := by
    rw [← pow_mul, show (1000 * m) * 3 = 3000 * m by ring]
  have hg2' : (g ^ (1003 * m)) ^ 2 = g ^ (2006 * m) := by
    rw [← pow_mul, show (1003 * m) * 2 = 2006 * m by ring]
  have hpowL : L ^ (4 * m + 2) ≤ g ^ (4 * m + 2) := pow_le_pow_left₀ hL0.le hLg (4 * m + 2)
  have hscale : (denCut11 m Z : ℝ) ^ 2 * (n : ℝ) ^ (4 / 9 : ℝ) ≤ h := by
    rw [hQc]
    calc
      _ ≤ (g ^ (1000 * m)) ^ 2 * (3 * (Z : ℝ) ^ (4 / 9 : ℝ)) :=
        mul_le_mul_of_nonneg_left hnpow (by positivity)
      _ = (3 * g ^ (2000 * m)) * (Z : ℝ) ^ (4 / 9 : ℝ) := by rw [hg2]; ring
      _ ≤ (Z : ℝ) ^ (65 / 144 : ℝ) := hAP'
      _ ≤ h := hpow
  have hloghx := Real.log_le_log (Real.rpow_pos_of_pos hZp _) hcubelow
  rw [Real.log_rpow hZp] at hloghx
  have hglog := logScale_le_four_log (by omega : 4 ≤ Z)
  change g ≤ _ at hglog
  have hghlog : g ≤ 12 * Real.log h := by linarith only [hloghx, hglog]
  have hlogh : 12 ≤ Real.log h := by linarith only [hghlog, hgR]
  have hlog2h := Real.log_le_log hh0 (show h ≤ 2 * h by linarith only [hh0])
  have hglog2sq : g ≤ (Real.log (2 * h)) ^ 2 := by
    nlinarith only [hghlog, hlogh, hlog2h, sq_nonneg (Real.log (2 * h) - 12)]
  have hQlog : (denCut11 m Z : ℝ) ≤ (Real.log (2 * h)) ^ (2000 * m) := by
    rw [hQc]
    have he := pow_le_pow_left₀ hg0.le hglog2sq (1000 * m)
    have hkm : 2 * (1000 * m) = 2000 * m := by ring
    simpa only [← pow_mul, hkm] using he
  have hR : 4 ≤ appBound11 m Z := by
    have hd : 24 * progWin11 m Z ≤ appBound11 m Z := Nat.mul_div_le (appBound11 m Z) 24
    omega
  obtain ⟨hδ, _hδhalf, hw⟩ := pktRad11_bounds m Z hR
  have hsmall : 480 * (denCut11 m Z : ℝ) ^ 3 * h * L ^ (4 * m + 2) ≤ (n : ℝ) := by
    have hcap := mul_le_mul_of_nonneg_right hEP (Real.rpow_nonneg hZp.le (1 / 2 : ℝ))
    have hroot_sq : ((Z : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (Z : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sq_sqrt hZp.le
    have hcap' : 1600 * g ^ (3006 * m) * (Z : ℝ) ^ (1 / 2 : ℝ) ≤ (Z : ℝ) := by
      simpa only [g, ← pow_two, hroot_sq] using hcap
    have hexp : g ^ (3000 * m) * g ^ (4 * m + 2) ≤ g ^ (3006 * m) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hg1 (by omega)
    have h1 : h * L ^ (4 * m + 2) ≤ ((Z : ℝ) ^ (1 / 2 : ℝ)) * g ^ (4 * m + 2) :=
      mul_le_mul hhroot hpowL (by positivity) (by positivity)
    calc
      _ = 480 * (denCut11 m Z : ℝ) ^ 3 * (h * L ^ (4 * m + 2)) := by ring
      _ ≤ 480 * (g ^ (1000 * m)) ^ 3 * (((Z : ℝ) ^ (1 / 2 : ℝ)) * g ^ (4 * m + 2)) := by
        rw [hQc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 480 * (g ^ (3000 * m) * g ^ (4 * m + 2)) * ((Z : ℝ) ^ (1 / 2 : ℝ)) := by rw [hg3]; ring
      _ ≤ 480 * g ^ (3006 * m) * ((Z : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num))
          (Real.rpow_nonneg hZp.le _)
      _ ≤ (n : ℝ) := by nlinarith only [hcap', hnlor]
  have hbulk : 96 * (C * 3 ^ (12000 * m)) * (denCut11 m Z : ℝ) ^ 3 * L ^ (4 * m + 1) ≤ L ^ (12000 * m) := by
    have hgLsq : g ≤ L ^ 2 := by nlinarith only [hgL, hL, sq_nonneg (L - 8)]
    have hPcube : (denCut11 m Z : ℝ) ^ 3 ≤ L ^ (6000 * m) := by
      rw [hQc, hg3]
      have hp := pow_le_pow_left₀ hg0.le hgLsq (3000 * m)
      have hkm : 2 * (3000 * m) = 6000 * m := by ring
      simpa only [← pow_mul, hkm] using hp
    have hK : 96 * (C * 3 ^ (12000 * m)) ≤ L := by
      change 8 * (96 * (C * 3 ^ (12000 * m))) ≤ g at hgC
      exact le_of_mul_le_mul_left (hgC.trans hgL) (by norm_num : (0 : ℝ) < 8)
    have h1 : 96 * (C * 3 ^ (12000 * m)) * (denCut11 m Z : ℝ) ^ 3 ≤ L * L ^ (6000 * m) :=
      mul_le_mul hK hPcube (by positivity) hL0.le
    calc
      _ = (96 * (C * 3 ^ (12000 * m)) * (denCut11 m Z : ℝ) ^ 3) * L ^ (4 * m + 1) := by ring
      _ ≤ (L * L ^ (6000 * m)) * L ^ (4 * m + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = L ^ (6000 * m + 1) * L ^ (4 * m + 1) := by rw [pow_add L (6000 * m) 1, pow_one]; ring
      _ = L ^ ((6000 * m + 1) + (4 * m + 1)) := by rw [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
  have hdiag : 36 * (denCut11 m Z : ℝ) ^ 2 * L ^ (4 * m + 2) ≤ h ^ 2 := by
    have hbase : 6 * g ^ (1003 * m) ≤ h := hDG.trans hpow
    have hexp : g ^ (2000 * m) * g ^ (4 * m + 2) ≤ g ^ (2006 * m) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hg1 (by omega)
    calc
      _ ≤ 36 * (g ^ (1000 * m)) ^ 2 * g ^ (4 * m + 2) := by
        rw [hQc]; exact mul_le_mul_of_nonneg_left hpowL (by positivity)
      _ = 36 * (g ^ (2000 * m) * g ^ (4 * m + 2)) := by rw [hg2]; ring
      _ ≤ 36 * g ^ (2006 * m) := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = (6 * g ^ (1003 * m)) ^ 2 := by rw [← hg2']; ring
      _ ≤ h ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
  have herr := hT n (denCut11 m Z) (progWin11 m Z) (pktRad11 m Z)
    hn hh hhn hQn hTh hcube hscale hQlog hδ hw hL hsmall hbulk hdiag
  apply herr.trans
  have hgpow := pow_le_pow_left₀ hg0.le hgL (4 * m)
  have hgp : 0 < g ^ (4 * m) := by positivity
  have hLp : 0 < L ^ (4 * m) := by positivity
  apply (div_le_div_iff₀ hLp hgp).2
  have hNn : (n : ℝ) ≤ (scale Z : ℝ) := by exact_mod_cast hnhi
  change (n : ℝ) * g ^ (4 * m) ≤ (8 : ℝ) ^ (4 * m) * (scale Z : ℝ) * L ^ (4 * m)
  calc
    _ ≤ (n : ℝ) * (8 * L) ^ (4 * m) := mul_le_mul_of_nonneg_left hgpow hnp.le
    _ ≤ (scale Z : ℝ) * (8 * L) ^ (4 * m) := mul_le_mul_of_nonneg_right hNn (by positivity)
    _ = _ := by rw [mul_pow]; ring

set_option maxRecDepth 100000 in
/-- Scalar budget for the residual smooth-rectangle branch at any scale with
    `H^2 ≤ N` and `N * g^5000 ≤ H^3` (including `H = ⌊Z^(11/24)⌋`). -/
theorem scaled_rectangle_scalar_budget11 {g H N Z s P R M : ℝ}
    (hg : 1000000 ≤ g) (hH : g ^ 5000 ≤ H) (hH2 : H ^ 2 ≤ N) (hH3 : N * g ^ 5000 ≤ H ^ 3)
    (hZ : 0 ≤ Z) (hZN : Z ≤ N) (hs : 1 ≤ s) (hsg : s ≤ g ^ 101)
    (hP : g ^ 899 ≤ P) (hRlo : H / (2 * g ^ 2000) ≤ R) (hRhi : R ≤ H)
    (hM : 0 ≤ M) (hMsq : M ^ 2 ≤ N)
    (hlZ0 : 0 ≤ 1 + Real.log Z) (hlZ : 1 + Real.log Z ≤ g)
    (hl10Z0 : 0 ≤ 1 + Real.log (10 * Z)) (hl10Z : 1 + Real.log (10 * Z) ≤ g)
    (hlR0 : 0 ≤ 1 + Real.log R) (hlR : 1 + Real.log R ≤ g) :
    let K := 640 * (1 + Real.log Z) ^ 2 * (1 + Real.log (10 * Z))
    let E := M + 5 * R + Z / R
    s⁻¹ * (2 * K ^ 2 * (E ^ 2 * (s / H) + Real.pi * Z * ((s / H) * (1 + Real.log R) + 3 / P))) ≤
      N / g ^ 600 := by
  let K := 640 * (1 + Real.log Z) ^ 2 * (1 + Real.log (10 * Z))
  let E := M + 5 * R + Z / R
  have hg1 : 1 ≤ g := by linarith
  have hgp : 0 < g := by linarith
  have hHp : 0 < H := (pow_pos hgp 5000).trans_le hH
  have hNp : 0 < N := (sq_pos_of_pos hHp).trans_le hH2
  have hPp : 0 < P := (pow_pos hgp 899).trans_le hP
  have hRp : 0 < R := (div_pos hHp (by positivity : 0 < 2 * g ^ 2000)).trans_le hRlo
  have hg2000 : 1 ≤ g ^ 2000 := one_le_pow₀ hg1
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hK : K ≤ 640 * g ^ 3 := by
    have hh : (1 + Real.log Z) ^ 2 * (1 + Real.log (10 * Z)) ≤ g ^ 2 * g := by gcongr
    dsimp [K]; nlinarith only [hh]
  have hMH : M ≤ N / H := by
    rw [le_div_iff₀ hHp]
    have hsq : (M * H) ^ 2 ≤ N ^ 2 := by
      rw [mul_pow, sq N]
      exact mul_le_mul hMsq hH2 (sq_nonneg H) hNp.le
    exact le_of_sq_le_sq hsq hNp.le
  have hHH : H ≤ N / H := by
    rw [le_div_iff₀ hHp]
    simpa only [sq] using hH2
  have hZR : Z / R ≤ 2 * (N / H) * g ^ 2000 := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2 * g ^ 2000)).mp hRlo
    rw [div_le_iff₀ hRp]
    have h1 : Z * H ≤ N * H := mul_le_mul_of_nonneg_right hZN hHp.le
    have h2 : N * H ≤ N * (R * (2 * g ^ 2000)) := mul_le_mul_of_nonneg_left hh hNp.le
    have h3 : Z * H ≤ (2 * (N / H) * g ^ 2000 * R) * H := by
      have heq : (2 * (N / H) * g ^ 2000 * R) * H = N * (R * (2 * g ^ 2000)) := by
        field_simp
      rw [heq]; exact h1.trans h2
    exact le_of_mul_le_mul_right h3 hHp
  have hE : E ≤ 8 * (N / H) * g ^ 2000 := by
    have hNH0 : 0 ≤ N / H := by positivity
    have hNHg : N / H ≤ (N / H) * g ^ 2000 := le_mul_of_one_le_right hNH0 hg2000
    dsimp [E]
    linarith only [hMH, hRhi, hHH, hZR, hNHg]
  have henergy : E ^ 2 * (s / H) ≤ 64 * N / g ^ 899 := by
    have hh : E ^ 2 * s ≤ (8 * (N / H) * g ^ 2000) ^ 2 * g ^ 101 :=
      mul_le_mul (pow_le_pow_left₀ hE0 hE 2) hsg (by linarith) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hh hHp.le
    have heq : (8 * (N / H) * g ^ 2000) ^ 2 * g ^ 101 / H =
        64 * N * (N * g ^ 4101 / H ^ 3) := by field_simp; ring
    have hmain : N * g ^ 4101 / H ^ 3 ≤ 1 / g ^ 899 := by
      rw [div_le_div_iff₀ (pow_pos hHp 3) (pow_pos hgp 899)]
      convert hH3 using 1 <;> ring
    rw [heq] at hdiv
    have hstep : 64 * N * (N * g ^ 4101 / H ^ 3) ≤ 64 * N * (1 / g ^ 899) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    calc
      E ^ 2 * (s / H) = E ^ 2 * s / H := by ring
      _ ≤ 64 * N * (1 / g ^ 899) := hdiv.trans hstep
      _ = 64 * N / g ^ 899 := by ring
  have hshort : (s / H) * (1 + Real.log R) ≤ 1 / g ^ 899 := by
    have hp : g ^ 1001 ≤ H := (pow_le_pow_right₀ hg1 (by norm_num : 1001 ≤ 5000)).trans hH
    have hh : (s / H) * (1 + Real.log R) ≤ (g ^ 101 / H) * g :=
      mul_le_mul (div_le_div_of_nonneg_right hsg hHp.le) hlR hlR0 (by positivity)
    apply hh.trans
    rw [show (g ^ 101 / H) * g = g ^ 102 / H by ring]
    apply (div_le_div_iff₀ hHp (pow_pos hgp 899)).mpr
    convert hp using 1 <;> ring
  have htail : 3 / P ≤ 3 / g ^ 899 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hgp 899) hP
  have harc : Real.pi * Z * ((s / H) * (1 + Real.log R) + 3 / P) ≤ 16 * N / g ^ 899 := by
    have hb : (s / H) * (1 + Real.log R) + 3 / P ≤ 4 / g ^ 899 := by
      convert add_le_add hshort htail using 1; ring
    have hπN : Real.pi * Z ≤ 4 * N := by
      have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hZ
      nlinarith only [hh, hZN]
    have hh := mul_le_mul hπN hb (by positivity) (by positivity)
    convert hh using 1; ring
  have hbracket : E ^ 2 * (s / H) + Real.pi * Z * ((s / H) * (1 + Real.log R) + 3 / P) ≤
      80 * N / g ^ 899 := by
    convert add_le_add henergy harc using 1; ring
  have hKsq : 2 * K ^ 2 ≤ 819200 * g ^ 6 := by
    have hh := pow_le_pow_left₀ hK0 hK 2
    nlinarith only [hh]
  have hinvs : s⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hs
  have hb0 : 0 ≤ E ^ 2 * (s / H) + Real.pi * Z * ((s / H) * (1 + Real.log R) + 3 / P) := by positivity
  have hprod := mul_le_mul hKsq hbracket hb0 (by positivity)
  have hsmall : (65536000 : ℝ) ≤ g ^ 293 := by
    have hh : (65536000 : ℝ) ≤ g ^ 2 := by nlinarith only [hg, sq_nonneg (g - 1000000)]
    exact hh.trans (pow_le_pow_right₀ hg1 (by norm_num : 2 ≤ 293))
  have hfinal : (819200 * g ^ 6) * (80 * N / g ^ 899) ≤ N / g ^ 600 := by
    rw [show (819200 * g ^ 6) * (80 * N / g ^ 899) = (65536000 * N * g ^ 6) / g ^ 899 by ring]
    apply (div_le_div_iff₀ (pow_pos hgp 899) (pow_pos hgp 600)).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ N * g ^ 606 by positivity)
    convert hh using 1 <;> ring
  calc
    _ ≤ 1 * (2 * K ^ 2 * (E ^ 2 * (s / H) + Real.pi * Z * ((s / H) * (1 + Real.log R) + 3 / P))) :=
      mul_le_mul_of_nonneg_right hinvs (by positivity)
    _ ≤ (819200 * g ^ 6) * (80 * N / g ^ 899) := by simpa only [one_mul] using hprod
    _ ≤ _ := hfinal

set_option maxRecDepth 100000 in
/-- Per-small-product smooth rectangle energy at scale `H^2 ≤ N`, `N * g^5000 ≤ H^3`. -/
theorem rectangle_scaled_saving11 (C N L A B D F g H R s : ℕ) (e f : Bool)
    (hg : 1000000 ≤ g) (hN : 1 ≤ N) (hCN : C ≤ N)
    (hH : (g : ℝ) ^ 5000 ≤ H) (hH2 : (H : ℝ) ^ 2 ≤ N) (hH3 : (N : ℝ) * (g : ℝ) ^ 5000 ≤ (H : ℝ) ^ 3)
    (hRlo : (H : ℝ) / (2 * (g : ℝ) ^ 2000) ≤ R) (hRhi : (R : ℝ) ≤ H) (hRN : R ≤ N)
    (hQR : 2 * (g : ℝ) ^ 1000 ≤ R) (hQH : 4 * (g : ℝ) ^ 1000 * R ≤ H)
    (hlog : 1 + Real.log (64 * (N : ℝ)) ≤ g)
    (hs : 0 < s) (hsg : s ≤ g ^ 101) (a : ℚ)
    (hQq : g ^ 1000 < a.den) (hqR : a.den ≤ R)
    {α : ℝ} (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R)) :
    (∫ t in α..α + 1 / (H : ℝ), ‖GoldbachBeaumontSmooth.smoothRectangle C L A B D F e f ((s : ℝ) * t)‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 600 := by
  have hgR : (1000000 : ℝ) ≤ g := by exact_mod_cast hg
  have hg1 : 1 ≤ g := (by decide : 1 ≤ 1000000).trans hg
  have hg0 : 0 < g := (by decide : 0 < 1000000).trans_le hg
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg0
  have hHp : (0 : ℝ) < H := (pow_pos hgp 5000).trans_le hH
  have hPR : g ^ 899 ≤ R :=
    ((Nat.pow_le_pow_right hg1 (by norm_num : 899 ≤ 1000)).trans hQq.le).trans hqR
  have hsP : s * g ^ 899 ≤ g ^ 1000 := by
    calc
      _ ≤ g ^ 101 * g ^ 899 := Nat.mul_le_mul_right _ hsg
      _ = _ := by rw [← pow_add]
  have hlogcap (z : ℝ) (hz : 1 ≤ z) (hzN : z ≤ 64 * (N : ℝ)) :
      0 ≤ 1 + Real.log z ∧ 1 + Real.log z ≤ g := by
    have h0 := Real.log_nonneg hz
    have hh := Real.log_le_log (by linarith : 0 < z) hzN
    constructor <;> linarith
  have hnR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hrnR : (R : ℝ) ≤ N := by exact_mod_cast hRN
  have hlogN := hlogcap N hnR (by linarith only [hnR])
  have hlog10N := hlogcap (10 * (N : ℝ)) (by linarith only [hnR]) (by linarith only [hnR])
  have hlogR := hlogcap R (by exact_mod_cast (show 1 ≤ R from a.pos.trans_le hqR))
    (by linarith only [hnR, hrnR])
  have hMsq : ((Nat.sqrt N : ℕ) : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hcell := GoldbachBeaumontSmooth.smoothRectangle_scaled_cell_energy C N L A B D F e f s
    (g ^ 899) (g ^ 1000) R hs hN hCN (pow_pos hg0 _) hPR hRN hsP a hHp hQq hqR
    (by simpa only [Nat.cast_pow] using hQR) (by simpa only [Nat.cast_pow] using hQH) happrox
  have hbudget := scaled_rectangle_scalar_budget11 hgR hH hH2 hH3 (Nat.cast_nonneg N) le_rfl
    (show (1 : ℝ) ≤ s by exact_mod_cast (show 1 ≤ s from hs))
    (show (s : ℝ) ≤ (g : ℝ) ^ 101 by exact_mod_cast hsg)
    (show (g : ℝ) ^ 899 ≤ (g ^ 899 : ℕ) by norm_cast) hRlo hRhi
    (Nat.cast_nonneg (Nat.sqrt N)) hMsq
    hlogN.1 hlogN.2 hlog10N.1 hlog10N.2 hlogR.1 hlogR.2
  exact hcell.trans hbudget

set_option maxRecDepth 100000 in
/-- Residual HB3-box energy at scale `H^2 ≤ N`, `N * g^5000 ≤ H^3`. -/
theorem residual_box_cell11 {HC j C N g H R : ℕ} (hj : j < 3) (hCN : C ≤ N)
    (b : Choice j) (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (hU : upperNat b t ≤ g ^ 101) (hUN : upperNat b t ≤ N)
    (hcard : ((slots j).attach \ t).card ≤ 2)
    (hsmooth : ∀ i ∈ (slots j).attach \ t, i.1 < j + 1)
    (hg : 1000000 ≤ g) (hN : 1 ≤ N)
    (hH : (g : ℝ) ^ 5000 ≤ H) (hH2 : (H : ℝ) ^ 2 ≤ N) (hH3 : (N : ℝ) * (g : ℝ) ^ 5000 ≤ (H : ℝ) ^ 3)
    (hRlo : (H : ℝ) / (2 * (g : ℝ) ^ 2000) ≤ R) (hRhi : (R : ℝ) ≤ H) (hRN : R ≤ N)
    (hQR : 2 * (g : ℝ) ^ 1000 ≤ R) (hQH : 4 * (g : ℝ) ^ 1000 * R ≤ H)
    (hlog : 1 + Real.log (64 * (N : ℝ)) ≤ g)
    (a : ℚ) (hQq : g ^ 1000 < a.den) (hqR : a.den ≤ R) {α : ℝ}
    (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R)) :
    (∫ θ in α..α + 1 / (H : ℝ),
      ‖∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ) * GoldbachBeaumontBilinear.E (θ * (n : ℝ))‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 30 := by
  obtain ⟨A, B, D, F, e, f, hshape⟩ :=
    GoldbachBeaumontResidualSmooth.residual_rectangle_shape (HC := HC) b t ht hcard hsmooth C
  obtain ⟨hcardS, hmem, hcoeff⟩ :=
    GoldbachBeaumontResidualSmooth.small_group_budget (HC := HC) hj b t ht hU hUN hlog
  have hgp : (0 : ℝ) < g := by exact_mod_cast ((by decide : 0 < 1000000).trans_le hg)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast ((by decide : 1 ≤ 1000000).trans hg)
  have hHp : (0 : ℝ) < H := (pow_pos hgp 5000).trans_le hH
  have huv : α ≤ α + 1 / (H : ℝ) := le_add_of_nonneg_right (one_div_nonneg.mpr hHp.le)
  have hEach : ∀ s ∈ groupInterval b t,
      (∫ θ in α..α + 1 / (H : ℝ),
        ‖GoldbachBeaumontSmooth.smoothRectangle (C / s) 0 A B D F e f ((s : ℝ) * θ)‖ ^ 2) ≤
        (N : ℝ) / (g : ℝ) ^ 600 := by
    intro s hs
    exact rectangle_scaled_saving11 (C / s) N 0 A B D F g H R s e f
      hg hN ((Nat.div_le_self C s).trans hCN) hH hH2 hH3 hRlo hRhi hRN hQR hQH hlog
      (hmem s hs).1 (hmem s hs).2 a hQq hqR happrox
  have hFcont (s : ℕ) :
      Continuous (fun θ => GoldbachBeaumontSmooth.smoothRectangle (C / s) 0 A B D F e f ((s : ℝ) * θ)) :=
    (GoldbachBeaumontSmooth.continuous_smoothRectangle (C / s) 0 A B D F e f).comp
      (continuous_const.mul continuous_id)
  have hh := GoldbachBeaumontSmooth.small_product_combination_saving (groupInterval b t)
    (groupedCoeff HC j b t)
    (fun s θ => GoldbachBeaumontSmooth.smoothRectangle (C / s) 0 A B D F e f ((s : ℝ) * θ))
    (fun s _ => hFcont s) huv (Nat.cast_nonneg N) hg1 hcardS hcoeff hEach
  calc
    _ = ∫ θ in α..α + 1 / (H : ℝ), ‖∑ s ∈ groupInterval b t,
          groupedCoeff HC j b t s *
            GoldbachBeaumontSmooth.smoothRectangle (C / s) 0 A B D F e f ((s : ℝ) * θ)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [hshape θ]
    _ ≤ (N : ℝ) / (g : ℝ) ^ 360 := hh
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos hgp 30)
      (pow_le_pow_right₀ hg1 (by norm_num : 30 ≤ 360))

/-- Geometry lemmas for the 11/24-scale high- and low-denominator branches. -/
theorem eventually_geom11 (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ Z : ℕ in Filter.atTop,
      lowFac11 m Z ^ 2 ≤ upFac11 m Z ∧
      64 * scale Z < upFac11 m Z ^ 3 ∧
      2 * ⌊(scale Z : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ upFac11 m Z ∧
      4 * denCut11 m Z * appBound11 m Z ≤ win11 Z ∧
      2 * denCut11 m Z ≤ appBound11 m Z ∧
      0 < physWin11 Z ∧
      (appBound11 m Z : ℝ) * (logScale Z : ℝ) ^ (100 * m) ≤ (physWin11 Z : ℝ) ∧
      4 * logScale Z ^ (12 * m) ≤ win11 Z ∧
      6 * (physWin11 Z : ℝ) / (win11 Z : ℝ) ≤ 1 ∧
      (logScale Z : ℝ) ^ (5000 * m) ≤ (win11 Z : ℝ) ∧
      (win11 Z : ℝ) ^ 2 ≤ (scale Z : ℝ) ∧
      (scale Z : ℝ) * (logScale Z : ℝ) ^ (5000 * m) ≤ (win11 Z : ℝ) ^ 3 ∧
      (win11 Z : ℝ) / (2 * (logScale Z : ℝ) ^ (2000 * m)) ≤ (appBound11 m Z : ℝ) ∧
      appBound11 m Z ≤ win11 Z ∧
      win11 Z ≤ scale Z ∧
      1 + Real.log (64 * (scale Z : ℝ)) ≤ (logScale Z : ℝ) ∧
      4 ≤ appBound11 m Z ∧
      2 * majCut11 m Z ≤ Z ∧
      (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale Z : ℝ) ^ m := by
  have hupPow : ∀ᶠ Z : ℕ in Filter.atTop,
      (Z : ℝ) ^ (65 / 144 : ℝ) ≤ (upFac11 m Z : ℝ) := by
    simpa only [upFac11, physWin11, Nat.div_div_eq_div_mul] using
      eventually_divided_win11_power (100 * m)
  have hprogPow : ∀ᶠ Z : ℕ in Filter.atTop,
      (Z : ℝ) ^ (65 / 144 : ℝ) ≤ (progWin11 m Z : ℝ) := by
    simpa only [progWin11, appBound11, Nat.div_div_eq_div_mul, Nat.mul_comm] using
      eventually_divided_win11_power (2000 * m)
  filter_upwards [
    hupPow, hprogPow,
    eventually_mul_logScale_power_le_rpow 1 (by norm_num) (202 * m) (65 / 144) (by norm_num),
    eventually_mul_logScale_power_le_rpow 384 (by norm_num) 0 (17 / 48) (by norm_num),
    eventually_mul_logScale_power_le_rpow 6 (by norm_num) 0 (17 / 144) (by norm_num),
    eventually_mul_logScale_power_le_rpow 1 (by norm_num) (1000 * m) (65 / 144) (by norm_num),
    eventually_mul_logScale_power_le_rpow 2 (by norm_num) (5000 * m) (11 / 24) (by norm_num),
    eventually_mul_logScale_power_le_rpow 24 (by norm_num) (5000 * m) (3 / 8) (by norm_num),
    eventually_mul_logScale_power_le_rpow 2 (by norm_num) (18 * m) 1 (by norm_num),
    logScale_tendsto.eventually_ge_atTop (max 1000000 (8 ^ (4 * m + 1) + 8)),
    eventually_ge_atTop (1000000 : ℕ)]
    with Z hB hprog hApow hlarge hroot hQ hH5000 hH3pow hmaj hg hZ
  have hZp : 0 < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
  have hZ0 : 0 ≤ (Z : ℝ) := hZp.le
  have hZ1 : (1 : ℝ) ≤ Z := by exact_mod_cast (by omega : 1 ≤ Z)
  have hN : (scale Z : ℝ) = 3 * (Z : ℝ) := by simp [scale]
  have hg100 : 1000000 ≤ logScale Z := (le_max_left _ _).trans hg
  have hg8N : 8 ^ (4 * m + 1) + 8 ≤ logScale Z := (le_max_right _ _).trans hg
  have hg1 : 1 ≤ logScale Z := by omega
  have hgpos : 0 < logScale Z := by omega
  have hgposr : (0 : ℝ) < logScale Z := by exact_mod_cast hgpos
  have hwin := win11_bounds (by omega : 16 ≤ Z)
  -- 1. lowFac11^2 ≤ upFac11
  have hA' : lowFac11 m Z ^ 2 ≤ upFac11 m Z := by
    have ha : (logScale Z : ℝ) ^ (202 * m) ≤ (upFac11 m Z : ℝ) := by
      simpa only [one_mul] using hApow.trans hB
    have hcast : ((lowFac11 m Z ^ 2 : ℕ) : ℝ) = (logScale Z : ℝ) ^ (202 * m) := by
      simp only [lowFac11, Nat.cast_pow, ← pow_mul]
      rw [show (101 * m) * 2 = 202 * m by omega]
    have h2 : ((lowFac11 m Z ^ 2 : ℕ) : ℝ) ≤ (upFac11 m Z : ℝ) := by rw [hcast]; exact ha
    exact_mod_cast h2
  -- 2. 64 * scale Z < upFac11^3
  have hcube : 64 * scale Z < upFac11 m Z ^ 3 := by
    have hBcube := pow_le_pow_left₀ (Real.rpow_nonneg hZ0 _) hB 3
    have hBcube' : (Z : ℝ) ^ (65 / 48 : ℝ) ≤ (upFac11 m Z : ℝ) ^ 3 := by
      simpa only [← Real.rpow_mul_natCast hZ0, Nat.cast_ofNat,
        show (65 / 144 : ℝ) * 3 = 65 / 48 by norm_num] using hBcube
    have hlarge' : 384 ≤ (Z : ℝ) ^ (17 / 48 : ℝ) := by simpa using hlarge
    have hlargeZ := mul_le_mul_of_nonneg_right hlarge' hZ0
    have hprod : (Z : ℝ) ^ (17 / 48 : ℝ) * (Z : ℝ) = (Z : ℝ) ^ (65 / 48 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Z : ℝ)]
      rw [← Real.rpow_add hZp]; congr 1; norm_num
    rw [hprod] at hlargeZ
    have h : 192 * (Z : ℝ) < (upFac11 m Z : ℝ) ^ 3 := by linarith [hlargeZ.trans hBcube']
    have hh : 64 * (scale Z : ℝ) < (upFac11 m Z : ℝ) ^ 3 := by rw [hN]; nlinarith only [h]
    exact_mod_cast hh
  -- 3. 2 * mobiusCutoff Z ≤ upFac11
  have hcut' : 2 * ⌊(scale Z : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ upFac11 m Z := by
    have hroot' : 6 ≤ (Z : ℝ) ^ (17 / 144 : ℝ) := by simpa using hroot
    have hrootZ := mul_le_mul_of_nonneg_right hroot' (Real.rpow_nonneg hZ0 (1 / 3 : ℝ))
    rw [← Real.rpow_add hZp] at hrootZ
    norm_num only [show (17 / 144 : ℝ) + 1 / 3 = 65 / 144 by norm_num] at hrootZ
    have hcut : ((⌊(scale Z : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℕ) : ℝ) ≤ 3 * (Z : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        _ ≤ (scale Z : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
        _ = (3 : ℝ) ^ (1 / 3 : ℝ) * (Z : ℝ) ^ (1 / 3 : ℝ) := by
            rw [hN, Real.mul_rpow (by norm_num) hZ0]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num))
            (Real.rpow_nonneg hZ0 _)
    have ht : 2 * ((⌊(scale Z : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (upFac11 m Z : ℝ) := by
      linarith [hrootZ.trans hB]
    exact_mod_cast ht
  -- 4-5. 4*Q*R ≤ H and 2*Q ≤ R
  have hQh : denCut11 m Z ≤ progWin11 m Z := by
    exact_mod_cast (by simpa only [one_mul, denCut11, Nat.cast_pow] using hQ.trans hprog :
      (denCut11 m Z : ℝ) ≤ (progWin11 m Z : ℝ))
  have hqR : 2 * denCut11 m Z ≤ appBound11 m Z := by
    have hr : 24 * (appBound11 m Z / 24) ≤ appBound11 m Z := Nat.mul_div_le (appBound11 m Z) 24
    dsimp only [progWin11] at hQh; omega
  have hpow4 : 4 ≤ logScale Z ^ (1000 * m) := by
    calc 4 ≤ logScale Z ^ 2 := by nlinarith only [hg100]
      _ ≤ _ := pow_le_pow_right₀ hg1 (by omega)
  have hsq4 : 4 * denCut11 m Z ≤ logScale Z ^ (2000 * m) := by
    dsimp [denCut11]
    have h2 : 4 * logScale Z ^ (1000 * m) ≤ (logScale Z ^ (1000 * m)) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_right _ hpow4
    have h3 : (logScale Z ^ (1000 * m)) ^ 2 = logScale Z ^ (2000 * m) := by
      rw [← pow_mul]; congr 1; omega
    rwa [h3] at h2
  have hdivR : logScale Z ^ (2000 * m) * appBound11 m Z ≤ win11 Z :=
    Nat.mul_div_le (win11 Z) (logScale Z ^ (2000 * m))
  have hQH : 4 * denCut11 m Z * appBound11 m Z ≤ win11 Z :=
    (Nat.mul_le_mul_right (appBound11 m Z) hsq4).trans hdivR
  -- 6-9. physWin11, aux bounds
  have hR4 : 4 ≤ appBound11 m Z := by
    have : 4 ≤ denCut11 m Z := hpow4
    omega
  have hH24 : 24 ≤ win11 Z := by
    have h1 : 4 * 4 * 4 ≤ 4 * denCut11 m Z * appBound11 m Z := by
      have : 4 ≤ denCut11 m Z := hpow4
      nlinarith only [this, hR4]
    omega
  have hphys : 0 < physWin11 Z := Nat.div_pos hH24 (by norm_num)
  have hpow24 : 24 * logScale Z ^ (100 * m) ≤ logScale Z ^ (2000 * m) := by
    calc
      _ ≤ logScale Z * logScale Z ^ (100 * m) := Nat.mul_le_mul_right _ (by omega : 24 ≤ logScale Z)
      _ = logScale Z ^ (100 * m + 1) := (pow_succ' (logScale Z) (100 * m)).symm
      _ ≤ _ := pow_le_pow_right₀ hg1 (by omega)
  have hprodR : appBound11 m Z * logScale Z ^ (100 * m) ≤ physWin11 Z := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 24)).2
    calc
      _ = (24 * logScale Z ^ (100 * m)) * appBound11 m Z := by ac_rfl
      _ ≤ logScale Z ^ (2000 * m) * appBound11 m Z := Nat.mul_le_mul_right _ hpow24
      _ ≤ win11 Z := hdivR
  have h12 : 4 * logScale Z ^ (12 * m) ≤ win11 Z := by
    have hQH' : denCut11 m Z ≤ win11 Z := by
      have : denCut11 m Z ≤ appBound11 m Z := by omega
      exact this.trans (Nat.div_le_self _ _)
    calc
      _ ≤ logScale Z * logScale Z ^ (12 * m) := Nat.mul_le_mul_right _ (by omega : 4 ≤ logScale Z)
      _ = logScale Z ^ (12 * m + 1) := (pow_succ' (logScale Z) (12 * m)).symm
      _ ≤ logScale Z ^ (1000 * m) := pow_le_pow_right₀ hg1 (by omega)
      _ ≤ win11 Z := by simpa only [denCut11] using hQH'
  have h6phys : 6 * (physWin11 Z : ℝ) / (win11 Z : ℝ) ≤ 1 := by
    have hHpR : (0 : ℝ) < (win11 Z : ℝ) := by exact_mod_cast (by omega : 0 < win11 Z)
    rw [div_le_one hHpR]
    have h24 : 24 * physWin11 Z ≤ win11 Z := Nat.mul_div_le (win11 Z) 24
    have h24r : 24 * (physWin11 Z : ℝ) ≤ (win11 Z : ℝ) := by exact_mod_cast h24
    linarith only [h24r]
  -- 10-12. residual power inequalities: g^(5000m) ≤ H, H^2 ≤ N, N * g^(5000m) ≤ H^3
  have hH5000' : (logScale Z : ℝ) ^ (5000 * m) ≤ (win11 Z : ℝ) := by linarith only [hH5000, hwin.1]
  have hH2 : (win11 Z : ℝ) ^ 2 ≤ (scale Z : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hwin.2 2
    have h2 : ((Z : ℝ) ^ (11 / 24 : ℝ)) ^ 2 = (Z : ℝ) ^ (11 / 12 : ℝ) := by
      rw [← Real.rpow_mul_natCast hZ0]; norm_num
    rw [h2] at h1
    have h3 : (Z : ℝ) ^ (11 / 12 : ℝ) ≤ (Z : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num : (11 / 12 : ℝ) ≤ 1)
    rw [hN]; linarith only [h1, h3, hZp]
  have hH3 : (scale Z : ℝ) * (logScale Z : ℝ) ^ (5000 * m) ≤ (win11 Z : ℝ) ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hwin.1 3
    have h2 : ((Z : ℝ) ^ (11 / 24 : ℝ) / 2) ^ 3 = (Z : ℝ) ^ (11 / 8 : ℝ) / 8 := by
      rw [div_pow, ← Real.rpow_mul_natCast hZ0]; norm_num
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hH3pow hZ0
    have h4 : (Z : ℝ) * (Z : ℝ) ^ (3 / 8 : ℝ) = (Z : ℝ) ^ (11 / 8 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Z : ℝ)]
      rw [← Real.rpow_add hZp]; norm_num
    rw [h4] at h3
    rw [hN]
    linarith only [h1, h3]
  -- 13-19. remaining bounds
  have hRlo : (win11 Z : ℝ) / (2 * (logScale Z : ℝ) ^ (2000 * m)) ≤ (appBound11 m Z : ℝ) := by
    have hf : (win11 Z : ℝ) < (logScale Z : ℝ) ^ (2000 * m) * ((appBound11 m Z : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (win11 Z) (pow_pos hgpos (2000 * m))
    have hR1r : (1 : ℝ) ≤ appBound11 m Z := by exact_mod_cast (by omega : 1 ≤ appBound11 m Z)
    have hden : 0 < (logScale Z : ℝ) ^ (2000 * m) := pow_pos hgposr _
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hden)).2
    have hmul := mul_le_mul_of_nonneg_left
      (show (appBound11 m Z : ℝ) + 1 ≤ 2 * (appBound11 m Z : ℝ) by linarith only [hR1r]) hden.le
    calc
      (win11 Z : ℝ) ≤ (logScale Z : ℝ) ^ (2000 * m) * (2 * (appBound11 m Z : ℝ)) := hf.le.trans hmul
      _ = (appBound11 m Z : ℝ) * (2 * (logScale Z : ℝ) ^ (2000 * m)) := by ac_rfl
  have hwinN : win11 Z ≤ scale Z := by
    have h1 : (win11 Z : ℝ) ≤ (scale Z : ℝ) := by
      have : (win11 Z : ℝ) ≤ (Z : ℝ) := hwin.2.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num : (11 / 24 : ℝ) ≤ 1))
      rw [hN]; linarith only [this, hZp]
    exact_mod_cast h1
  have hmaj' : 2 * majCut11 m Z ≤ Z := by
    rw [Real.rpow_one] at hmaj
    have hmajR : ((2 * majCut11 m Z : ℕ) : ℝ) ≤ (Z : ℝ) := by
      dsimp [majCut11]; push_cast; exact hmaj
    exact_mod_cast hmajR
  have hg8' : (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale Z : ℝ) ^ m := by
    have h1 : (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale Z : ℝ) := by exact_mod_cast hg8N
    have h2 : (1 : ℝ) ≤ (logScale Z : ℝ) := by exact_mod_cast hg1
    exact h1.trans (le_self_pow₀ h2 (by omega))
  exact ⟨hA', hcube, hcut', hQH, hqR, hphys, by exact_mod_cast hprodR, h12, h6phys,
    hH5000', hH2, hH3, hRlo, Nat.div_le_self _ _, hwinN,
    natural_log_margin (by omega) (by omega), hR4, hmaj', hg8'⟩

/-- High-denominator cell bound at scale `win11 Z`. -/
theorem high_cells11 (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ Z : ℕ in Filter.atTop, ∀ L D : ℕ, L + D + 1 ≤ scale Z →
      ∀ α : ℝ, ∀ a q : ℕ,
      denCut11 m Z < q → q ≤ appBound11 m Z → a.Coprime q →
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appBound11 m Z : ℝ)) →
      (∫ θ in α..(α + 1 / (win11 Z : ℝ)), ‖BulkCircle.S L D θ‖ ^ 2) ≤
        (scale Z : ℝ) / (logScale Z : ℝ) ^ (3 * m) := by
  filter_upwards [eventually_geom11 m hm,
    logScale_tendsto.eventually_ge_atTop 1000000, eventually_ge_atTop (1 : ℕ)]
    with Z hgeom hg hZ
  obtain ⟨hA', hcube, hcut', hQH, hqR, hphys, hprodR, h12, h6phys,
    hH5000, hH2, hH3, hRlo, hRhi, hwinN, hlogN_raw, _hR4, _hmaj, _hg8⟩ := hgeom
  have hboxes : ∀ C ≤ scale Z, ∀ j < 3,
      ∀ b ∈ activeChoices (scale Z) (mobiusCutoff Z) j (Finset.Ioc 0 C),
      ∀ α : ℝ, ∀ a q : ℕ,
      denCut11 m Z < q → q ≤ appBound11 m Z → a.Coprime q →
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appBound11 m Z : ℝ)) →
      (∫ θ in α..(α + 1 / (win11 Z : ℝ)), ‖boxPrefix (mobiusCutoff Z) j b C θ‖ ^ 2) ≤
        (scale Z : ℝ) / (logScale Z : ℝ) ^ (30 * m) := by
    intro C hCN j hj b hb α a q hqlo hqhi hc happ
    have hcut := mobiusCutoff_bounds hZ
    obtain ⟨n, hn, hnz⟩ := (mem_filter.mp hb).2
    have hnN := (mem_Ioc.mp hn).2.trans hCN
    have hA : (1 : ℝ) ≤ lowFac11 m Z := by
      exact_mod_cast one_le_pow₀ (logScale_pos Z) (n := 101 * m)
    have hAB : (lowFac11 m Z : ℝ) ^ 2 ≤ upFac11 m Z := by exact_mod_cast hA'
    have hN : (n : ℝ) ≤ scale Z := by exact_mod_cast hnN
    have hB : 64 * (scale Z : ℝ) < (upFac11 m Z : ℝ) ^ 3 := by exact_mod_cast hcube
    have hq : 0 < q := (pow_pos (logScale_pos Z) (1000 * m)).trans hqlo
    have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
    have hgL : (1000000 : ℝ) ≤ logScale Z := by exact_mod_cast hg
    have hgL1 : (1 : ℝ) ≤ logScale Z := by linarith
    have hgmL : (logScale Z : ℝ) ≤ (logScale Z : ℝ) ^ m := by
      exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) (logScale Z)
    rcases box_grouping hj b hnz hA hAB hN hB with ⟨t, ht, hlo, hhi⟩ | hrest
    · -- Type II branch
      have happ' : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
        apply happ.trans
        apply one_div_le_one_div_of_le (by positivity)
        have hh : (q : ℝ) ≤ appBound11 m Z := by exact_mod_cast hqhi
        nlinarith only [hh, hqr]
      have hwidth : 6 * (physWin11 Z : ℝ) * (1 / (win11 Z : ℝ)) ≤ 1 := by
        simpa only [mul_one_div] using h6phys
      have hlo' : ((logScale Z : ℝ) ^ m) ^ 101 ≤ ∏ i ∈ t, upper j b i := by
        rw [← pow_mul, Nat.mul_comm m 101]
        simpa only [lowFac11, Nat.cast_pow] using hlo
      have hbound : (upFac11 m Z : ℝ) * (logScale Z : ℝ) ^ (100 * m) ≤ (physWin11 Z : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (physWin11 Z) (logScale Z ^ (100 * m))
      have hhi' : (∏ i ∈ t, upper j b i) * ((logScale Z : ℝ) ^ m) ^ 100 ≤ (physWin11 Z : ℝ) := by
        rw [← pow_mul, Nat.mul_comm m 100]
        exact (mul_le_mul_of_nonneg_right hhi (by positivity)).trans hbound
      have hqlo' : ((logScale Z : ℝ) ^ m) ^ 100 ≤ (q : ℝ) := by
        rw [← pow_mul, Nat.mul_comm m 100]
        exact (pow_le_pow_right₀ hgL1 (by omega : 100 * m ≤ 1000 * m)).trans
          (by exact_mod_cast hqlo.le)
      have hqhi' : (q : ℝ) * ((logScale Z : ℝ) ^ m) ^ 100 ≤ (physWin11 Z : ℝ) := by
        rw [← pow_mul, Nat.mul_comm m 100]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hqhi) (by positivity)).trans hprodR
      have hlogq : 1 + Real.log (2 * (q : ℝ)) ≤ (logScale Z : ℝ) ^ m := by
        have hqN : q ≤ scale Z := (hqhi.trans hRhi).trans hwinN
        have hqr' : (q : ℝ) ≤ (scale Z : ℝ) := by exact_mod_cast hqN
        have hl := Real.log_le_log (by positivity : 0 < 2 * (q : ℝ))
          (show 2 * (q : ℝ) ≤ 64 * (scale Z : ℝ) by linarith [hqr'])
        linarith only [hlogN_raw, hl, hgmL]
      have hlogN : 1 + Real.log (64 * (scale Z : ℝ)) ≤ (logScale Z : ℝ) ^ m := hlogN_raw.trans hgmL
      have hres := typeII_box_cell hj b hb hCN t ht α (1 / (win11 Z : ℝ)) ((logScale Z : ℝ) ^ m)
        (by linarith only [hgL, hgmL]) hphys hq (by positivity) hwidth (a : ℤ) hc.isCoprime
        (by simpa using happ') hlo' hhi' hqlo' hqhi' hlogq hlogN
      have h30 : ((logScale Z : ℝ) ^ m) ^ 30 = (logScale Z : ℝ) ^ (30 * m) := by
        rw [← pow_mul, Nat.mul_comm m 30]
      simpa only [h30] using hres
    · -- Residual branch
      let S := (slots j).attach
      let t := S.filter (fun i => upper j b i < (lowFac11 m Z : ℝ))
      have ht : t ⊆ S := filter_subset _ _
      have hts : upperNat b t ≤ logScale Z ^ (101 * m) := by
        have hh : (upperNat b t : ℝ) < (lowFac11 m Z : ℝ) := by
          simpa only [cast_upperNat] using hrest.1
        exact_mod_cast hh.le
      have htN : upperNat b t ≤ scale Z := by
        have h1 : (upperNat b t : ℝ) ≤ (logScale Z : ℝ) ^ (5000 * m) := by
          exact_mod_cast hts.trans (pow_le_pow_right₀ (logScale_pos Z) (by omega))
        have h2 : (upperNat b t : ℝ) ≤ (scale Z : ℝ) := h1.trans (hH5000.trans (by exact_mod_cast hwinN))
        exact_mod_cast h2
      have hcomp (i : {i // i ∈ slots j}) (hi : i ∈ S \ t) :
          (upFac11 m Z : ℝ) < upper j b i := by
        have hh := mem_sdiff.mp hi
        rcases hrest.2.2 i hh.1 with hs | hb'
        · exact False.elim (hh.2 (mem_filter.mpr ⟨hh.1, hs⟩))
        · exact hb'
      have hcompcard : (S \ t).card ≤ 2 :=
        (card_le_card (show S \ t ⊆ S.filter (fun i => (upFac11 m Z : ℝ) < upper j b i) from
          fun i hi => mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hcomp i hi⟩)).trans hrest.2.1
      have hlarge : ∀ i ∈ S \ t, i.1 < j + 1 := by
        intro i hi
        apply large_box_factor_is_smooth (mem_filter.mp hb).1 (Nat.ne_of_gt hcut.1)
          (B := (upFac11 m Z : ℝ)) _ (hcomp i hi)
        exact_mod_cast hcut'
      let r := reducedRational a q hq hc
      have hrden : r.den = q := rfl
      have hrcast : (r : ℝ) = (a : ℝ) / q := reducedRational_cast a q hq hc
      set g : ℕ := logScale Z ^ m with hgdef
      have hg' : 1000000 ≤ g := hg.trans (Nat.le_self_pow (by omega : m ≠ 0) (logScale Z))
      have gpow : ∀ k : ℕ, ((g : ℝ)) ^ k = (logScale Z : ℝ) ^ (k * m) := by
        intro k; rw [hgdef, Nat.cast_pow, ← pow_mul, Nat.mul_comm m k]
      have hN1 : 1 ≤ scale Z := hZ.trans (Nat.le_mul_of_pos_left Z (by decide : 0 < 3))
      have hRN : appBound11 m Z ≤ scale Z := hRhi.trans hwinN
      have he := residual_box_cell11 (HC := mobiusCutoff Z) (N := scale Z) (g := g)
        (H := win11 Z) (R := appBound11 m Z) hj hCN b t ht
        (by rw [hgdef, ← pow_mul, Nat.mul_comm m 101]; exact hts) htN hcompcard hlarge
        hg' hN1 (by rw [gpow 5000]; exact hH5000) hH2 (by rw [gpow 5000]; exact hH3)
        (by rw [gpow 2000]; exact hRlo) (by exact_mod_cast hRhi) hRN
        (by rw [gpow 1000]; exact_mod_cast hqR) (by rw [gpow 1000]; exact_mod_cast hQH)
        (by rw [hgdef, Nat.cast_pow]; exact hlogN_raw.trans hgmL)
        r (by rw [hrden, hgdef, ← pow_mul, Nat.mul_comm m 1000]; exact hqlo)
        (by rw [hrden]; exact hqhi) (by simpa only [hrden, hrcast] using happ)
      have h30 : ((g : ℝ)) ^ 30 = (logScale Z : ℝ) ^ (30 * m) := gpow 30
      simpa only [boxPrefix, coefficientPolynomial, h30] using he
  -- Lift box cells to BulkCircle.S via band_cell_of_mangoldt + mangoldt_prefix_energy
  intro L D hupper α a q hqlo hqhi hc happ
  have hcut := mobiusCutoff_bounds hZ
  have hHp : 0 < win11 Z := hphys.trans_le (Nat.div_le_self _ _)
  have hHpR : 0 < (win11 Z : ℝ) := by exact_mod_cast hHp
  have hgL : (1000000 : ℝ) ≤ logScale Z := by exact_mod_cast hg
  have hgmL : (logScale Z : ℝ) ≤ (logScale Z : ℝ) ^ m := by
    exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) (logScale Z)
  have hgR : (16 : ℝ) ≤ (logScale Z : ℝ) ^ m := (by linarith : (16 : ℝ) ≤ logScale Z).trans hgmL
  have hN1 : 1 ≤ scale Z := hZ.trans (Nat.le_mul_of_pos_left Z (by decide : 0 < 3))
  have hNpos : 0 < (scale Z : ℝ) := by exact_mod_cast hN1
  have hlog : Real.log (scale Z : ℝ) ≤ (logScale Z : ℝ) ^ m := by
    have hh := Real.log_le_log hNpos (show (scale Z : ℝ) ≤ 64 * (scale Z : ℝ) by linarith [hNpos])
    linarith only [hlogN_raw, hh, hgmL]
  have hlarge : 4 * ((logScale Z : ℝ) ^ m) ^ 12 ≤ (win11 Z : ℝ) := by
    rw [← pow_mul, Nat.mul_comm m 12]; exact_mod_cast h12
  have h30 : ((logScale Z : ℝ) ^ m) ^ 30 = (logScale Z : ℝ) ^ (30 * m) := by
    rw [← pow_mul, Nat.mul_comm m 30]
  have hlog2 : ((Nat.log 2 (scale Z) + 1 : ℕ) : ℝ) ≤ 2 * ((logScale Z : ℝ) ^ m) :=
    (log2_scale_count Z).trans (by linarith [hgmL])
  have hres : (∫ t in α..(α + 1 / (win11 Z : ℝ)), ‖BulkCircle.S L D t‖ ^ 2) ≤
      (scale Z : ℝ) / ((logScale Z : ℝ) ^ m) ^ 3 :=
    band_cell_of_mangoldt (scale Z) L D (win11 Z) α ((logScale Z : ℝ) ^ m)
      hN1 hupper hHp hgR hlog hlarge (by
        intro C hCN
        have he := mangoldt_prefix_energy (scale Z) (mobiusCutoff Z) C hCN hcut.2.1 hcut.2.2
          ((logScale Z : ℝ) ^ m) α (α + 1 / (win11 Z : ℝ)) hgR (by linarith [one_div_pos.mpr hHpR])
          hlog2 (fun j hj b hb =>
            by simpa only [h30] using hboxes C hCN j hj b hb α a q hqlo hqhi hc happ)
        simpa only [mangoldtPrefix_eq_prefixPoly] using he)
  have h3 : ((logScale Z : ℝ) ^ m) ^ 3 = (logScale Z : ℝ) ^ (3 * m) := by
    rw [← pow_mul, Nat.mul_comm m 3]
  simpa only [h3] using hres

/-- Cell-local minor-arc bound for `BulkCircle.S Z Z` at scale `win11 Z`. -/
theorem local_minor11 (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ Z : ℕ in Filter.atTop, ∀ j < win11 Z,
      (∫ t in ((j : ℝ) / (win11 Z : ℝ))..(((j : ℝ) + 1) / (win11 Z : ℝ)),
        (GoldbachBlockGeometry.arcs (majCut11 m Z) Z)ᶜ.indicator
          (fun u => ‖BulkCircle.S Z Z u‖ ^ 2) t) ≤
        ((3 * Z : ℕ) : ℝ) / (logScale Z : ℝ) ^ (3 * m) := by
  filter_upwards [prefix_error11 m hm, high_cells11 m hm, eventually_geom11 m hm,
    logScale_tendsto.eventually_ge_atTop 1000000, eventually_ge_atTop (10 : ℕ)]
    with Z herror hhi hgeom hg hZ
  obtain ⟨_hA, _hcube, _hcut, _hQH, _hqR, _hphys, _hprodR, _h12, _h6phys,
    _hH5000, _hH2, _hH3, _hRlo, _hRhi, _hwinN, _hlogN, hR4, hmaj, hg8⟩ := hgeom
  intro j hj
  have hRpos : 0 < appBound11 m Z := by omega
  have hHp : 0 < win11 Z := hRpos.trans_le (Nat.div_le_self _ _)
  have hHr : 0 < (win11 Z : ℝ) := by exact_mod_cast hHp
  let α : ℝ := (j : ℝ) / (win11 Z : ℝ)
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [α]; positivity, (div_le_one hHr).mpr (by exact_mod_cast hj.le)⟩
  obtain ⟨q, a, hq, hqR, ha, hc, happ⟩ :=
    GoldbachBeaumontHigh.endpoint_approximant (appBound11 m Z) hRpos α hα
  have hupper : Z + Z + 1 ≤ scale Z := by dsimp [scale]; omega
  by_cases hqsmall : q ≤ denCut11 m Z
  · -- Low-denominator branch via BeaumontLowPacket.cell_minor_energy
    let g : ℝ := logScale Z
    let N : ℝ := scale Z
    let H : ℝ := win11 Z
    let R : ℝ := appBound11 m Z
    let c : ℝ := (a : ℝ) / (q : ℝ)
    let l : ℝ := (j : ℝ) / H
    let u : ℝ := ((j : ℝ) + 1) / H
    have hgR : (1000000 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hg
    have hg0 : 0 < g := by linarith only [hgR]
    have hg1 : 1 ≤ g := by linarith only [hgR]
    have hRp : 0 < R := by dsimp [R]; exact_mod_cast hRpos
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    obtain ⟨hδ, hδhalf, _hw⟩ := pktRad11_bounds m Z hR4
    have hinv : 1 / ((q : ℝ) * R) ≤ 1 / R :=
      one_div_le_one_div_of_le hRp (by nlinarith only [mul_nonneg (sub_nonneg.mpr hq1) hRp.le])
    have habs := abs_le.mp (happ.trans hinv)
    have hlu : l ≤ u := div_le_div_of_nonneg_right (by linarith) hHr.le
    have hu_eq : u = l + 1 / H := by dsimp [u, l]; ring
    have hl : c - pktRad11 m Z ≤ l := by
      have hinvH : 0 ≤ 1 / H := by positivity
      dsimp [pktRad11] at *
      change -(1 / R) ≤ l - c ∧ l - c ≤ 1 / R at habs
      change c - (1 / R + 1 / H) ≤ l
      linarith
    have hu : u ≤ c + pktRad11 m Z := by
      change u ≤ c + (1 / R + 1 / H)
      rw [hu_eq]
      linarith only [habs.2]
    have hmainpos : 0 < majCut11 m Z := pow_pos (logScale_pos Z) _
    have he := BeaumontLowPacket.cell_minor_energy Z Z q a (majCut11 m Z) (denCut11 m Z)
      hq hqsmall ha hc hmainpos hmaj (pktRad11 m Z) l u hδ hδhalf hlu hl hu
    have heL := herror Z (by dsimp [scale]; omega) (by dsimp [scale]; omega)
    have heU := herror (Z + Z + 1) (by dsimp [scale]; omega) hupper
    have hDp : (Z : ℝ) + 1 ≤ N := by dsimp [N, scale]; exact_mod_cast (by omega : Z + 1 ≤ 3 * Z)
    have hmaincast : ((majCut11 m Z : ℕ) : ℝ) = g ^ (18 * m) := by simp only [majCut11, Nat.cast_pow, g]
    change (∫ t in l..u, _) ≤ N / g ^ (3 * m)
    apply he.trans
    rw [hmaincast]
    change BeaumontSmallModuliPolylog.totalError Z (denCut11 m Z) (pktRad11 m Z) ≤
      8 ^ (4 * m) * N / g ^ (4 * m) at heL
    change BeaumontSmallModuliPolylog.totalError (Z + Z + 1) (denCut11 m Z) (pktRad11 m Z) ≤
      8 ^ (4 * m) * N / g ^ (4 * m) at heU
    have hmodel : 8 * ((Z : ℝ) + 1) / g ^ (18 * m) ≤ 8 * N / g ^ (4 * m) := by
      calc
        _ ≤ 8 * N / g ^ (18 * m) := div_le_div_of_nonneg_right (by linarith only [hDp]) (by positivity)
        _ ≤ 8 * N / g ^ (4 * m) := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hg1 (by omega : 4 * m ≤ 18 * m))
    have hconst : (8 : ℝ) * 8 ^ (4 * m) + 8 ≤ g ^ m := by
      have hg8' : (8 : ℝ) ^ (4 * m + 1) + 8 ≤ g ^ m := hg8
      have h1 : (8 : ℝ) * 8 ^ (4 * m) = 8 ^ (4 * m + 1) := by rw [pow_succ]; ring
      linarith [hg8']
    calc
      _ ≤ 4 * (8 ^ (4 * m) * N / g ^ (4 * m) + 8 ^ (4 * m) * N / g ^ (4 * m)) +
          8 * N / g ^ (4 * m) := by gcongr
      _ = (8 * 8 ^ (4 * m) + 8) * N / g ^ (4 * m) := by ring
      _ ≤ N / g ^ (3 * m) := by
        apply (div_le_div_iff₀ (by positivity : 0 < g ^ (4 * m)) (by positivity : 0 < g ^ (3 * m))).2
        calc
          _ = (8 * 8 ^ (4 * m) + 8) * (N * g ^ (3 * m)) := by ring
          _ ≤ g ^ m * (N * g ^ (3 * m)) := mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = N * (g ^ m * g ^ (3 * m)) := by ring
          _ = N * g ^ (m + 3 * m) := by rw [← pow_add]
          _ = N * g ^ (4 * m) := by rw [show m + 3 * m = 4 * m by ring]
  · -- High-denominator branch
    have hqbig : denCut11 m Z < q := Nat.lt_of_not_ge hqsmall
    have he := hhi Z Z hupper α a q hqbig hqR hc happ
    have hS : Continuous (BulkCircle.S Z Z) := by
      unfold BulkCircle.S EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase; fun_prop
    have hmask := GoldbachBeaumontHigh.masked_cell_le
      (GoldbachBlockGeometry.arcs (majCut11 m Z) Z)ᶜ
      (GoldbachEstermann.measurable_block_arcs _ _).compl _ hS
      α (α + 1 / (win11 Z : ℝ)) (by linarith [one_div_pos.mpr hHr])
    have hend : α + 1 / (win11 Z : ℝ) = ((j : ℝ) + 1) / (win11 Z : ℝ) := by dsimp [α]; ring
    have hresult := hmask.trans he
    rw [hend] at hresult
    simpa only [α, scale] using hresult

/-! ### AP-restricted band exponential sum and twist lift -/

/-- Prime exponential sum restricted to `k ∈ Ioc L (L + D + 1)` with `k % q = b`. -/
noncomputable def apBandSum (L D q b : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ (Finset.Ioc L (L + D + 1)).filter (fun k => k % q = b),
    (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * t)

theorem continuous_apBandSum (L D q b : ℕ) : Continuous (apBandSum L D q b) := by
  unfold apBandSum EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
  fun_prop

theorem bulk_S_eq_Ioc (L D : ℕ) (t : ℝ) :
    BulkCircle.S L D t =
      ∑ k ∈ Finset.Ioc L (L + D + 1),
        (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * t) := by
  unfold BulkCircle.S EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum
  have hunion : Finset.range (L + D + 1 + 1) =
      Finset.range (L + 1) ∪ Finset.Ioc L (L + D + 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range (L + 1)) (Finset.Ioc L (L + D + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2
    omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

theorem phase_int (m : ℤ) : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (m : ℝ) = 1 := by
  unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast; ring

theorem phase_nat_mul (n : ℕ) (x : ℝ) :
    EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((n : ℝ) * x) =
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase x ^ n := by
  unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem apBandSum_eq_avg (L D q b : ℕ) (hq : 0 < q) (hb : b < q) (t : ℝ) :
    apBandSum L D q b t =
      ((q : ℂ))⁻¹ * ∑ ℓ ∈ Finset.range q,
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-((ℓ : ℝ) * (b : ℝ)) / (q : ℝ)) *
          BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hswap :
      (∑ ℓ ∈ Finset.range q,
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-((ℓ : ℝ) * (b : ℝ)) / (q : ℝ)) *
          BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ))) =
      ∑ k ∈ Finset.Ioc L (L + D + 1), ∑ ℓ ∈ Finset.range q,
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-((ℓ : ℝ) * (b : ℝ)) / (q : ℝ)) *
          ((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (t + (ℓ : ℝ) / (q : ℝ)))) := by
    simp_rw [bulk_S_eq_Ioc, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  have hinner (k : ℕ) :
      (∑ ℓ ∈ Finset.range q,
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-((ℓ : ℝ) * (b : ℝ)) / (q : ℝ)) *
            ((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (t + (ℓ : ℝ) / (q : ℝ))))) =
        (if k % q = b then (q : ℂ) else 0) *
          ((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * t)) := by
    let ω : ℂ := EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (((k : ℝ) - (b : ℝ)) / (q : ℝ))
    have hterm (ℓ : ℕ) :
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-((ℓ : ℝ) * (b : ℝ)) / (q : ℝ)) *
            ((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (t + (ℓ : ℝ) / (q : ℝ)))) =
          ω ^ ℓ * ((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * t)) := by
      have harg : (k : ℝ) * (t + (ℓ : ℝ) / (q : ℝ)) = (k : ℝ) * t + (ℓ : ℝ) * (k : ℝ) / (q : ℝ) := by ring
      rw [harg, BulkCircle.phase_add]
      have hcomb : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-((ℓ : ℝ) * (b : ℝ)) / (q : ℝ)) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((ℓ : ℝ) * (k : ℝ) / (q : ℝ)) = ω ^ ℓ := by
        rw [← BulkCircle.phase_add, ← phase_nat_mul]
        congr 1; ring
      rw [← hcomb]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    by_cases hmod : k % q = b
    · rw [ite_eq_left hmod]
      have hdiv : ((q : ℤ)) ∣ ((k : ℤ) - (b : ℤ)) :=
        ⟨(k / q : ℕ), by have := Nat.div_add_mod k q; omega⟩
      obtain ⟨m, hm⟩ := hdiv
      have hω1 : ω = 1 := by
        have harg : ((k : ℝ) - (b : ℝ)) / (q : ℝ) = (m : ℝ) := by
          have hmR : (k : ℝ) - (b : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
          rw [hmR, mul_div_cancel_left₀ _ hqR]
        dsimp [ω]; rw [harg]; exact phase_int m
      simp [hω1]
    · rw [ite_eq_right hmod]
      have hωne : ω ≠ 1 := by
        intro h1
        dsimp [ω, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase] at h1
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
        have harg : ((k : ℝ) - (b : ℝ)) / (q : ℝ) = (m : ℝ) := by
          have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
          have hm' : (((2 * Real.pi * (((k : ℝ) - (b : ℝ)) / (q : ℝ)) : ℝ) : ℂ)) =
              (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) := by
            apply mul_right_cancel₀ hI
            calc
              _ = (((2 * Real.pi * (((k : ℝ) - (b : ℝ)) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := rfl
              _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
              _ = _ := by push_cast; ring
          have hmR : 2 * Real.pi * (((k : ℝ) - (b : ℝ)) / (q : ℝ)) = 2 * Real.pi * (m : ℝ) :=
            Complex.ofReal_injective hm'
          exact mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) hmR
        have hkm : (k : ℤ) - (b : ℤ) = (m : ℤ) * (q : ℤ) := by
          have hR : (k : ℝ) - (b : ℝ) = (m : ℝ) * (q : ℝ) := (div_eq_iff hqR).mp harg
          exact_mod_cast hR
        have hmod' : (k : ℤ) % (q : ℤ) = (b : ℤ) % (q : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [hkm]; exact Int.mul_emod_left m (q : ℤ))
        have hb' : (b : ℤ) % (q : ℤ) = (b : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg b) (by exact_mod_cast hb)
        rw [hb'] at hmod'
        have hmodN : k % q = b := by exact_mod_cast hmod'
        exact hmod hmodN
      have hωq : ω ^ q = 1 := by
        rw [← phase_nat_mul]
        have harg : (q : ℝ) * (((k : ℝ) - (b : ℝ)) / (q : ℝ)) = (((k : ℤ) - (b : ℤ) : ℤ) : ℝ) := by
          push_cast; field_simp
        rw [harg]; exact phase_int ((k : ℤ) - (b : ℤ))
      rw [geom_sum_eq hωne, hωq, sub_self, zero_div]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  unfold apBandSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hmod : k % q = b
  · rw [ite_eq_left hmod, ite_eq_left hmod, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hqC, one_mul]
  · rw [ite_eq_right hmod, ite_eq_right hmod, zero_mul, mul_zero]

theorem norm_apBandSum_sq_le (L D q b : ℕ) (hq : 0 < q) (hb : b < q) (t : ℝ) :
    ‖apBandSum L D q b t‖ ^ 2 ≤
      ((q : ℝ))⁻¹ * ∑ ℓ ∈ Finset.range q, ‖BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ))‖ ^ 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [apBandSum_eq_avg L D q b hq hb t, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  have htri : ‖∑ ℓ ∈ Finset.range q,
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-((ℓ : ℝ) * (b : ℝ)) / (q : ℝ)) *
          BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ))‖ ≤
      ∑ ℓ ∈ Finset.range q, ‖BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ))‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
    rw [norm_mul, BulkCircle.norm_phase, one_mul]
  have hsq : ‖∑ ℓ ∈ Finset.range q,
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-((ℓ : ℝ) * (b : ℝ)) / (q : ℝ)) *
          BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ))‖ ^ 2 ≤
      (q : ℝ) * ∑ ℓ ∈ Finset.range q, ‖BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ))‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range q) (fun _ => (1 : ℝ))
      (fun ℓ => ‖BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ))‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    exact h1.trans hcs
  calc
    ((q : ℝ) ^ 2)⁻¹ * ‖_‖ ^ 2
        ≤ ((q : ℝ) ^ 2)⁻¹ * ((q : ℝ) * ∑ ℓ ∈ Finset.range q, ‖BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ))‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ((q : ℝ))⁻¹ * ∑ ℓ ∈ Finset.range q, ‖BulkCircle.S L D (t + (ℓ : ℝ) / (q : ℝ))‖ ^ 2 := by
      field_simp

theorem bulk_S_periodic (L D : ℕ) (t : ℝ) : BulkCircle.S L D (t + 1) = BulkCircle.S L D t := by
  simp_rw [bulk_S_eq_Ioc]
  apply Finset.sum_congr rfl
  intro k _
  have h1 : (k : ℝ) * (t + 1) = (k : ℝ) * t + ((k : ℤ) : ℝ) := by push_cast; ring
  rw [h1, BulkCircle.phase_add, phase_int (k : ℤ), mul_one]

/-- Shifted minor-arc containment: if `t ∈ [0, 1]` avoids `arcs Q₀ Z` and `q * Q₁ ≤ Q₀ < Z`,
    then `(t + ℓ / q) mod 1` avoids `arcs Q₁ Z`. -/
theorem shifted_minor_of_mem_compl {Q₀ Q₁ Z q ℓ : ℕ}
    (hq : 1 ≤ q) (hQ : q * Q₁ ≤ Q₀) (hQZ : Q₀ < Z) (_hℓ : ℓ < q)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht : t ∉ GoldbachBlockGeometry.arcs Q₀ Z) :
    (if t + (ℓ : ℝ) / (q : ℝ) < 1 then t + (ℓ : ℝ) / (q : ℝ) else t + (ℓ : ℝ) / (q : ℝ) - 1) ∉
      GoldbachBlockGeometry.arcs Q₁ Z := by
  intro hs
  obtain ⟨d, a, hd1, hdQ1, had, hcop, hdist⟩ := hs
  unfold GoldbachBlockGeometry.width at hdist
  let δ : ℤ := if t + (ℓ : ℝ) / (q : ℝ) < 1 then 0 else 1
  have hs_eq : (if t + (ℓ : ℝ) / (q : ℝ) < 1 then t + (ℓ : ℝ) / (q : ℝ) else t + (ℓ : ℝ) / (q : ℝ) - 1) =
      t + (ℓ : ℝ) / (q : ℝ) - (δ : ℝ) := by
    dsimp [δ]; split_ifs <;> simp
  rw [hs_eq] at hdist
  let num : ℤ := (a : ℤ) * (q : ℤ) - (ℓ : ℤ) * (d : ℤ) + δ * (d : ℤ) * (q : ℤ)
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hZp : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hdiff_eq : (t + (ℓ : ℝ) / (q : ℝ) - (δ : ℝ)) - (a : ℝ) / (d : ℝ) =
      t - (num : ℝ) / ((d * q : ℕ) : ℝ) := by
    dsimp [num]; push_cast; field_simp; ring
  rw [hdiff_eq] at hdist
  have hqQ1_lt_Z : (q : ℝ) * (Q₁ : ℝ) < (Z : ℝ) := by
    have : q * Q₁ < Z := lt_of_le_of_lt hQ hQZ
    exact_mod_cast this
  have hgap : (Q₁ : ℝ) / ((d : ℝ) * (Z : ℝ)) < 1 / ((d * q : ℕ) : ℝ) := by
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := mul_lt_mul_of_pos_left hqQ1_lt_Z hdp
    linarith only [this]
  have hnum_nonneg : 0 ≤ num := by
    by_contra hneg
    have hle : num ≤ -1 := by omega
    have hleR : (num : ℝ) ≤ -1 := by exact_mod_cast hle
    have hfrac : (num : ℝ) / ((d * q : ℕ) : ℝ) ≤ -(1 / ((d * q : ℕ) : ℝ)) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right hleR (by positivity)
    have h1 : 1 / ((d * q : ℕ) : ℝ) ≤ t - (num : ℝ) / ((d * q : ℕ) : ℝ) := by linarith only [ht0, hfrac]
    have h2 : 1 / ((d * q : ℕ) : ℝ) ≤ |t - (num : ℝ) / ((d * q : ℕ) : ℝ)| :=
      h1.trans (le_abs_self _)
    linarith only [hdist, hgap, h2]
  have hnum_le : num ≤ ((d * q : ℕ) : ℤ) := by
    by_contra hbig
    have hge : ((d * q : ℕ) : ℤ) + 1 ≤ num := by omega
    have hgeR : ((d * q : ℕ) : ℝ) + 1 ≤ (num : ℝ) := by exact_mod_cast hge
    have hfrac : 1 + 1 / ((d * q : ℕ) : ℝ) ≤ (num : ℝ) / ((d * q : ℕ) : ℝ) := by
      have hdq0 : ((d * q : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show (1 : ℝ) + 1 / ((d * q : ℕ) : ℝ) = (((d * q : ℕ) : ℝ) + 1) / ((d * q : ℕ) : ℝ) by field_simp]
      exact div_le_div_of_nonneg_right hgeR (by positivity)
    have h1 : 1 / ((d * q : ℕ) : ℝ) ≤ (num : ℝ) / ((d * q : ℕ) : ℝ) - t := by linarith only [ht1, hfrac]
    have h2 : 1 / ((d * q : ℕ) : ℝ) ≤ |t - (num : ℝ) / ((d * q : ℕ) : ℝ)| := by
      rw [abs_sub_comm]; exact h1.trans (le_abs_self _)
    linarith only [hdist, hgap, h2]
  let nNat : ℕ := num.toNat
  have hnNat_cast : (nNat : ℤ) = num := Int.toNat_of_nonneg hnum_nonneg
  have hnNat_le : nNat ≤ d * q := by omega
  let g : ℕ := Nat.gcd nNat (d * q)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right nNat (Nat.mul_pos (by omega) (by omega))
  let a' : ℕ := nNat / g
  let d' : ℕ := (d * q) / g
  have hd'pos : 1 ≤ d' := by
    have h1 : g ≤ d * q := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.gcd_dvd_right _ _)
    exact Nat.div_pos h1 hgpos
  have hd'le : d' ≤ Q₀ := by
    have h1 : d' ≤ d * q := Nat.div_le_self _ _
    have h2 : d * q ≤ q * Q₁ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left q hdQ1
    omega
  have ha'le : a' ≤ d' := Nat.div_le_div_right hnNat_le
  have hcop' : a'.Coprime d' := Nat.coprime_div_gcd_div_gcd hgpos
  have hfrac_eq : (a' : ℝ) / (d' : ℝ) = (num : ℝ) / ((d * q : ℕ) : ℝ) := by
    have h1 : g * a' = nNat := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : g * d' = d * q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hnumR : (nNat : ℝ) = (num : ℝ) := by exact_mod_cast hnNat_cast
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
    have h1R : (g : ℝ) * (a' : ℝ) = (num : ℝ) := by rw [← hnumR]; exact_mod_cast h1
    have h2R : (g : ℝ) * (d' : ℝ) = ((d * q : ℕ) : ℝ) := by exact_mod_cast h2
    rw [← h1R, ← h2R, mul_div_mul_left _ _ hgR]
  have hdist' : |t - (a' : ℝ) / (d' : ℝ)| ≤ GoldbachBlockGeometry.width Q₀ Z d' := by
    unfold GoldbachBlockGeometry.width
    rw [hfrac_eq]
    apply hdist.trans
    have hd'_le_dq : (d' : ℝ) ≤ (d : ℝ) * (q : ℝ) := by
      have : d' ≤ d * q := Nat.div_le_self _ _
      exact_mod_cast this
    have hqQ1_le : (q : ℝ) * (Q₁ : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ
    have h1 : (Q₁ : ℝ) / ((d : ℝ) * (Z : ℝ)) = ((q : ℝ) * (Q₁ : ℝ)) / (((d : ℝ) * (q : ℝ)) * (Z : ℝ)) := by
      field_simp
    rw [h1]
    calc
      ((q : ℝ) * (Q₁ : ℝ)) / (((d : ℝ) * (q : ℝ)) * (Z : ℝ))
          ≤ (Q₀ : ℝ) / (((d : ℝ) * (q : ℝ)) * (Z : ℝ)) :=
        div_le_div_of_nonneg_right hqQ1_le (by positivity)
      _ ≤ (Q₀ : ℝ) / ((d' : ℝ) * (Z : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_right hd'_le_dq hZp.le)
  exact ht ⟨d', a', hd'pos, hd'le, ha'le, hcop', hdist'⟩

/-- Shifting a cell by `ℓ / q` and applying 1-periodicity costs at most a factor of 2. -/
theorem shifted_cell_minor_le {Q₀ Q₁ Z H₀ q ℓ j : ℕ}
    (hH₀ : 0 < H₀) (hq : 1 ≤ q) (hQ : q * Q₁ ≤ Q₀) (hQZ : Q₀ < Z)
    (hℓ : ℓ < q) (hj : j < H₀) {E : ℝ} (_hE : 0 ≤ E)
    (hcell : ∀ k < H₀,
      (∫ u in ((k : ℝ) / (H₀ : ℝ))..(((k : ℝ) + 1) / (H₀ : ℝ)),
        (GoldbachBlockGeometry.arcs Q₁ Z)ᶜ.indicator
          (fun v => ‖BulkCircle.S Z Z v‖ ^ 2) u) ≤ E) :
    (∫ t in ((j : ℝ) / (H₀ : ℝ))..(((j : ℝ) + 1) / (H₀ : ℝ)),
      (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
        (fun u => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (q : ℝ))‖ ^ 2) t) ≤ 2 * E := by
  have hH₀R : (0 : ℝ) < H₀ := by exact_mod_cast hH₀
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hScont : Continuous (fun v : ℝ => ‖BulkCircle.S Z Z v‖ ^ 2) := by
    unfold BulkCircle.S EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase; fun_prop
  have hW0 : MeasurableSet (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ :=
    (GoldbachEstermann.measurable_block_arcs Q₀ Z).compl
  have hW1 : MeasurableSet (GoldbachBlockGeometry.arcs Q₁ Z)ᶜ :=
    (GoldbachEstermann.measurable_block_arcs Q₁ Z).compl
  let f1 : ℝ → ℝ := (GoldbachBlockGeometry.arcs Q₁ Z)ᶜ.indicator (fun v => ‖BulkCircle.S Z Z v‖ ^ 2)
  let g : ℝ → ℝ := fun u => if u < 1 then f1 u else f1 (u - 1)
  have hf1_nn (v : ℝ) : 0 ≤ f1 v := Set.indicator_nonneg (fun _ _ => sq_nonneg _) v
  have hg_nn (u : ℝ) : 0 ≤ g u := by dsimp [g]; split_ifs <;> exact hf1_nn _
  have hf1_int (a b : ℝ) : IntervalIntegrable f1 volume a b := by
    have hi := hScont.intervalIntegrable (μ := volume) a b
    exact ⟨hi.1.indicator hW1, hi.2.indicator hW1⟩
  have hg_int (a b : ℝ) : IntervalIntegrable g volume a b := by
    have hleft : IntervalIntegrable ((Set.Iio (1 : ℝ)).indicator f1) volume a b := by
      have hi := hf1_int a b
      exact ⟨hi.1.indicator measurableSet_Iio, hi.2.indicator measurableSet_Iio⟩
    have hright_raw : IntervalIntegrable (fun u => f1 (u - 1)) volume a b := by
      simpa only [sub_add_cancel] using (hf1_int (a - 1) (b - 1)).comp_sub_right 1
    have hright : IntervalIntegrable ((Set.Iio (1 : ℝ))ᶜ.indicator (fun u => f1 (u - 1))) volume a b :=
      ⟨hright_raw.1.indicator measurableSet_Iio.compl, hright_raw.2.indicator measurableSet_Iio.compl⟩
    have hsum := hleft.add hright
    refine hsum.congr fun u _ => ?_
    by_cases hu : u < 1
    · simp [g, hu]
    · simp [g, hu]
  let a0 : ℝ := (j : ℝ) / (H₀ : ℝ)
  let b0 : ℝ := ((j : ℝ) + 1) / (H₀ : ℝ)
  let sh : ℝ := (ℓ : ℝ) / (q : ℝ)
  have hlhs_int : IntervalIntegrable
      ((GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator (fun u => ‖BulkCircle.S Z Z (u + sh)‖ ^ 2))
      volume a0 b0 := by
    have hc : Continuous (fun u : ℝ => ‖BulkCircle.S Z Z (u + sh)‖ ^ 2) :=
      hScont.comp (continuous_id.add continuous_const)
    have hi := hc.intervalIntegrable (μ := volume) a0 b0
    exact ⟨hi.1.indicator hW0, hi.2.indicator hW0⟩
  have hpt : ∀ t ∈ Set.Icc a0 b0,
      (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
        (fun u => ‖BulkCircle.S Z Z (u + sh)‖ ^ 2) t ≤ g (t + sh) := by
    intro t ht
    by_cases htm : t ∈ (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ
    · rw [Set.indicator_of_mem htm]
      have ht0 : 0 ≤ t := le_trans (by dsimp [a0]; positivity) ht.1
      have ht1 : t ≤ 1 := ht.2.trans ((div_le_one hH₀R).mpr (by exact_mod_cast Nat.succ_le_of_lt hj))
      have hsh := shifted_minor_of_mem_compl hq hQ hQZ hℓ ht0 ht1 htm
      dsimp [g, f1, sh] at hsh ⊢
      split_ifs with hlt
      · rw [ite_eq_left hlt] at hsh
        rw [Set.indicator_of_mem hsh]
      · rw [ite_eq_right hlt] at hsh
        rw [Set.indicator_of_mem hsh]
        have hper : BulkCircle.S Z Z (t + (ℓ : ℝ) / (q : ℝ) - 1) =
            BulkCircle.S Z Z (t + (ℓ : ℝ) / (q : ℝ)) := by
          have := bulk_S_periodic Z Z (t + (ℓ : ℝ) / (q : ℝ) - 1)
          simpa only [sub_add_cancel] using this.symm
        rw [hper]
    · rw [Set.indicator_of_notMem htm]; exact hg_nn _
  have hle_j : a0 ≤ b0 := div_le_div_of_nonneg_right (by linarith) hH₀R.le
  have hg_sh_int : IntervalIntegrable (fun t => g (t + sh)) volume a0 b0 := by
    simpa only [add_sub_cancel_right] using (hg_int (a0 + sh) (b0 + sh)).comp_add_right sh
  have hstep1 :
      (∫ t in a0..b0,
        (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
          (fun u => ‖BulkCircle.S Z Z (u + sh)‖ ^ 2) t) ≤
      ∫ u in (a0 + sh)..(b0 + sh), g u := by
    rw [← intervalIntegral.integral_comp_add_right g sh]
    exact intervalIntegral.integral_mono_on hle_j hlhs_int hg_sh_int hpt
  let k₀ : ℕ := ⌊(j : ℝ) + (ℓ : ℝ) * (H₀ : ℝ) / (q : ℝ)⌋₊
  have hk₀_le : (k₀ : ℝ) / (H₀ : ℝ) ≤ a0 + sh := by
    have hfl : (k₀ : ℝ) ≤ (j : ℝ) + (ℓ : ℝ) * (H₀ : ℝ) / (q : ℝ) := Nat.floor_le (by positivity)
    rw [div_le_iff₀ hH₀R]
    dsimp [a0, sh]
    calc
      (k₀ : ℝ) ≤ (j : ℝ) + (ℓ : ℝ) * (H₀ : ℝ) / (q : ℝ) := hfl
      _ = ((j : ℝ) / (H₀ : ℝ) + (ℓ : ℝ) / (q : ℝ)) * (H₀ : ℝ) := by field_simp
  have hk₀_hi : b0 + sh ≤ ((k₀ : ℝ) + 2) / (H₀ : ℝ) := by
    have hlt : (j : ℝ) + (ℓ : ℝ) * (H₀ : ℝ) / (q : ℝ) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hH₀R]
    dsimp [b0, sh]
    have heq : (((j : ℝ) + 1) / (H₀ : ℝ) + (ℓ : ℝ) / (q : ℝ)) * (H₀ : ℝ) =
        ((j : ℝ) + (ℓ : ℝ) * (H₀ : ℝ) / (q : ℝ)) + 1 := by field_simp; ring
    rw [heq]; linarith
  have hk₀_lt : k₀ + 1 < 2 * H₀ := by
    have hℓ_lt : (ℓ : ℝ) / (q : ℝ) < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hℓ)
    have h1 : (j : ℝ) + (ℓ : ℝ) * (H₀ : ℝ) / (q : ℝ) < (2 * H₀ - 1 : ℕ) := by
      have hj1 : (j : ℝ) ≤ (H₀ : ℝ) - 1 := by
        have : j + 1 ≤ H₀ := hj
        have : (j : ℝ) + 1 ≤ (H₀ : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (ℓ : ℝ) * (H₀ : ℝ) / (q : ℝ) < (H₀ : ℝ) := by
        rw [mul_div_right_comm]
        simpa only [one_mul] using mul_lt_mul_of_pos_right hℓ_lt hH₀R
      have hcast : ((2 * H₀ - 1 : ℕ) : ℝ) = 2 * (H₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * H₀)]; push_cast; ring
      rw [hcast]; linarith
    have hk_lt : k₀ < 2 * H₀ - 1 := (Nat.floor_lt (by positivity)).mpr h1
    omega
  have hcell_g (k : ℕ) (hk : k < 2 * H₀) :
      (∫ u in ((k : ℝ) / (H₀ : ℝ))..(((k : ℝ) + 1) / (H₀ : ℝ)), g u) ≤ E := by
    have hle_k : (k : ℝ) / (H₀ : ℝ) ≤ ((k : ℝ) + 1) / (H₀ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hH₀R.le
    by_cases hkH : k < H₀
    · have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc ((k : ℝ) / (H₀ : ℝ)) (((k : ℝ) + 1) / (H₀ : ℝ)) →
          g u = f1 u := by
        have hsing : ∀ᵐ u ∂volume, u ≠ ((k : ℝ) + 1) / (H₀ : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hsing] with u hne hu
        rw [Set.uIoc_of_le hle_k] at hu
        have hlt1 : u < 1 := by
          have hle1 : ((k : ℝ) + 1) / (H₀ : ℝ) ≤ 1 :=
            (div_le_one hH₀R).mpr (by exact_mod_cast Nat.succ_le_of_lt hkH)
          exact lt_of_le_of_ne hu.2 hne |>.trans_le hle1
        simp [g, hlt1]
      rw [intervalIntegral.integral_congr_ae hae]
      exact hcell k hkH
    · have hk_ge : H₀ ≤ k := le_of_not_gt hkH
      have hsub : k - H₀ < H₀ := by omega
      have hae : ∀ u ∈ Set.uIoc ((k : ℝ) / (H₀ : ℝ)) (((k : ℝ) + 1) / (H₀ : ℝ)),
          g u = f1 (u - 1) := by
        intro u hu
        rw [Set.uIoc_of_le hle_k] at hu
        have hge1 : 1 ≤ (k : ℝ) / (H₀ : ℝ) := (one_le_div hH₀R).mpr (by exact_mod_cast hk_ge)
        have hnot : ¬ (u < 1) := not_lt.mpr (hge1.trans hu.1.le)
        simp [g, hnot]
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hae),
        intervalIntegral.integral_comp_sub_right f1 1]
      have hlo_eq : (k : ℝ) / (H₀ : ℝ) - 1 = ((k - H₀ : ℕ) : ℝ) / (H₀ : ℝ) := by
        rw [Nat.cast_sub hk_ge]; field_simp
      have hhi_eq : ((k : ℝ) + 1) / (H₀ : ℝ) - 1 = (((k - H₀ : ℕ) : ℝ) + 1) / (H₀ : ℝ) := by
        rw [Nat.cast_sub hk_ge]; field_simp; ring
      rw [hlo_eq, hhi_eq]
      exact hcell (k - H₀) hsub
  have hstep2 :
      (∫ u in (a0 + sh)..(b0 + sh), g u) ≤
      ∫ u in ((k₀ : ℝ) / (H₀ : ℝ))..(((k₀ : ℝ) + 2) / (H₀ : ℝ)), g u :=
    intervalIntegral.integral_mono_interval hk₀_le (by linarith) hk₀_hi
      (Eventually.of_forall fun u => hg_nn u)
      (hg_int ((k₀ : ℝ) / (H₀ : ℝ)) (((k₀ : ℝ) + 2) / (H₀ : ℝ)))
  have hsplit :
      (∫ u in ((k₀ : ℝ) / (H₀ : ℝ))..(((k₀ : ℝ) + 2) / (H₀ : ℝ)), g u) =
        (∫ u in ((k₀ : ℝ) / (H₀ : ℝ))..(((k₀ : ℝ) + 1) / (H₀ : ℝ)), g u) +
        (∫ u in (((k₀ : ℝ) + 1) / (H₀ : ℝ))..(((k₀ : ℝ) + 2) / (H₀ : ℝ)), g u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int ((k₀ : ℝ) / (H₀ : ℝ)) (((k₀ : ℝ) + 1) / (H₀ : ℝ)))
      (hg_int (((k₀ : ℝ) + 1) / (H₀ : ℝ)) (((k₀ : ℝ) + 2) / (H₀ : ℝ)))).symm
  have hc1 := hcell_g k₀ (by omega)
  have hc2 : (∫ u in (((k₀ : ℝ) + 1) / (H₀ : ℝ))..(((k₀ : ℝ) + 2) / (H₀ : ℝ)), g u) ≤ E := by
    have := hcell_g (k₀ + 1) hk₀_lt
    push_cast at this
    simpa only [show (k₀ : ℝ) + 1 + 1 = (k₀ : ℝ) + 2 by ring] using this
  linarith only [hstep1, hstep2, hsplit, hc1, hc2]

/-- AP-restricted 11/24-scale cell-local minor-arc bound for `apBandSum Z Z q b`. -/
theorem eventually_ap_local_minor11 (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ Z : ℕ in Filter.atTop,
      ∀ (Q₀ q b : ℕ), 1 ≤ q → b < q → q * majCut11 m Z ≤ Q₀ → Q₀ < Z →
      ∀ j < win11 Z,
      (∫ t in ((j : ℝ) / (win11 Z : ℝ))..(((j : ℝ) + 1) / (win11 Z : ℝ)),
        (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
          (fun u => ‖apBandSum Z Z q b u‖ ^ 2) t) ≤
        6 * (Z : ℝ) / (logScale Z : ℝ) ^ (3 * m) := by
  filter_upwards [local_minor11 m hm, eventually_ge_atTop (16 : ℕ)] with Z hloc hZ
  intro Q₀ q b hq hb hQ hQZ j hj
  have hH₀ : 0 < win11 Z := by
    have h1 := (win11_bounds hZ).1
    have h2 : (0 : ℝ) < (Z : ℝ) ^ (11 / 24 : ℝ) / 2 := by positivity
    have h3 : (0 : ℝ) < (win11 Z : ℝ) := lt_of_lt_of_le h2 h1
    exact_mod_cast h3
  have hH₀R : (0 : ℝ) < win11 Z := by exact_mod_cast hH₀
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hW0 : MeasurableSet (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ :=
    (GoldbachEstermann.measurable_block_arcs Q₀ Z).compl
  have hle_j : (j : ℝ) / (win11 Z : ℝ) ≤ ((j : ℝ) + 1) / (win11 Z : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hH₀R.le
  have hlhs_int : IntervalIntegrable
      ((GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator (fun u => ‖apBandSum Z Z q b u‖ ^ 2))
      volume ((j : ℝ) / (win11 Z : ℝ)) (((j : ℝ) + 1) / (win11 Z : ℝ)) := by
    have hi := ((continuous_apBandSum Z Z q b).norm.pow 2).intervalIntegrable (μ := volume)
      ((j : ℝ) / (win11 Z : ℝ)) (((j : ℝ) + 1) / (win11 Z : ℝ))
    exact ⟨hi.1.indicator hW0, hi.2.indicator hW0⟩
  have hScont (ℓ : ℕ) : Continuous (fun u : ℝ => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (q : ℝ))‖ ^ 2) := by
    unfold BulkCircle.S EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase; fun_prop
  have hrhs_term_int (ℓ : ℕ) (_ : ℓ ∈ Finset.range q) : IntervalIntegrable
      ((GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
        (fun u => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (q : ℝ))‖ ^ 2))
      volume ((j : ℝ) / (win11 Z : ℝ)) (((j : ℝ) + 1) / (win11 Z : ℝ)) := by
    have hi := (hScont ℓ).intervalIntegrable (μ := volume)
      ((j : ℝ) / (win11 Z : ℝ)) (((j : ℝ) + 1) / (win11 Z : ℝ))
    exact ⟨hi.1.indicator hW0, hi.2.indicator hW0⟩
  have hrhs_int : IntervalIntegrable
      (fun t => ((q : ℝ))⁻¹ * ∑ ℓ ∈ Finset.range q,
        (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
          (fun u => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (q : ℝ))‖ ^ 2) t)
      volume ((j : ℝ) / (win11 Z : ℝ)) (((j : ℝ) + 1) / (win11 Z : ℝ)) := by
    have hsum : IntervalIntegrable
        (fun t => ∑ ℓ ∈ Finset.range q,
          (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
            (fun u => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (q : ℝ))‖ ^ 2) t)
        volume ((j : ℝ) / (win11 Z : ℝ)) (((j : ℝ) + 1) / (win11 Z : ℝ)) :=
      (IntervalIntegrable.sum (Finset.range q) hrhs_term_int).congr
        (fun t _ => Finset.sum_apply t (Finset.range q) _)
    exact hsum.const_mul ((q : ℝ))⁻¹
  have hpt : ∀ t ∈ Set.Icc ((j : ℝ) / (win11 Z : ℝ)) (((j : ℝ) + 1) / (win11 Z : ℝ)),
      (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator (fun u => ‖apBandSum Z Z q b u‖ ^ 2) t ≤
      ((q : ℝ))⁻¹ * ∑ ℓ ∈ Finset.range q,
        (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
          (fun u => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (q : ℝ))‖ ^ 2) t := by
    intro t _
    by_cases ht : t ∈ (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ
    · simp only [Set.indicator_of_mem ht]
      exact norm_apBandSum_sq_le Z Z q b (by omega) hb t
    · simp [ht]
  have hE_nn : 0 ≤ ((3 * Z : ℕ) : ℝ) / (logScale Z : ℝ) ^ (3 * m) := by positivity
  calc
    (∫ t in ((j : ℝ) / (win11 Z : ℝ))..(((j : ℝ) + 1) / (win11 Z : ℝ)),
        (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator (fun u => ‖apBandSum Z Z q b u‖ ^ 2) t)
        ≤ ∫ t in ((j : ℝ) / (win11 Z : ℝ))..(((j : ℝ) + 1) / (win11 Z : ℝ)),
            ((q : ℝ))⁻¹ * ∑ ℓ ∈ Finset.range q,
              (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
                (fun u => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (q : ℝ))‖ ^ 2) t :=
      intervalIntegral.integral_mono_on hle_j hlhs_int hrhs_int hpt
    _ = ((q : ℝ))⁻¹ * ∑ ℓ ∈ Finset.range q,
          ∫ t in ((j : ℝ) / (win11 Z : ℝ))..(((j : ℝ) + 1) / (win11 Z : ℝ)),
            (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
              (fun u => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (q : ℝ))‖ ^ 2) t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hrhs_term_int]
    _ ≤ ((q : ℝ))⁻¹ * ∑ _ℓ ∈ Finset.range q, (2 * (((3 * Z : ℕ) : ℝ) / (logScale Z : ℝ) ^ (3 * m))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hqR.le)
      exact Finset.sum_le_sum fun ℓ hℓ =>
        shifted_cell_minor_le hH₀ hq hQ hQZ (Finset.mem_range.mp hℓ) hj hE_nn hloc
    _ = 6 * (Z : ℝ) / (logScale Z : ℝ) ^ (3 * m) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp; ring

end Scale1124MinorArc

/-! ### Section 3: AP major-arc floor and singular series -/

section APMajorArcFloor

open scoped ComplexConjugate
open GoldbachBeaumontParameters

/-- Restricted Ramanujan mean for `k ≡ a (mod q)` at rational center `r / d`. -/
noncomputable def apUnitMean (d q a r : ℕ) : ℂ :=
  let M := Nat.lcm d q
  (∑ c ∈ (Finset.range M).filter (fun c => c % q = a ∧ c.Coprime M),
    EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (r : ℝ) / (d : ℝ))) /
    (M.totient : ℂ)

theorem norm_apUnitMean_le_one (d q a r : ℕ) (hd : 0 < d) (hq : 0 < q) :
    ‖apUnitMean d q a r‖ ≤ 1 := by
  let M := Nat.lcm d q
  have hM : 0 < M := Nat.lcm_pos hd hq
  have hφpos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  unfold apUnitMean
  dsimp only
  rw [norm_div, Complex.norm_natCast, div_le_one hφpos]
  have hsub : (Finset.range M).filter (fun c => c % q = a ∧ c.Coprime M) ⊆
      (Finset.range M).filter (fun c => M.Coprime c) := by
    intro c hc
    obtain ⟨hr, _, hcop⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hr, hcop.symm⟩
  calc
    ‖∑ c ∈ (Finset.range M).filter (fun c => c % q = a ∧ c.Coprime M),
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (r : ℝ) / (d : ℝ))‖
        ≤ ∑ c ∈ (Finset.range M).filter (fun c => c % q = a ∧ c.Coprime M),
            ‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (r : ℝ) / (d : ℝ))‖ :=
      norm_sum_le _ _
    _ = (((Finset.range M).filter (fun c => c % q = a ∧ c.Coprime M)).card : ℝ) := by
      simp [BulkCircle.norm_phase]
    _ ≤ (((Finset.range M).filter (fun c => M.Coprime c)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ = (M.totient : ℝ) := by rw [Nat.totient_eq_card_coprime]

theorem apUnitMean_one (q a r : ℕ) (hq : 0 < q) (ha : a < q) (hcop : a.Coprime q) :
    apUnitMean 1 q a r = 1 / (q.totient : ℂ) := by
  unfold apUnitMean
  simp only [Nat.lcm_one_left, Nat.cast_one, div_one]
  have hsing : (Finset.range q).filter (fun c => c % q = a ∧ c.Coprime q) = {a} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hcq, hmod, _⟩
      rwa [Nat.mod_eq_of_lt hcq] at hmod
    · rintro rfl
      exact ⟨ha, Nat.mod_eq_of_lt ha, hcop⟩
  rw [hsing, Finset.sum_singleton]
  have hint : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((a : ℝ) * (r : ℝ)) = 1 := by
    have h1 : (a : ℝ) * (r : ℝ) = (((a * r : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [h1]; exact phase_int ((a * r : ℕ) : ℤ)
  rw [hint]

/-- The `q`-smooth part of `d`: product of prime powers dividing `d` whose prime divides `q`. -/
def qPart (d q : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p => p ∣ q), p ^ d.factorization p

/-- The `q`-coprime part of `d`: product of prime powers dividing `d` whose prime does not divide `q`. -/
def copPart (d q : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p => ¬ p ∣ q), p ^ d.factorization p

theorem qPart_mul_copPart {d : ℕ} (hd : 0 < d) (q : ℕ) :
    qPart d q * copPart d q = d := by
  unfold qPart copPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  have h := Nat.prod_factorization_pow_eq_self hd.ne'
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

theorem qPart_pos (d q : ℕ) : 0 < qPart d q := by
  unfold qPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

theorem copPart_pos (d q : ℕ) : 0 < copPart d q := by
  unfold copPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

theorem copPart_coprime_q (d q : ℕ) : (copPart d q).Coprime q := by
  unfold copPart
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  obtain ⟨hp_mem, hndvd⟩ := Finset.mem_filter.mp hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  exact (hpr.coprime_iff_not_dvd.mpr hndvd).pow_left _

theorem qPart_prime_dvd {d q p : ℕ} (hp : p.Prime) (hpd : p ∣ qPart d q) : p ∣ q := by
  unfold qPart at hpd
  obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hpd
  obtain ⟨hr_mem, hrq⟩ := Finset.mem_filter.mp hr
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hpr' : p ∣ r := hp.dvd_of_dvd_pow hpr
  have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr'
  rwa [heq]

theorem qPart_coprime_copPart (d q : ℕ) : (qPart d q).Coprime (copPart d q) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hpq : p ∣ q := qPart_prime_dvd hp h1
  have hg := Nat.dvd_gcd h2 hpq
  rw [(copPart_coprime_q d q).gcd_eq_one] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

theorem lcm_eq_lcm_qPart_mul_copPart {d q : ℕ} (hd : 0 < d) :
    Nat.lcm d q = Nat.lcm (qPart d q) q * copPart d q := by
  let d₁ := qPart d q
  let d₂ := copPart d q
  have hmul : d₁ * d₂ = d := qPart_mul_copPart hd q
  have hcop : (Nat.lcm d₁ q).Coprime d₂ := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have h1' : p ∣ d₁ ∨ p ∣ q := hp.dvd_mul.mp (h1.trans (Nat.lcm_dvd_mul d₁ q))
    rcases h1' with hd1 | hq1
    · have hg := Nat.dvd_gcd hd1 h2
      rw [(qPart_coprime_copPart d q).gcd_eq_one] at hg
      exact hp.ne_one (Nat.dvd_one.mp hg)
    · have hg := Nat.dvd_gcd h2 hq1
      rw [(copPart_coprime_q d q).gcd_eq_one] at hg
      exact hp.ne_one (Nat.dvd_one.mp hg)
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · have hmul' : d ∣ d₁.lcm q * d₂ := by
        rw [← hmul]
        exact Nat.mul_dvd_mul_right (Nat.dvd_lcm_left d₁ q) d₂
      exact hmul'
    · exact (Nat.dvd_lcm_right d₁ q).trans (dvd_mul_right _ _)
  · apply hcop.mul_dvd_of_dvd_of_dvd
    · apply Nat.lcm_dvd
      · exact (hmul ▸ dvd_mul_right d₁ d₂).trans (Nat.dvd_lcm_left d q)
      · exact Nat.dvd_lcm_right d q
    · exact (hmul ▸ dvd_mul_left d₂ d₁).trans (Nat.dvd_lcm_left d q)

theorem coprime_mod_left_iff (a b : ℕ) : (a % b).Coprime b ↔ a.Coprime b := by
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm a b, Nat.gcd_rec b a]

/-- Splitting a denominator `d₁ * d₂` with `d₁.Coprime d₂` inside `phase`. -/
theorem phase_div_mul_coprime {d₁ d₂ : ℕ} (h1 : 0 < d₁) (h2 : 0 < d₂) (hcop : d₁.Coprime d₂) :
    ∃ u₁ u₂ : ℕ, u₁.Coprime d₁ ∧ u₂.Coprime d₂ ∧
      ∀ c : ℤ, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) / ((d₁ * d₂ : ℕ) : ℝ)) =
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (u₁ : ℝ) / (d₁ : ℝ)) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (u₂ : ℝ) / (d₂ : ℝ)) := by
  have : NeZero d₁ := ⟨h1.ne'⟩
  have : NeZero d₂ := ⟨h2.ne'⟩
  let u₁ : ℕ := ((d₂ : ZMod d₁)⁻¹).val
  let u₂ : ℕ := ((d₁ : ZMod d₂)⁻¹).val
  have hu₁_unit : IsUnit ((d₂ : ZMod d₁)⁻¹) :=
    isUnit_iff_exists_inv.mpr ⟨(d₂ : ZMod d₁),
      by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d₂ d₁).mpr hcop.symm)⟩
  have hu₂_unit : IsUnit ((d₁ : ZMod d₂)⁻¹) :=
    isUnit_iff_exists_inv.mpr ⟨(d₁ : ZMod d₂),
      by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d₁ d₂).mpr hcop)⟩
  have hu₁_cop : u₁.Coprime d₁ := by
    apply (ZMod.isUnit_iff_coprime u₁ d₁).mp
    simpa [u₁, ZMod.natCast_zmod_val] using hu₁_unit
  have hu₂_cop : u₂.Coprime d₂ := by
    apply (ZMod.isUnit_iff_coprime u₂ d₂).mp
    simpa [u₂, ZMod.natCast_zmod_val] using hu₂_unit
  have hd₁_dvd : (d₁ : ℤ) ∣ ((d₂ : ℤ) * (u₁ : ℤ) + (d₁ : ℤ) * (u₂ : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hmul1 : (d₂ : ZMod d₁) * (u₁ : ZMod d₁) = 1 := by
      rw [show (u₁ : ZMod d₁) = (d₂ : ZMod d₁)⁻¹ by simp [u₁, ZMod.natCast_zmod_val]]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d₂ d₁).mpr hcop.symm)
    simp [hmul1]
  have hd₂_dvd : (d₂ : ℤ) ∣ ((d₂ : ℤ) * (u₁ : ℤ) + (d₁ : ℤ) * (u₂ : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hmul2 : (d₁ : ZMod d₂) * (u₂ : ZMod d₂) = 1 := by
      rw [show (u₂ : ZMod d₂) = (d₁ : ZMod d₂)⁻¹ by simp [u₂, ZMod.natCast_zmod_val]]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d₁ d₂).mpr hcop)
    simp [hmul2]
  have hprod_dvd : ((d₁ * d₂ : ℕ) : ℤ) ∣ ((d₂ : ℤ) * (u₁ : ℤ) + (d₁ : ℤ) * (u₂ : ℤ) - 1) := by
    have hcopZ : IsCoprime (d₁ : ℤ) (d₂ : ℤ) := hcop.isCoprime
    simpa only [Nat.cast_mul] using hcopZ.mul_dvd hd₁_dvd hd₂_dvd
  obtain ⟨m, hm⟩ := hprod_dvd
  refine ⟨u₁, u₂, hu₁_cop, hu₂_cop, fun c => ?_⟩
  have hd₁R : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  have hd₂R : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2.ne'
  have hmR : (d₂ : ℝ) * (u₁ : ℝ) + (d₁ : ℝ) * (u₂ : ℝ) - 1 = (d₁ : ℝ) * (d₂ : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have harg : (c : ℝ) * (u₁ : ℝ) / (d₁ : ℝ) + (c : ℝ) * (u₂ : ℝ) / (d₂ : ℝ) =
      (c : ℝ) / ((d₁ * d₂ : ℕ) : ℝ) + ((c * m : ℤ) : ℝ) := by
    push_cast
    field_simp
    linear_combination (c : ℝ) * hmR
  rw [← BulkCircle.phase_add, harg, BulkCircle.phase_add, phase_int (c * m), mul_one]

/-- Exact evaluation of `apUnitMean d q a r` via CRT splitting `d = qPart d q * copPart d q`. -/
theorem apUnitMean_eval {d q a r : ℕ} (hd : 0 < d) (hq : 0 < q)
    (ha : a < q) (hcop_a : a.Coprime q) (hcop_r : r.Coprime d)
    {u₁ u₂ : ℕ} (hu₁_cop : u₁.Coprime (qPart d q)) (hu₂_cop : u₂.Coprime (copPart d q))
    (hsplit : ∀ c : ℤ,
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) / ((qPart d q * copPart d q : ℕ) : ℝ)) =
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (u₁ : ℝ) / (qPart d q : ℝ)) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (u₂ : ℝ) / (copPart d q : ℝ))) :
    apUnitMean d q a r =
      if qPart d q ∣ q then
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
          ((a : ℝ) * (r : ℝ) * (u₁ : ℝ) / (qPart d q : ℝ)) *
        (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram (copPart d q) 1 /
          ((q.totient : ℂ) * ((copPart d q).totient : ℂ)))
      else 0 := by
  let d₁ := qPart d q
  let d₂ := copPart d q
  let L₁ := Nat.lcm d₁ q
  have hd₁_pos : 0 < d₁ := qPart_pos d q
  have hd₂_pos : 0 < d₂ := copPart_pos d q
  have hL₁_pos : 0 < L₁ := Nat.lcm_pos hd₁_pos hq
  have hmul_d : d₁ * d₂ = d := qPart_mul_copPart hd q
  have hM_eq : Nat.lcm d q = L₁ * d₂ := lcm_eq_lcm_qPart_mul_copPart hd
  have hcop_L1_d2 : L₁.Coprime d₂ := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have h1' : p ∣ d₁ ∨ p ∣ q := hp.dvd_mul.mp (h1.trans (Nat.lcm_dvd_mul d₁ q))
    rcases h1' with hd1 | hq1
    · have hg := Nat.dvd_gcd hd1 h2
      rw [(qPart_coprime_copPart d q).gcd_eq_one] at hg
      exact hp.ne_one (Nat.dvd_one.mp hg)
    · have hg := Nat.dvd_gcd h2 hq1
      rw [(copPart_coprime_q d q).gcd_eq_one] at hg
      exact hp.ne_one (Nat.dvd_one.mp hg)
  haveI : NeZero L₁ := ⟨hL₁_pos.ne'⟩
  haveI : NeZero d₂ := ⟨hd₂_pos.ne'⟩
  haveI : NeZero (L₁ * d₂) := ⟨(Nat.mul_pos hL₁_pos hd₂_pos).ne'⟩
  let e : ZMod (L₁ * d₂) ≃+* ZMod L₁ × ZMod d₂ := ZMod.chineseRemainder hcop_L1_d2
  have hq_dvd_L1 : q ∣ L₁ := Nat.dvd_lcm_right d₁ q
  have hd1_dvd_L1 : d₁ ∣ L₁ := Nat.dvd_lcm_left d₁ q
  have hL1_div : q * (L₁ / q) = L₁ := Nat.mul_div_cancel' hq_dvd_L1
  -- Every `a + k * q` is automatically coprime to `L₁` since every prime dividing `L₁` divides `q`.
  have ha_cop_L1 (k : ℕ) : (a + k * q).Coprime L₁ := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hpq : p ∣ q := by
      have h1' : p ∣ d₁ ∨ p ∣ q := hp.dvd_mul.mp (h2.trans (Nat.lcm_dvd_mul d₁ q))
      rcases h1' with hd1 | hq1
      · exact qPart_prime_dvd hp hd1
      · exact hq1
    have hpa : p ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpq k)).mp h1
    have hg := Nat.dvd_gcd hpa hpq
    rw [hcop_a.gcd_eq_one] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  -- Bijection between the filtered residue set mod `L₁ * d₂` and `range (L₁ / q) ×ˢ (range d₂).filter (·.Coprime d₂)`.
  let S_dom := (Finset.range (L₁ * d₂)).filter (fun c => c % q = a ∧ c.Coprime (L₁ * d₂))
  let S_cod := Finset.range (L₁ / q) ×ˢ (Finset.range d₂).filter (fun c₂ => c₂.Coprime d₂)
  have hsum_eq :
      (∑ c ∈ S_dom, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (r : ℝ) / (d : ℝ))) =
        (∑ k ∈ Finset.range (L₁ / q),
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              (((a + k * q : ℕ) : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ))) *
          (∑ c₂ ∈ (Finset.range d₂).filter (fun c₂ => c₂.Coprime d₂),
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              ((c₂ : ℝ) * (r : ℝ) * (u₂ : ℝ) / (d₂ : ℝ))) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun c _ => ((c % L₁) / q, c % d₂)) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨hc_rng, hmod_q, hcop_M⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · have h1 : c % L₁ < L₁ := Nat.mod_lt c hL₁_pos
        exact (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm, hL1_div]; exact h1)
      · exact Finset.mem_range.mpr (Nat.mod_lt c hd₂_pos)
      · exact (coprime_mod_left_iff c d₂).mpr (Nat.coprime_mul_iff_right.mp hcop_M).2
    · intro c hc c' hc' heq
      obtain ⟨hc_rng, hmod_q, _⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc'_rng, hmod_q', _⟩ := Finset.mem_filter.mp hc'
      have h1 : (c % L₁) / q = (c' % L₁) / q := congrArg Prod.fst heq
      have h2 : c % d₂ = c' % d₂ := congrArg Prod.snd heq
      have hmod1 : (c % L₁) % q = a := by rw [Nat.mod_mod_of_dvd c hq_dvd_L1, hmod_q]
      have hmod1' : (c' % L₁) % q = a := by rw [Nat.mod_mod_of_dvd c' hq_dvd_L1, hmod_q']
      have hcL1 : c % L₁ = c' % L₁ := by
        have h3 := Nat.div_add_mod (c % L₁) q
        have h4 := Nat.div_add_mod (c' % L₁) q
        rw [h1, hmod1] at h3
        rw [hmod1'] at h4
        omega
      have he_eq : e (c : ZMod (L₁ * d₂)) = e (c' : ZMod (L₁ * d₂)) := by
        rw [map_natCast, map_natCast]
        apply Prod.ext
        · exact (ZMod.natCast_eq_natCast_iff c c' L₁).mpr hcL1
        · exact (ZMod.natCast_eq_natCast_iff c c' d₂).mpr h2
      have hcast_eq : (c : ZMod (L₁ * d₂)) = (c' : ZMod (L₁ * d₂)) := e.injective he_eq
      have hmod_eq : c % (L₁ * d₂) = c' % (L₁ * d₂) :=
        (ZMod.natCast_eq_natCast_iff c c' (L₁ * d₂)).mp hcast_eq
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hc_rng),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hc'_rng)] at hmod_eq
    · intro p hp
      obtain ⟨hk_rng, hc2_f⟩ := Finset.mem_product.mp hp
      obtain ⟨hc2_rng, hc2_cop⟩ := Finset.mem_filter.mp hc2_f
      have hk_lt : p.1 < L₁ / q := Finset.mem_range.mp hk_rng
      have hc2_lt : p.2 < d₂ := Finset.mem_range.mp hc2_rng
      have hak_lt : a + p.1 * q < L₁ := by
        have h1 : p.1 * q + q ≤ L₁ := by
          have : (p.1 + 1) * q ≤ (L₁ / q) * q := Nat.mul_le_mul_right q hk_lt
          rw [Nat.mul_comm (L₁ / q) q, hL1_div] at this
          linarith
        omega
      let z : ZMod (L₁ * d₂) := e.symm ((a + p.1 * q : ℕ), (p.2 : ℕ))
      let c : ℕ := z.val
      have hc_lt : c < L₁ * d₂ := ZMod.val_lt z
      have hcz : (c : ZMod (L₁ * d₂)) = z := ZMod.natCast_zmod_val z
      have hez : e (c : ZMod (L₁ * d₂)) =
          (((a + p.1 * q : ℕ) : ZMod L₁), ((p.2 : ℕ) : ZMod d₂)) := by
        rw [hcz]; exact e.apply_symm_apply _
      rw [map_natCast] at hez
      have hc_modL1 : c % L₁ = a + p.1 * q := by
        have h1 : (c : ZMod L₁) = ((a + p.1 * q : ℕ) : ZMod L₁) := congrArg Prod.fst hez
        have h2 : c % L₁ = (a + p.1 * q) % L₁ := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
        rwa [Nat.mod_eq_of_lt hak_lt] at h2
      have hc_modd2 : c % d₂ = p.2 := by
        have h1 : (c : ZMod d₂) = ((p.2 : ℕ) : ZMod d₂) := congrArg Prod.snd hez
        have h2 : c % d₂ = p.2 % d₂ := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
        rwa [Nat.mod_eq_of_lt hc2_lt] at h2
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, ?_, ?_⟩, ?_⟩
      · rw [← Nat.mod_mod_of_dvd c hq_dvd_L1, hc_modL1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      · rw [Nat.coprime_mul_iff_right]
        exact ⟨(coprime_mod_left_iff c L₁).mp (hc_modL1.symm ▸ ha_cop_L1 p.1),
               (coprime_mod_left_iff c d₂).mp (hc_modd2.symm ▸ hc2_cop)⟩
      · ext
        · dsimp only
          rw [hc_modL1, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ha, zero_add]
        · exact hc_modd2
    · intro c hc
      obtain ⟨_, hmod_q, _⟩ := Finset.mem_filter.mp hc
      have hphase := hsplit ((c * r : ℕ) : ℤ)
      rw [hmul_d] at hphase
      have hcr : (((c * r : ℕ) : ℤ) : ℝ) / (d : ℝ) = (c : ℝ) * (r : ℝ) / (d : ℝ) := by push_cast; ring
      rw [hcr] at hphase
      rw [hphase]
      have hcL1_eq : a + ((c % L₁) / q) * q = c % L₁ := by
        have h1 : (c % L₁) % q = a := by rw [Nat.mod_mod_of_dvd c hq_dvd_L1, hmod_q]
        have h2 := Nat.div_add_mod (c % L₁) q
        linarith
      congr 1
      · rw [hcL1_eq]
        have hdvd1 : d₁ ∣ (c - c % L₁) := hd1_dvd_L1.trans (Nat.dvd_sub_mod c)
        obtain ⟨t1, ht1⟩ := hdvd1
        have h1 : (((c * r : ℕ) : ℤ) : ℝ) * (u₁ : ℝ) / (d₁ : ℝ) =
            ((c % L₁ : ℕ) : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ) + (((t1 * r * u₁ : ℕ) : ℤ) : ℝ) := by
          have hc_eq : (c : ℝ) = ((c % L₁ : ℕ) : ℝ) + (d₁ : ℝ) * (t1 : ℝ) := by
            have hle : c % L₁ ≤ c := Nat.mod_le c L₁
            have : c = c % L₁ + d₁ * t1 := by omega
            exact_mod_cast this
          have hd₁R : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
          push_cast; rw [hc_eq]; field_simp
        rw [h1, BulkCircle.phase_add, phase_int ((t1 * r * u₁ : ℕ) : ℤ), mul_one]
      · have hdvd2 : d₂ ∣ (c - c % d₂) := Nat.dvd_sub_mod c
        obtain ⟨t2, ht2⟩ := hdvd2
        have h2 : (((c * r : ℕ) : ℤ) : ℝ) * (u₂ : ℝ) / (d₂ : ℝ) =
            ((c % d₂ : ℕ) : ℝ) * (r : ℝ) * (u₂ : ℝ) / (d₂ : ℝ) + (((t2 * r * u₂ : ℕ) : ℤ) : ℝ) := by
          have hc_eq : (c : ℝ) = ((c % d₂ : ℕ) : ℝ) + (d₂ : ℝ) * (t2 : ℝ) := by
            have hle : c % d₂ ≤ c := Nat.mod_le c d₂
            have : c = c % d₂ + d₂ * t2 := by omega
            exact_mod_cast this
          have hd₂R : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂_pos.ne'
          push_cast; rw [hc_eq]; field_simp
        rw [h2, BulkCircle.phase_add, phase_int ((t2 * r * u₂ : ℕ) : ℤ), mul_one]
  -- Second factor is `ram d₂ 1`.
  have hram2 :
      (∑ c₂ ∈ (Finset.range d₂).filter (fun c₂ => c₂.Coprime d₂),
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
          ((c₂ : ℝ) * (r : ℝ) * (u₂ : ℝ) / (d₂ : ℝ))) =
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram d₂ 1 := by
    have hcop_ru2 : (r * u₂).Coprime d₂ :=
      ((Nat.coprime_mul_iff_right.mp (hmul_d ▸ hcop_r)).2).mul_left hu₂_cop
    rw [← EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram_unit d₂ (r * u₂) hcop_ru2]
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram
    apply Finset.sum_congr rfl
    intro c₂ _
    congr 1; push_cast; ring
  unfold apUnitMean
  dsimp only
  rw [hM_eq]
  change (∑ c ∈ S_dom, _) / (((L₁ * d₂).totient : ℕ) : ℂ) = _
  rw [hsum_eq, hram2]
  by_cases hdvd : d₁ ∣ q
  · rw [ite_eq_left hdvd]
    have hL1_eq : L₁ = q := Nat.lcm_eq_right hdvd
    have hdiv1 : L₁ / q = 1 := by rw [hL1_eq, Nat.div_self hq]
    rw [hdiv1, Finset.range_one, Finset.sum_singleton]
    have htot : (L₁ * d₂).totient = q.totient * d₂.totient := by
      rw [Nat.totient_mul hcop_L1_d2, hL1_eq]
    rw [htot]
    push_cast
    simp only [Nat.cast_zero, zero_mul, add_zero]
    ring
  · rw [ite_eq_right hdvd]
    let ω : ℂ := EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      ((q : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ))
    have hfirst_zero :
        (∑ k ∈ Finset.range (L₁ / q),
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
            (((a + k * q : ℕ) : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ))) = 0 := by
      have hterm (k : ℕ) :
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              (((a + k * q : ℕ) : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ)) =
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              ((a : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ)) * ω ^ k := by
        rw [← phase_nat_mul, ← BulkCircle.phase_add]
        congr 1; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hωne : ω ≠ 1 := by
        intro h1
        dsimp [ω, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase] at h1
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
        have harg : (q : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ) = (m : ℝ) := by
          have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
          have hm' : (((2 * Real.pi * ((q : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ)) : ℝ) : ℂ)) =
              (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) := by
            apply mul_right_cancel₀ hI
            calc
              _ = (((2 * Real.pi * ((q : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ)) : ℝ) : ℂ) * Complex.I) := rfl
              _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
              _ = _ := by push_cast; ring
          have hmR := Complex.ofReal_injective hm'
          exact mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) hmR
        have hd₁R : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
        have hmZ : (q : ℤ) * (r : ℤ) * (u₁ : ℤ) = (m : ℤ) * (d₁ : ℤ) := by
          have hR := (div_eq_iff hd₁R).mp harg
          exact_mod_cast hR
        have hdvd_prod : (d₁ : ℤ) ∣ (q : ℤ) * ((r * u₁ : ℕ) : ℤ) :=
          ⟨m, by push_cast; linarith⟩
        have hcop_ru1 : (r * u₁).Coprime d₁ :=
          ((Nat.coprime_mul_iff_right.mp (hmul_d ▸ hcop_r)).1).mul_left hu₁_cop
        have hcop_ru1Z : IsCoprime (d₁ : ℤ) ((r * u₁ : ℕ) : ℤ) := hcop_ru1.symm.isCoprime
        have hdvd_qZ : (d₁ : ℤ) ∣ (q : ℤ) := hcop_ru1Z.dvd_of_dvd_mul_right hdvd_prod
        exact hdvd (Int.ofNat_dvd.mp hdvd_qZ)
      have hωpow : ω ^ (L₁ / q) = 1 := by
        rw [← phase_nat_mul]
        obtain ⟨t, ht⟩ := hd1_dvd_L1
        have harg : ((L₁ / q : ℕ) : ℝ) * ((q : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ)) =
            (((t * r * u₁ : ℕ) : ℤ) : ℝ) := by
          have h1 : ((L₁ / q : ℕ) : ℝ) * (q : ℝ) = (L₁ : ℝ) := by
            have : (L₁ / q) * q = L₁ := by rw [Nat.mul_comm, hL1_div]
            exact_mod_cast this
          have h2 : (L₁ : ℝ) = (d₁ : ℝ) * (t : ℝ) := by exact_mod_cast ht
          have hd₁R : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
          push_cast
          calc
            ((L₁ / q : ℕ) : ℝ) * ((q : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ))
                = (((L₁ / q : ℕ) : ℝ) * (q : ℝ)) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ) := by ring
            _ = (d₁ : ℝ) * (t : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ) := by rw [h1, h2]
            _ = (t : ℝ) * (r : ℝ) * (u₁ : ℝ) := by field_simp
        rw [harg]; exact phase_int ((t * r * u₁ : ℕ) : ℤ)
      rw [geom_sum_eq hωne, hωpow, sub_self, zero_div, mul_zero]
    rw [hfirst_zero, zero_mul, zero_div]

/-- Summing the AP center coefficients over reduced numerators `r` coprime to `d`. -/
theorem sum_ap_centers_eq {d q a b n : ℕ} (hd : 0 < d) (hq : 0 < q)
    (ha : a < q) (hb : b < q) (hcop_a : a.Coprime q) (hcop_b : b.Coprime q)
    (hn : n % q = (a + b) % q) :
    (∑ r ∈ (Finset.range d).filter (fun r => r.Coprime d),
        apUnitMean d q a r * apUnitMean d q b r *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
            (-(n : ℝ) * GoldbachBlockGeometry.center d r)) =
      if qPart d q ∣ q then
        ((qPart d q).totient : ℂ) / ((q.totient : ℂ) ^ 2) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient (copPart d q) n
      else 0 := by
  let d₁ := qPart d q
  let d₂ := copPart d q
  have hd₁_pos : 0 < d₁ := qPart_pos d q
  have hd₂_pos : 0 < d₂ := copPart_pos d q
  have hcop12 : d₁.Coprime d₂ := qPart_coprime_copPart d q
  have hmul_d : d₁ * d₂ = d := qPart_mul_copPart hd q
  obtain ⟨u₁, u₂, hu₁_cop, hu₂_cop, hsplit⟩ := phase_div_mul_coprime hd₁_pos hd₂_pos hcop12
  by_cases hdvd : d₁ ∣ q
  · rw [ite_eq_left hdvd]
    have hterm (r : ℕ) (hr : r ∈ (Finset.range d).filter (fun r => r.Coprime d)) :
        apUnitMean d q a r * apUnitMean d q b r *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              (-(n : ℝ) * GoldbachBlockGeometry.center d r) =
          (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram d₂ 1 /
            ((q.totient : ℂ) * (d₂.totient : ℂ))) ^ 2 *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
            (-(n : ℝ) * ((r : ℝ) * (u₂ : ℝ)) / (d₂ : ℝ)) := by
      have hcop_r : r.Coprime d := (Finset.mem_filter.mp hr).2
      rw [apUnitMean_eval hd hq ha hcop_a hcop_r hu₁_cop hu₂_cop hsplit,
          apUnitMean_eval hd hq hb hcop_b hcop_r hu₁_cop hu₂_cop hsplit,
          ite_eq_left hdvd, ite_eq_left hdvd]
      have hphase_n := hsplit (-((n * r : ℕ) : ℤ))
      rw [hmul_d] at hphase_n
      have hn_arg : (((-((n * r : ℕ) : ℤ) : ℤ) : ℝ) / (d : ℝ)) =
          -(n : ℝ) * GoldbachBlockGeometry.center d r := by
        unfold GoldbachBlockGeometry.center; push_cast; ring
      rw [hn_arg] at hphase_n
      rw [hphase_n]
      have hd1_cancel :
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              ((a : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ)) *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              ((b : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ)) *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              ((((-((n * r : ℕ) : ℤ) : ℤ) : ℝ) * (u₁ : ℝ) / (d₁ : ℝ))) = 1 := by
        rw [← BulkCircle.phase_add, ← BulkCircle.phase_add]
        have hq_dvd_sub : (q : ℤ) ∣ ((a : ℤ) + (b : ℤ) - (n : ℤ)) := by
          have h1 : (n : ℤ) % (q : ℤ) = ((a + b : ℕ) : ℤ) % (q : ℤ) := by exact_mod_cast hn
          have h2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1.symm
          exact Int.dvd_of_emod_eq_zero (by push_cast at h2 ⊢; exact h2)
        have hd1_dvd_sub : (d₁ : ℤ) ∣ ((a : ℤ) + (b : ℤ) - (n : ℤ)) :=
          (Int.ofNat_dvd.mpr hdvd).trans hq_dvd_sub
        obtain ⟨m, hm⟩ := hd1_dvd_sub
        have harg : (a : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ) +
            (b : ℝ) * (r : ℝ) * (u₁ : ℝ) / (d₁ : ℝ) +
            (((-((n * r : ℕ) : ℤ) : ℤ) : ℝ) * (u₁ : ℝ) / (d₁ : ℝ)) =
            ((m * (r : ℤ) * (u₁ : ℤ) : ℤ) : ℝ) := by
          have hmR : (a : ℝ) + (b : ℝ) - (n : ℝ) = (d₁ : ℝ) * (m : ℝ) := by exact_mod_cast hm
          have hd₁R : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
          push_cast
          field_simp
          linear_combination hmR * ((r : ℝ) * (u₁ : ℝ))
        rw [harg]; exact phase_int (m * (r : ℤ) * (u₁ : ℤ))
      have hd2_arg : (((-((n * r : ℕ) : ℤ) : ℤ) : ℝ) * (u₂ : ℝ) / (d₂ : ℝ)) =
          -(n : ℝ) * ((r : ℝ) * (u₂ : ℝ)) / (d₂ : ℝ) := by push_cast; ring
      rw [hd2_arg]
      dsimp only [d₁, d₂] at hd1_cancel ⊢
      calc
        _ = (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram (copPart d q) 1 /
              ((q.totient : ℂ) * ((copPart d q).totient : ℂ))) ^ 2 *
            (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                ((a : ℝ) * (r : ℝ) * (u₁ : ℝ) / (qPart d q : ℝ)) *
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                ((b : ℝ) * (r : ℝ) * (u₁ : ℝ) / (qPart d q : ℝ)) *
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                ((((-((n * r : ℕ) : ℤ) : ℤ) : ℝ) * (u₁ : ℝ) / (qPart d q : ℝ)))) *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              (-(n : ℝ) * ((r : ℝ) * (u₂ : ℝ)) / (copPart d q : ℝ)) := by ring
        _ = _ := by rw [hd1_cancel, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    -- Reindex `r ∈ (range (d₁ * d₂)).filter (·.Coprime (d₁ * d₂))` via `r ↦ (r % d₁, (r * u₂) % d₂)`.
    have : NeZero d₁ := ⟨hd₁_pos.ne'⟩
    have : NeZero d₂ := ⟨hd₂_pos.ne'⟩
    have : NeZero (d₁ * d₂) := ⟨(Nat.mul_pos hd₁_pos hd₂_pos).ne'⟩
    let e : ZMod (d₁ * d₂) ≃+* ZMod d₁ × ZMod d₂ := ZMod.chineseRemainder hcop12
    have hsum_r :
        (∑ r ∈ (Finset.range d).filter (fun r => r.Coprime d),
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              (-(n : ℝ) * ((r : ℝ) * (u₂ : ℝ)) / (d₂ : ℝ))) =
          (d₁.totient : ℂ) * conj (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram d₂ n) := by
      have hconj_ram :
          conj (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram d₂ n) =
            ∑ r₂ ∈ (Finset.range d₂).filter (fun r₂ => r₂.Coprime d₂),
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                (-(n : ℝ) * (r₂ : ℝ) / (d₂ : ℝ)) := by
        unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.ram
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro r₂ _
        unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      have hcard1 : ((Finset.range d₁).filter (fun r₁ => r₁.Coprime d₁)).card = d₁.totient := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext k; simp [Nat.coprime_comm]
      rw [hconj_ram, ← hcard1]
      have hprod_sum :
          (((Finset.range d₁).filter (fun r₁ => r₁.Coprime d₁)).card : ℂ) *
              (∑ r₂ ∈ (Finset.range d₂).filter (fun r₂ => r₂.Coprime d₂),
                EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                  (-(n : ℝ) * (r₂ : ℝ) / (d₂ : ℝ))) =
            ∑ p ∈ ((Finset.range d₁).filter (fun r₁ => r₁.Coprime d₁)) ×ˢ
                ((Finset.range d₂).filter (fun r₂ => r₂.Coprime d₂)),
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                (-(n : ℝ) * (p.2 : ℝ) / (d₂ : ℝ)) := by
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hprod_sum, ← hmul_d]
      refine Finset.sum_bij (fun r _ => (r % d₁, (r * u₂) % d₂)) ?_ ?_ ?_ ?_
      · intro r hr
        have hcop_r := (Finset.mem_filter.mp hr).2
        have hcop1 := (Nat.coprime_mul_iff_right.mp hcop_r).1
        have hcop2 := (Nat.coprime_mul_iff_right.mp hcop_r).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hd₁_pos),
             (coprime_mod_left_iff r d₁).mpr hcop1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt (r * u₂) hd₂_pos),
             (coprime_mod_left_iff (r * u₂) d₂).mpr (hcop2.mul_left hu₂_cop)⟩⟩
      · intro r hr r' hr' heq
        have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hr'_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr').1
        have h1 : r % d₁ = r' % d₁ := congrArg Prod.fst heq
        have h2 : (r * u₂) % d₂ = (r' * u₂) % d₂ := congrArg Prod.snd heq
        have h2z : ((r : ZMod d₂) * (u₂ : ZMod d₂)) = ((r' : ZMod d₂) * (u₂ : ZMod d₂)) := by
          have := (ZMod.natCast_eq_natCast_iff (r * u₂) (r' * u₂) d₂).mpr h2
          simpa [Nat.cast_mul] using this
        have hu2_unit : IsUnit (u₂ : ZMod d₂) := (ZMod.isUnit_iff_coprime u₂ d₂).mpr hu₂_cop
        have h2z' : (r : ZMod d₂) = (r' : ZMod d₂) := hu2_unit.mul_right_cancel h2z
        have he_eq : e (r : ZMod (d₁ * d₂)) = e (r' : ZMod (d₁ * d₂)) := by
          rw [map_natCast, map_natCast]
          apply Prod.ext
          · exact (ZMod.natCast_eq_natCast_iff r r' d₁).mpr h1
          · exact h2z'
        have hmod_eq : r % (d₁ * d₂) = r' % (d₁ * d₂) :=
          (ZMod.natCast_eq_natCast_iff r r' (d₁ * d₂)).mp (e.injective he_eq)
        rwa [Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hr'_lt] at hmod_eq
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨hp1_rng, hp1_cop⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2_rng, hp2_cop⟩ := Finset.mem_filter.mp hp2
        let u2inv : ZMod d₂ := (u₂ : ZMod d₂)⁻¹
        have hu2_unit : IsUnit (u₂ : ZMod d₂) := (ZMod.isUnit_iff_coprime u₂ d₂).mpr hu₂_cop
        have hu2inv_unit : IsUnit u2inv :=
          isUnit_iff_exists_inv.mpr ⟨(u₂ : ZMod d₂),
            by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu2_unit⟩
        let z : ZMod (d₁ * d₂) := e.symm ((p.1 : ZMod d₁), (p.2 : ZMod d₂) * u2inv)
        let r : ℕ := z.val
        have hr_lt : r < d₁ * d₂ := ZMod.val_lt z
        have hrz : (r : ZMod (d₁ * d₂)) = z := ZMod.natCast_zmod_val z
        have hez : e (r : ZMod (d₁ * d₂)) = ((p.1 : ZMod d₁), (p.2 : ZMod d₂) * u2inv) := by
          rw [hrz]; exact e.apply_symm_apply _
        rw [map_natCast] at hez
        have hr1 : (r : ZMod d₁) = (p.1 : ZMod d₁) := congrArg Prod.fst hez
        have hr2 : (r : ZMod d₂) = (p.2 : ZMod d₂) * u2inv := congrArg Prod.snd hez
        have hrmod1 : r % d₁ = p.1 := by
          have h1 : r % d₁ = p.1 % d₁ := (ZMod.natCast_eq_natCast_iff r p.1 d₁).mp hr1
          rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hp1_rng)] at h1
        have hrmod2 : (r * u₂) % d₂ = p.2 := by
          have h1 : ((r * u₂ : ℕ) : ZMod d₂) = (p.2 : ZMod d₂) := by
            rw [Nat.cast_mul, hr2, mul_assoc]
            have hinv : u2inv * (u₂ : ZMod d₂) = 1 := by
              rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu2_unit
            rw [hinv, mul_one]
          have h2 : (r * u₂) % d₂ = p.2 % d₂ := (ZMod.natCast_eq_natCast_iff (r * u₂) p.2 d₂).mp h1
          rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hp2_rng)] at h2
        have hr_cop1 : r.Coprime d₁ := (coprime_mod_left_iff r d₁).mp (hrmod1.symm ▸ hp1_cop)
        have hr_cop2 : r.Coprime d₂ := by
          apply (ZMod.isUnit_iff_coprime r d₂).mp
          rw [hr2]
          exact ((ZMod.isUnit_iff_coprime p.2 d₂).mpr hp2_cop).mul hu2inv_unit
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt,
          Nat.coprime_mul_iff_right.mpr ⟨hr_cop1, hr_cop2⟩⟩, Prod.ext hrmod1 hrmod2⟩
      · intro r _
        have hdvd2 : d₂ ∣ (r * u₂ - (r * u₂) % d₂) := Nat.dvd_sub_mod (r * u₂)
        obtain ⟨t2, ht2⟩ := hdvd2
        have harg : -(n : ℝ) * ((r : ℝ) * (u₂ : ℝ)) / (d₂ : ℝ) =
            -(n : ℝ) * (((r * u₂) % d₂ : ℕ) : ℝ) / (d₂ : ℝ) + (((-((n * t2 : ℕ) : ℤ) : ℤ) : ℝ)) := by
          have hru : (r : ℝ) * (u₂ : ℝ) = (((r * u₂) % d₂ : ℕ) : ℝ) + (d₂ : ℝ) * (t2 : ℝ) := by
            have hle : (r * u₂) % d₂ ≤ r * u₂ := Nat.mod_le _ _
            have : r * u₂ = (r * u₂) % d₂ + d₂ * t2 := by omega
            exact_mod_cast this
          have hd₂R : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂_pos.ne'
          push_cast; rw [hru]; field_simp; ring
        rw [harg, BulkCircle.phase_add, phase_int (-((n * t2 : ℕ) : ℤ)), mul_one]
    rw [hsum_r]
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient
    ring
  · rw [ite_eq_right hdvd]
    apply Finset.sum_eq_zero
    intro r hr
    have hcop_r : r.Coprime d := (Finset.mem_filter.mp hr).2
    rw [apUnitMean_eval hd hq ha hcop_a hcop_r hu₁_cop hu₂_cop hsplit, ite_eq_right hdvd,
      zero_mul, zero_mul]

/-- Coprime-restricted version of `GoldbachMajorArc.arithmetic_floor`: summing over
    `d₂ ∈ Icc 1 Q` coprime to `q` retains at least `W 1 / 3` for even `n`. -/
theorem arithmetic_floor_coprime {Q n q : ℕ} (hn : Even n) (W : ℕ → ℝ)
    (hnonneg : ∀ k, 0 ≤ W k) (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (hcut : ∀ k, Q < k → W k = 0) :
    W 1 / 3 ≤ ∑ d₂ ∈ (Finset.Icc 1 Q).filter (fun d₂ => d₂.Coprime q),
      (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re * W d₂ := by
  classical
  have hnot_sq (d₂ : ℕ) (hd₂ : 0 < d₂) (hs : ¬ Squarefree d₂) :
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n = 0 := by
    induction d₂ using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => exact (hs squarefree_one).elim
    | prime_pow p k hp hk =>
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => exact (hs (by simpa using hp.squarefree)).elim
        | succ j => exact EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient_higher_power hp j n
    | coprime a b ha hb hab ia ib =>
      rw [EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient_mul (by omega) (by omega) hab]
      by_cases h : Squarefree a
      · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h, h'⟩)), mul_zero]
      · rw [ia (by omega) h, zero_mul]
  have hprod_coeff (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient (∏ p ∈ s, p) n =
        ((∏ p ∈ s, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient p n : ℝ) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp [EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient_one]
    | @insert p s hp ih =>
      have hpr := hs p (Finset.mem_insert_self _ _)
      have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
      have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
        (Nat.coprime_primes hpr (hs' r hr)).mpr fun he => hp (he ▸ hr)
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient_mul hpr.pos
          (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient_prime hpr, ih hs', Complex.ofReal_mul]
  let P := (Finset.range (Q + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hreindex :
      (∑ d₂ ∈ (Finset.Icc 1 Q).filter (fun d₂ => d₂.Coprime q),
          (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re * W d₂) =
        ∑ t ∈ P.powerset,
          (∏ p ∈ t, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient p n) * W (∏ p ∈ t, p) := by
    have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime ∧ ¬ p ∣ q :=
      fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
    symm
    apply Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
    · intro t ht hnz
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Finset.prod_pos fun p hp => (hprime ht p hp).1.pos,
         le_of_not_gt fun h => hnz (by rw [hcut _ h, mul_zero])⟩, ?_⟩
      rw [Nat.coprime_prod_left_iff]
      intro p hp
      exact (hprime ht p hp).1.coprime_iff_not_dvd.mpr (hprime ht p hp).2
    · intro s hs _ t ht _ he
      exact (Nat.primeFactors_prod (fun p hp => (hprime hs p hp).1)).symm.trans
        ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (fun p hp => (hprime ht p hp).1)))
    · intro d₂ hd₂ hnz
      obtain ⟨hd2_icc, hd2_cop⟩ := Finset.mem_filter.mp hd₂
      obtain ⟨hd2_1, hd2_Q⟩ := Finset.mem_Icc.mp hd2_icc
      have hsq : Squarefree d₂ := by
        by_contra hh
        exact hnz (by rw [hnot_sq d₂ hd2_1 hh]; simp)
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      have hsub : d₂.primeFactors ∈ P.powerset := by
        apply Finset.mem_powerset.mpr
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hndvd : ¬ p ∣ q := by
          intro hq1
          have hg := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hq1
          rw [hd2_cop.gcd_eq_one] at hg
          exact hpr.ne_one (Nat.dvd_one.mp hg)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hd2_Q)), hpr, hndvd⟩
      have hc := hprod_coeff d₂.primeFactors (fun p hp => (hprime hsub p hp).1)
      rw [hprod] at hc
      exact ⟨d₂.primeFactors, hsub, fun hh => hnz (by rw [hprod] at hh; simpa only [hc, Complex.ofReal_re] using hh), hprod⟩
    · intro t ht _
      rw [hprod_coeff t (fun p hp => (hprime ht p hp).1), Complex.ofReal_re]
  -- Signed powerset floor identical to GoldbachMajorArc.arithmetic_floor
  have hfloor (B G : Finset ℕ) (hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
      (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n) :
      ∀ d : ℕ, 0 < d →
        W d / 3 ≤ ∑ t ∈ (G ∪ B).powerset,
          (∏ p ∈ t, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient p n) *
            W (d * ∏ p ∈ t, p) := by
    induction G using Finset.induction_on with
    | empty =>
      intro d hd
      rw [Finset.empty_union]
      apply (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.negative_factors_lower
        (fun p hp => (hB p hp).1) W hnonneg hmono hd).trans
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro t ht
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      simp [EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient,
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.badFactor,
        (hB p (Finset.mem_powerset.mp ht hp)).2]
    | @insert p G hp ih =>
      intro d hd
      have hp' := hG p (Finset.mem_insert_self _ _)
      have hG' : ∀ r ∈ G, r.Prime ∧ r ∣ n := fun r hr => hG _ (Finset.mem_insert_of_mem hr)
      have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
      have hpGB : p ∉ G ∪ B := by simp [hp, hpB]
      have hsign : 0 ≤ EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient p n := by
        have h : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
        simp [EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient, hp'.2, le_of_lt h]
      rw [Finset.insert_union, Finset.sum_powerset_insert hpGB]
      have hsecond : 0 ≤ ∑ t ∈ (G ∪ B).powerset,
          (∏ r ∈ insert p t, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient r n) *
            W (d * ∏ r ∈ insert p t, r) := by
        calc
          0 ≤ EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient p n *
                (∑ t ∈ (G ∪ B).powerset,
                  (∏ r ∈ t, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient r n) *
                    W (d * p * ∏ r ∈ t, r)) :=
              mul_nonneg hsign ((div_nonneg (hnonneg _) (by norm_num)).trans
                (ih hG' (d * p) (Nat.mul_pos hd hp'.1.pos)))
          _ = _ := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro t ht
              have hpt : p ∉ t := fun h => hpGB (Finset.mem_powerset.mp ht h)
              rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ← mul_assoc d,
                mul_assoc (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.localCoefficient p n)]
      linarith [ih hG' d hd]
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬ p ∣ n)
  have hGB : G ∪ B = P := by ext p; simp [G, B]; tauto
  have hB (p : ℕ) (hp : p ∈ B) : (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    have hp' := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hp'.1).2.1
    have hne : p ≠ 2 := fun e => hp'.2 (e ▸ even_iff_two_dvd.mp hn)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ∣ n :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩
  rw [hreindex, ← hGB]
  simpa only [one_mul] using hfloor B G hB hG 1 zero_lt_one

/-- Lower bound for the AP anchored major-arc model using `GoldbachEstermannKernel.twisted`. -/
theorem ap_anchoredModel_floor {Z Q₀ q a b n m : ℕ}
    (hZ : 0 < Z) (hq : 1 ≤ q) (hqQ : q ≤ Q₀) (hdis : 2 * Q₀ ≤ Z) (hm : m ≤ Z)
    (heven : Even n) (ha : a < q) (hb : b < q) (hcop_a : a.Coprime q) (hcop_b : b.Coprime q)
    (hn : n % q = (a + b) % q) :
    ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((Z : ℝ) / 72 - 4 * Real.sqrt Q₀ * ((Z : ℝ) - m)) ≤
      (∑ d ∈ Finset.Icc 1 Q₀,
        (∑ r ∈ (Finset.range d).filter (fun r => r.Coprime d),
          apUnitMean d q a r * apUnitMean d q b r *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              (-(n : ℝ) * GoldbachBlockGeometry.center d r)) *
        ∫ β in -(GoldbachBlockGeometry.width Q₀ Z d)..GoldbachBlockGeometry.width Q₀ Z d,
          GoldbachEstermannKernel.twisted Z m β).re := by
  have hZr : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hQ₀ : 1 ≤ Q₀ := hq.trans hqQ
  have hQ₀r : (1 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀
  have hφq_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hc_tw : Continuous (GoldbachEstermannKernel.twisted Z m) := by
    unfold GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  have hw_eq (d : ℕ) : GoldbachBlockGeometry.width Q₀ Z d =
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ d := rfl
  have hwr (d : ℕ) : 0 ≤ EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ d := by
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth; positivity
  -- Evaluate the real part of the sum via `sum_ap_centers_eq`.
  let Iint (d : ℕ) : ℝ :=
    ∫ β in -(EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ d)..
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ d,
      (GoldbachEstermannKernel.twisted Z m β).re
  have hre_eq :
      (∑ d ∈ Finset.Icc 1 Q₀,
        (∑ r ∈ (Finset.range d).filter (fun r => r.Coprime d),
          apUnitMean d q a r * apUnitMean d q b r *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
              (-(n : ℝ) * GoldbachBlockGeometry.center d r)) *
        ∫ β in -(GoldbachBlockGeometry.width Q₀ Z d)..GoldbachBlockGeometry.width Q₀ Z d,
          GoldbachEstermannKernel.twisted Z m β).re =
      (1 / (q.totient : ℝ) ^ 2) *
        ∑ d ∈ (Finset.Icc 1 Q₀).filter (fun d => qPart d q ∣ q),
          ((qPart d q).totient : ℝ) *
            (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient (copPart d q) n).re * Iint d := by
    rw [Complex.re_sum, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [sum_ap_centers_eq hd1 (by omega) ha hb hcop_a hcop_b hn]
    by_cases hdvd : qPart d q ∣ q
    · rw [ite_eq_left hdvd, ite_eq_left hdvd]
      have him0 := EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient_im_zero n (copPart_pos d q)
      have hint_re : (∫ β in -(GoldbachBlockGeometry.width Q₀ Z d)..GoldbachBlockGeometry.width Q₀ Z d,
          GoldbachEstermannKernel.twisted Z m β).re = Iint d :=
        (intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (hc_tw.intervalIntegrable _ _)).symm
      rw [Complex.mul_re, hint_re]
      have hcoeff_im : (((qPart d q).totient : ℂ) / ((q.totient : ℂ) ^ 2) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient (copPart d q) n).im = 0 := by
        have h1 : (((qPart d q).totient : ℂ) / ((q.totient : ℂ) ^ 2)) =
            ((((qPart d q).totient : ℝ) / ((q.totient : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him0, mul_zero, zero_mul, add_zero]
      have hcoeff_re : (((qPart d q).totient : ℂ) / ((q.totient : ℂ) ^ 2) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient (copPart d q) n).re =
          ((qPart d q).totient : ℝ) / ((q.totient : ℝ) ^ 2) *
            (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient (copPart d q) n).re := by
        have h1 : (((qPart d q).totient : ℂ) / ((q.totient : ℂ) ^ 2)) =
            ((((qPart d q).totient : ℝ) / ((q.totient : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hcoeff_im, hcoeff_re, zero_mul, sub_zero]; ring
    · rw [ite_eq_right hdvd, ite_eq_right hdvd, zero_mul, Complex.zero_re]
  rw [hre_eq]
  -- Bijection `(d₁, d₂) ↦ d₁ * d₂` between pairs with `d₁ ∣ q, d₂ ⊥ q, d₁ * d₂ ≤ Q₀` and filtered `d ∈ Icc 1 Q₀`.
  let P_pairs := ((Finset.Icc 1 Q₀).filter (fun d₂ => d₂.Coprime q)).sigma
    (fun d₂ => q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀))
  have hbij (f : ℕ → ℕ → ℝ) :
      (∑ d ∈ (Finset.Icc 1 Q₀).filter (fun d => qPart d q ∣ q), f (qPart d q) (copPart d q)) =
        ∑ d₂ ∈ (Finset.Icc 1 Q₀).filter (fun d₂ => d₂.Coprime q),
          ∑ d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀), f d₁ d₂ := by
    rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => f p.2 p.1)]
    refine Finset.sum_bij (fun d _ => ⟨copPart d q, qPart d q⟩) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd_icc, hdvd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hd_icc
      have hmul := qPart_mul_copPart hd1 q
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨copPart_pos d q, ?_⟩,
          copPart_coprime_q d q⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, by rw [hmul]; exact hdQ⟩⟩
      exact (Nat.le_mul_of_pos_left _ (qPart_pos d q)).trans (hmul.le.trans hdQ)
    · intro d hd d' hd' heq
      have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hd1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1).1
      have h2 : copPart d q = copPart d' q := congrArg Sigma.fst heq
      have h1 : qPart d q = qPart d' q := by
        have := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
        exact this
      rw [← qPart_mul_copPart hd1 q, ← qPart_mul_copPart hd1' q, h1, h2]
    · intro p hp
      obtain ⟨hp2, hp1⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hd2_icc, hd2_cop⟩ := Finset.mem_filter.mp hp2
      obtain ⟨hd2_1, _⟩ := Finset.mem_Icc.mp hd2_icc
      obtain ⟨hd1_div, hprod_le⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hd1_dvd, _⟩ := Nat.mem_divisors.mp hd1_div
      have hd1_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hd1_dvd (by omega)
      let d := p.2 * p.1
      have hd_pos : 0 < d := Nat.mul_pos hd1_pos hd2_1
      have hcop_12 : p.2.Coprime p.1 := by
        apply Nat.coprime_of_dvd
        intro r hr hr1 hr2
        have hg := Nat.dvd_gcd hr2 (hr1.trans hd1_dvd)
        rw [hd2_cop.gcd_eq_one] at hg
        exact hr.ne_one (Nat.dvd_one.mp hg)
      have hd2_ne : p.1 ≠ 0 := by omega
      have hqP : qPart d q = p.2 := by
        have hpf : d.primeFactors = p.2.primeFactors ∪ p.1.primeFactors :=
          Nat.primeFactors_mul hd1_pos.ne' hd2_ne
        unfold qPart
        rw [hpf]
        have hfilt : (p.2.primeFactors ∪ p.1.primeFactors).filter (fun r => r ∣ q) = p.2.primeFactors := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors]
          constructor
          · rintro ⟨⟨hr, hr2, _⟩ | ⟨hr, hr1, _⟩, hrq⟩
            · exact ⟨hr, hr2, hd1_pos.ne'⟩
            · have hg := Nat.dvd_gcd hr1 hrq
              rw [hd2_cop.gcd_eq_one] at hg
              exact False.elim (hr.ne_one (Nat.dvd_one.mp hg))
          · rintro ⟨hr, hr2, _⟩
            exact ⟨Or.inl ⟨hr, hr2, hd1_pos.ne'⟩, hr2.trans hd1_dvd⟩
        rw [hfilt]
        have hfac (r : ℕ) (hr : r ∈ p.2.primeFactors) : d.factorization r = p.2.factorization r := by
          rw [Nat.factorization_mul hd1_pos.ne' hd2_ne, Finsupp.add_apply]
          have h0 : p.1.factorization r = 0 := by
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hr1
            have hpr := Nat.prime_of_mem_primeFactors hr
            have hg := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hr1
            rw [hcop_12.gcd_eq_one] at hg
            exact hpr.ne_one (Nat.dvd_one.mp hg)
          rw [h0, add_zero]
        rw [Finset.prod_congr rfl (fun r hr => by rw [hfac r hr])]
        have h := Nat.prod_factorization_pow_eq_self hd1_pos.ne'
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact h
      have hcopP : copPart d q = p.1 := by
        have h := qPart_mul_copPart hd_pos q
        rw [hqP] at h
        exact Nat.eq_of_mul_eq_mul_left hd1_pos h
      refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hprod_le⟩, hqP.symm ▸ hd1_dvd⟩, ?_⟩
      exact Sigma.ext hcopP (heq_of_eq hqP)
    · intro _ _; rfl
  -- Define antitone nonnegative weight `W d₂` using `kernelMass`.
  let W (d₂ : ℕ) : ℝ :=
    ∑ d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀),
      (d₁.totient : ℝ) * EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass Z
        (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂))
  have hKM_nn (d : ℕ) : 0 ≤ EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass Z
      (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ d) := by
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass
    exact intervalIntegral.integral_nonneg (by linarith [hwr d]) fun _ _ => sq_nonneg _
  have hW_nn (k : ℕ) : 0 ≤ W k :=
    Finset.sum_nonneg fun d₁ _ => mul_nonneg (Nat.cast_nonneg _) (hKM_nn _)
  have hW_cut (k : ℕ) (hk : Q₀ < k) : W k = 0 := by
    dsimp [W]
    apply Finset.sum_eq_zero
    intro d₁ hd₁
    obtain ⟨hd1_div, hle⟩ := Finset.mem_filter.mp hd₁
    have hd1_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd1_div).1 (by omega)
    have : k ≤ d₁ * k := Nat.le_mul_of_pos_left k hd1_pos
    omega
  have hW_mono (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) : W j ≤ W i := by
    dsimp [W]
    have hsub : q.divisors.filter (fun d₁ => d₁ * j ≤ Q₀) ⊆
        q.divisors.filter (fun d₁ => d₁ * i ≤ Q₀) := by
      intro d₁ hd₁
      obtain ⟨hd1_div, hle⟩ := Finset.mem_filter.mp hd₁
      exact Finset.mem_filter.mpr ⟨hd1_div, (Nat.mul_le_mul_left d₁ hij).trans hle⟩
    refine (Finset.sum_le_sum fun d₁ hd₁ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (hKM_nn _))
    have hd1_pos : 0 < d₁ :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1 (by omega)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass_mono (hwr _)
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (mul_pos (by exact_mod_cast Nat.mul_pos hd1_pos hi) hZr)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left d₁ hij) hZr.le
  have hW1 : (q : ℝ) * ((Z : ℝ) / 24) ≤ W 1 := by
    dsimp [W]
    have hfilt1 : q.divisors.filter (fun d₁ => d₁ * 1 ≤ Q₀) = q.divisors := by
      ext d₁
      simp only [Finset.mem_filter, mul_one, and_iff_left_iff_imp]
      intro hd₁
      exact (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd₁).1).trans hqQ
    rw [hfilt1]
    have hsum_phi : (∑ d₁ ∈ q.divisors, (d₁.totient : ℝ)) = (q : ℝ) := by
      exact_mod_cast Nat.sum_totient q
    rw [← hsum_phi, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d₁ hd₁
    have hd₁_le : d₁ ≤ Q₀ := (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd₁).1).trans hqQ
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd₁).1 (by omega)
    have hbw : 1 / (6 * (Z : ℝ)) ≤
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * 1) := by
      unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth
      rw [mul_one, div_le_div_iff₀ (by positivity) (mul_pos (by exact_mod_cast hd₁_pos) hZr)]
      have hd₁R : (d₁ : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hd₁_le
      nlinarith only [hd₁R, hZr]
    exact mul_le_mul_of_nonneg_left
      (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass_floor hZ hbw) (Nat.cast_nonneg _)
  have hpos_floor : (q : ℝ) * ((Z : ℝ) / 72) ≤
      ∑ d₂ ∈ (Finset.Icc 1 Q₀).filter (fun d₂ => d₂.Coprime q),
        (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re * W d₂ := by
    have h1 := arithmetic_floor_coprime (Q := Q₀) (q := q) heven W hW_nn hW_mono hW_cut
    linarith only [h1, hW1]
  -- Compare `W d₂` with the twisted integral `Iint (d₁ * d₂)` via `GoldbachEstermannKernel.loss_on_interval`.
  have hmain_eq :
      (∑ d ∈ (Finset.Icc 1 Q₀).filter (fun d => qPart d q ∣ q),
        ((qPart d q).totient : ℝ) *
          (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient (copPart d q) n).re * Iint d) =
      ∑ d₂ ∈ (Finset.Icc 1 Q₀).filter (fun d₂ => d₂.Coprime q),
        ∑ d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀),
          (d₁.totient : ℝ) *
            (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re * Iint (d₁ * d₂) := by
    have h := hbij (fun d₁ d₂ => (d₁.totient : ℝ) *
      (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re * Iint (d₁ * d₂))
    rw [← h]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    rw [qPart_mul_copPart hd1 q]
  have hW_sum_eq :
      (∑ d₂ ∈ (Finset.Icc 1 Q₀).filter (fun d₂ => d₂.Coprime q),
        (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re * W d₂) =
      ∑ d₂ ∈ (Finset.Icc 1 Q₀).filter (fun d₂ => d₂.Coprime q),
        ∑ d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀),
          (d₁.totient : ℝ) *
            (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass Z
              (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂)) := by
    apply Finset.sum_congr rfl
    intro d₂ _
    dsimp [W]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d₁ _; ring
  have hdiff :
      (∑ d₂ ∈ (Finset.Icc 1 Q₀).filter (fun d₂ => d₂.Coprime q),
        (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re * W d₂) -
      (∑ d ∈ (Finset.Icc 1 Q₀).filter (fun d => qPart d q ∣ q),
        ((qPart d q).totient : ℝ) *
          (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient (copPart d q) n).re * Iint d) ≤
      (q : ℝ) * (4 * Real.sqrt Q₀ * ((Z : ℝ) - m)) := by
    rw [hmain_eq, hW_sum_eq, ← Finset.sum_sub_distrib]
    have hZm_nn : 0 ≤ (Z : ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hm)
    have hinner (d₂ : ℕ) (hd₂ : d₂ ∈ (Finset.Icc 1 Q₀).filter (fun d₂ => d₂.Coprime q)) :
        (∑ d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀),
            (d₁.totient : ℝ) *
              (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re *
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass Z
                (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂))) -
          (∑ d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀),
            (d₁.totient : ℝ) *
              (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re * Iint (d₁ * d₂)) ≤
          (q : ℝ) * (‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n‖ * ((Z : ℝ) - m)) := by
      rw [← Finset.sum_sub_distrib]
      have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
      have hterm (d₁ : ℕ) (hd₁ : d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀)) :
          (d₁.totient : ℝ) * (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re *
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass Z
                (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂)) -
            (d₁.totient : ℝ) * (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re *
              Iint (d₁ * d₂) ≤
            (d₁.totient : ℝ) * (‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n‖ * ((Z : ℝ) - m)) := by
        have hd1_pos : 0 < d₁ :=
          Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1 (by omega)
        have hle_half : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂) ≤ 1 / 2 := by
          unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth
          have h1 : (1 : ℝ) ≤ ((d₁ * d₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1_pos hd2_pos
          have hdis' : 2 * (Q₀ : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hdis
          rw [div_le_iff₀ (mul_pos (by linarith) hZr)]
          nlinarith only [h1, hdis', hZr]
        obtain ⟨hloss_nn, hloss_le⟩ := GoldbachEstermannKernel.loss_on_interval Z m hm
          (neg_le_neg hle_half) (by linarith [hwr (d₁ * d₂)]) hle_half
        have hkm_def : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass Z
            (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂)) =
            ∫ t in -(EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂))..
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂),
              ‖GoldbachEstermannKernel.kernel Z t‖ ^ 2 := rfl
        have hrew : (d₁.totient : ℝ) * (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re *
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass Z
                (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂)) -
            (d₁.totient : ℝ) * (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re *
              Iint (d₁ * d₂) =
            (d₁.totient : ℝ) *
              ((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n).re *
                (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernelMass Z
                  (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.blockWidth Z Q₀ (d₁ * d₂)) - Iint (d₁ * d₂))) := by
          ring
        rw [hrew]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [hkm_def]
        exact mul_le_mul (Complex.re_le_norm _) hloss_le hloss_nn (norm_nonneg _)
      have hsum_phi : (∑ d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀), (d₁.totient : ℝ)) ≤ (q : ℝ) := by
        calc
          _ ≤ ∑ d₁ ∈ q.divisors, (d₁.totient : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
          _ = (q : ℝ) := by exact_mod_cast Nat.sum_totient q
      calc
        _ ≤ ∑ d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀),
              (d₁.totient : ℝ) * (‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n‖ * ((Z : ℝ) - m)) :=
          Finset.sum_le_sum hterm
        _ = (∑ d₁ ∈ q.divisors.filter (fun d₁ => d₁ * d₂ ≤ Q₀), (d₁.totient : ℝ)) *
              (‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n‖ * ((Z : ℝ) - m)) := by
          rw [← Finset.sum_mul]
        _ ≤ (q : ℝ) * (‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n‖ * ((Z : ℝ) - m)) :=
          mul_le_mul_of_nonneg_right hsum_phi (mul_nonneg (norm_nonneg _) hZm_nn)
    calc
      _ ≤ ∑ d₂ ∈ (Finset.Icc 1 Q₀).filter (fun d₂ => d₂.Coprime q),
            (q : ℝ) * (‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n‖ * ((Z : ℝ) - m)) :=
        Finset.sum_le_sum hinner
      _ ≤ ∑ d₂ ∈ Finset.Icc 1 Q₀,
            (q : ℝ) * (‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n‖ * ((Z : ℝ) - m)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (q : ℝ) * ((∑ d₂ ∈ Finset.Icc 1 Q₀,
            ‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient d₂ n‖) * ((Z : ℝ) - m)) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (q : ℝ) * (4 * Real.sqrt Q₀ * ((Z : ℝ) - m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.sum_norm_coefficient_le_sqrt Q₀ n) hZm_nn)
          (Nat.cast_nonneg _)
  have htot_floor :
      (q : ℝ) * ((Z : ℝ) / 72 - 4 * Real.sqrt Q₀ * ((Z : ℝ) - m)) ≤
        ∑ d ∈ (Finset.Icc 1 Q₀).filter (fun d => qPart d q ∣ q),
          ((qPart d q).totient : ℝ) *
            (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.coefficient (copPart d q) n).re * Iint d := by
    linarith only [hpos_floor, hdiff]
  have hmul := mul_le_mul_of_nonneg_left htot_floor (by positivity : 0 ≤ 1 / (q.totient : ℝ) ^ 2)
  simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_left_comm, mul_comm] using hmul

/-! ### Block-constant-phase approximation on major arcs -/

/-- Lipchitz bound `‖phase x - 1‖ ≤ 2π |x|`. -/
theorem norm_phase_sub_one_le (x : ℝ) :
    ‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase x - 1‖ ≤ 2 * Real.pi * |x| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase u)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I * EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase t) t := by
    intro t _
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
    have h1 : HasDerivAt (fun u : ℝ => ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
      have hid := ((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp
      simpa [mul_one] using hid.mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  have hcont : Continuous (fun t : ℝ =>
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I * EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase t)) := by
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
  have h0 : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase 0 = 1 := by
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase; simp
  rw [h0] at hftc
  rw [← hftc]
  have hnorm : ∀ t ∈ Set.uIoc (0 : ℝ) x,
      ‖((2 * Real.pi : ℝ) : ℂ) * Complex.I * EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase t‖ ≤
        2 * Real.pi := by
    intro t _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Complex.norm_I, BulkCircle.norm_phase, mul_one, mul_one]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  simpa only [sub_zero] using hb

theorem norm_phase_sub_le (x y : ℝ) :
    ‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase x -
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase x -
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase y =
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase y *
        (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (x - y) - 1) := by
    rw [mul_sub, mul_one, ← BulkCircle.phase_add, add_sub_cancel]
  rw [h1, norm_mul, BulkCircle.norm_phase, one_mul]
  exact norm_phase_sub_one_le (x - y)

/-- Generic block-constant-phase major-arc approximation for `apBandSum L D q a`. -/
theorem apBandSum_block_approx {L D X d q a r K : ℕ} {β B_β E_blk : ℝ}
    (hd : 0 < d) (hq : 0 < q) (ha : a < q) (hK : 0 < K)
    (hX1 : 1 ≤ X) (hupper : L + D + 1 ≤ X) (hML : Nat.lcm d q ≤ L)
    (hβ : |β| ≤ B_β) (hBβ : 0 ≤ B_β) (hE : 0 ≤ E_blk)
    (hsw : ∀ i < K, ∀ c ∈ (Finset.range (Nat.lcm d q)).filter (fun c => c.Coprime (Nat.lcm d q)),
      ‖(∑ k ∈ (Finset.Ioc (L + i * ((D + 1) / K)) (L + (i + 1) * ((D + 1) / K))).filter
            (fun k => k % Nat.lcm d q = c),
          (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ)) -
        (((D + 1) / K : ℕ) : ℂ) / ((Nat.lcm d q).totient : ℂ)‖ ≤ E_blk) :
    ‖apBandSum L D q a ((r : ℝ) / (d : ℝ) + β) -
        apUnitMean d q a r * BulkCircle.U L D β‖ ≤
      (K : ℝ) * (Nat.lcm d q : ℝ) * E_blk +
        ((D : ℝ) + 1) * (Real.log (X : ℝ) + 1) * (2 * Real.pi * (((D + 1) / K : ℕ) : ℝ) * B_β) +
        (K : ℝ) * (Real.log (X : ℝ) + 1) := by
  let M := Nat.lcm d q
  let Δ := (D + 1) / K
  have hM_pos : 0 < M := Nat.lcm_pos hd hq
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
  have hpw_le (k : ℕ) (hk : k ≤ X) :
      ‖(EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ)‖ ≤ Real.log (X : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight
    split_ifs with hp
    · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
    · rw [abs_zero]; exact hlogX_nn
  -- Rewrite `BulkCircle.U L D β` as a sum over `Ioc L (L + D + 1)`.
  have hU_eq : BulkCircle.U L D β =
      ∑ k ∈ Finset.Ioc L (L + D + 1),
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * β) := by
    unfold BulkCircle.U EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernel
    have hunion : Finset.range (L + D + 1 + 1) =
        Finset.range (L + 1) ∪ Finset.Ioc L (L + D + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (L + 1)) (Finset.Ioc L (L + D + 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  -- Partition `Ioc L (L + D + 1)` into `K` blocks `B i` plus remainder `Rrem`.
  let B (i : ℕ) : Finset ℕ := Finset.Ioc (L + i * Δ) (L + (i + 1) * Δ)
  let Rrem : Finset ℕ := Finset.Ioc (L + K * Δ) (L + D + 1)
  have hKΔ_le : K * Δ ≤ D + 1 := Nat.mul_div_le (D + 1) K
  have hRrem_card : Rrem.card ≤ K := by
    dsimp [Rrem]
    rw [Nat.card_Ioc]
    have h1 : D + 1 - K * Δ = (D + 1) % K := by
      have := Nat.div_add_mod (D + 1) K
      dsimp [Δ]; omega
    have h2 : (D + 1) % K < K := Nat.mod_lt _ hK
    omega
  have hB_disj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) B := by
    intro i1 _ i2 _ hne
    dsimp [Function.onFun, B]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Ioc] at hk1 hk2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i1 + 1) * Δ ≤ i2 * Δ := Nat.mul_le_mul_right Δ hlt
      omega
    · have : (i2 + 1) * Δ ≤ i1 * Δ := Nat.mul_le_mul_right Δ hgt
      omega
  have hdisj_rem : Disjoint ((Finset.range K).biUnion B) Rrem := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.mp hk1
    have hiK : i < K := Finset.mem_range.mp hi
    rw [Finset.mem_Ioc] at hki hk2
    have : (i + 1) * Δ ≤ K * Δ := Nat.mul_le_mul_right Δ hiK
    omega
  have hpart_I : Finset.Ioc L (L + D + 1) = (Finset.range K).biUnion B ∪ Rrem := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, B, Rrem]
    constructor
    · rintro ⟨hk1, hk2⟩
      by_cases hkr : L + K * Δ < k
      · exact Or.inr ⟨hkr, hk2⟩
      · left
        have hΔpos : 0 < Δ := by
          by_contra h0
          push_neg at h0
          have hΔ0 : Δ = 0 := Nat.eq_zero_of_le_zero h0
          rw [hΔ0, mul_zero, add_zero] at hkr
          exact hkr hk1
        let i := (k - L - 1) / Δ
        refine ⟨i, ?_, ?_, ?_⟩
        · apply (Nat.div_lt_iff_lt_mul hΔpos).mpr
          omega
        · have hle := Nat.div_mul_le_self (k - L - 1) Δ
          change i * Δ ≤ k - L - 1 at hle
          omega
        · have hlt := Nat.lt_mul_div_succ (k - L - 1) hΔpos
          rw [Nat.mul_comm] at hlt
          change k - L - 1 < (i + 1) * Δ at hlt
          omega
    · rintro (⟨i, hi, h1, h2⟩ | ⟨h1, h2⟩)
      · have : (i + 1) * Δ ≤ K * Δ := Nat.mul_le_mul_right Δ hi
        omega
      · omega
  -- Define per-item discrepancy term on `k ∈ Ioc L (L + D + 1)`.
  let item (k : ℕ) : ℂ :=
    (if k % q = a then
      (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * ((r : ℝ) / (d : ℝ) + β))
     else 0) -
    apUnitMean d q a r * EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * β)
  have hdiff_eq : apBandSum L D q a ((r : ℝ) / (d : ℝ) + β) -
      apUnitMean d q a r * BulkCircle.U L D β = ∑ k ∈ Finset.Ioc L (L + D + 1), item k := by
    unfold apBandSum
    rw [Finset.sum_filter, hU_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hdiff_eq, hpart_I, Finset.sum_union hdisj_rem, Finset.sum_biUnion hB_disj]
  -- Bound remainder `Rrem`.
  have hrem_le : ‖∑ k ∈ Rrem, item k‖ ≤ (K : ℝ) * (Real.log (X : ℝ) + 1) := by
    have hpt (k : ℕ) (hk : k ∈ Rrem) : ‖item k‖ ≤ Real.log (X : ℝ) + 1 := by
      have hkX : k ≤ X := (Finset.mem_Ioc.mp hk).2.trans hupper
      dsimp [item]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs
        · rw [norm_mul, BulkCircle.norm_phase, mul_one]; exact hpw_le k hkX
        · rw [norm_zero]; exact hlogX_nn
      · rw [norm_mul, BulkCircle.norm_phase, mul_one]; exact norm_apUnitMean_le_one d q a r hd hq
    calc
      ‖∑ k ∈ Rrem, item k‖ ≤ ∑ k ∈ Rrem, ‖item k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Rrem, (Real.log (X : ℝ) + 1) := Finset.sum_le_sum hpt
      _ = (Rrem.card : ℝ) * (Real.log (X : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (Real.log (X : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRrem_card) (by positivity)
  -- Bound each block `B i` (`i < K`).
  have hblk_le (i : ℕ) (hi : i ∈ Finset.range K) :
      ‖∑ k ∈ B i, item k‖ ≤
        (M : ℝ) * E_blk + (Δ : ℝ) * (Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * B_β) := by
    have hiK : i < K := Finset.mem_range.mp hi
    let t₀ : ℕ := L + i * Δ
    let frozen (k : ℕ) : ℂ :=
      ((if k % q = a then
        (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (r : ℝ) / (d : ℝ))
       else 0) - apUnitMean d q a r) *
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((t₀ : ℝ) * β)
    have hfreeze_diff : ‖∑ k ∈ B i, (item k - frozen k)‖ ≤
        (Δ : ℝ) * (Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * B_β) := by
      have hpt (k : ℕ) (hk : k ∈ B i) :
          ‖item k - frozen k‖ ≤ (Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * B_β) := by
        have hk_ioc := Finset.mem_Ioc.mp hk
        have hkX : k ≤ X := by
          have : (i + 1) * Δ ≤ K * Δ := Nat.mul_le_mul_right Δ hiK
          omega
        have hkt0 : |(k : ℝ) * β - (t₀ : ℝ) * β| ≤ (Δ : ℝ) * B_β := by
          rw [← sub_mul, abs_mul]
          have hsub : |(k : ℝ) - (t₀ : ℝ)| ≤ (Δ : ℝ) := by
            have h1 : t₀ ≤ k := by dsimp [t₀]; omega
            have h2 : k ≤ t₀ + Δ := by dsimp [t₀]; rw [Nat.add_mul, one_mul] at hk_ioc; omega
            rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h1))]
            have h2R : (k : ℝ) ≤ (t₀ : ℝ) + (Δ : ℝ) := by exact_mod_cast h2
            linarith
          exact mul_le_mul hsub hβ (abs_nonneg _) (Nat.cast_nonneg _)
        have hph : ‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * β) -
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((t₀ : ℝ) * β)‖ ≤
            2 * Real.pi * (Δ : ℝ) * B_β := by
          have h1 := (norm_phase_sub_le ((k : ℝ) * β) ((t₀ : ℝ) * β)).trans
            (mul_le_mul_of_nonneg_left hkt0 (by positivity))
          rwa [← mul_assoc] at h1
        have hrew : item k - frozen k =
            ((if k % q = a then
              (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
                EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (r : ℝ) / (d : ℝ))
             else 0) - apUnitMean d q a r) *
            (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * β) -
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((t₀ : ℝ) * β)) := by
          dsimp [item, frozen]
          by_cases hmq : k % q = a
          · rw [ite_eq_left hmq, ite_eq_left hmq]
            have h1 : (k : ℝ) * ((r : ℝ) / (d : ℝ) + β) = (k : ℝ) * (r : ℝ) / (d : ℝ) + (k : ℝ) * β := by ring
            rw [h1, BulkCircle.phase_add]; ring
          · rw [ite_eq_right hmq, ite_eq_right hmq]; ring
        rw [hrew, norm_mul]
        have hcoeff : ‖(if k % q = a then
              (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
                EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (r : ℝ) / (d : ℝ))
             else 0) - apUnitMean d q a r‖ ≤ Real.log (X : ℝ) + 1 := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_apUnitMean_le_one d q a r hd hq))
          split_ifs
          · rw [norm_mul, BulkCircle.norm_phase, mul_one]; exact hpw_le k hkX
          · rw [norm_zero]; exact hlogX_nn
        exact mul_le_mul hcoeff hph (norm_nonneg _) (by positivity)
      have hcardB : (B i).card = Δ := by
        dsimp [B]; rw [Nat.card_Ioc, Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]
      calc
        ‖∑ k ∈ B i, (item k - frozen k)‖ ≤ ∑ k ∈ B i, ‖item k - frozen k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ B i, ((Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * B_β)) := Finset.sum_le_sum hpt
        _ = (Δ : ℝ) * (Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * B_β) := by
          rw [Finset.sum_const, hcardB, nsmul_eq_mul]; ring
    -- Bound the frozen sum `‖∑ k ∈ B i, frozen k‖ ≤ M * E_blk`.
    have hfrozen_le : ‖∑ k ∈ B i, frozen k‖ ≤ (M : ℝ) * E_blk := by
      have hfac : (∑ k ∈ B i, frozen k) =
          ((∑ k ∈ (B i).filter (fun k => k % q = a),
              (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
                EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (r : ℝ) / (d : ℝ))) -
            apUnitMean d q a r * (Δ : ℂ)) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((t₀ : ℝ) * β) := by
        have hcardB : (B i).card = Δ := by
          dsimp [B]; rw [Nat.card_Ioc, Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]
        dsimp [frozen]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_filter,
          Finset.sum_const, hcardB, nsmul_eq_mul, mul_comm (Δ : ℂ)]
      rw [hfac, norm_mul, BulkCircle.norm_phase, mul_one]
      -- Split `(B i).filter (k % q = a)` by `c = k % M`; primes in `B i` satisfy `M < k`, hence `k.Coprime M`.
      let Cset := (Finset.range M).filter (fun c => c % q = a ∧ c.Coprime M)
      have hsplit_sum :
          (∑ k ∈ (B i).filter (fun k => k % q = a),
              (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
                EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (r : ℝ) / (d : ℝ))) =
            ∑ c ∈ Cset,
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (r : ℝ) / (d : ℝ)) *
                ∑ k ∈ (B i).filter (fun k => k % M = c),
                  (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) := by
        have hdrop :
            (∑ k ∈ (B i).filter (fun k => k % q = a),
                (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
                  EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (r : ℝ) / (d : ℝ))) =
            ∑ k ∈ (B i).filter (fun k => k % q = a ∧ k.Coprime M),
                (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
                  EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (r : ℝ) / (d : ℝ)) := by
          symm
          apply Finset.sum_subset
          · intro k hk
            obtain ⟨hkB, hkq, _⟩ := Finset.mem_filter.mp hk
            exact Finset.mem_filter.mpr ⟨hkB, hkq⟩
          · intro k hk hnot
            obtain ⟨hkB, hkq⟩ := Finset.mem_filter.mp hk
            have hnot_cop : ¬ k.Coprime M := fun hc => hnot (Finset.mem_filter.mpr ⟨hkB, hkq, hc⟩)
            have hnp : ¬ k.Prime := by
              intro hp
              have hMk : M < k := by
                have := (Finset.mem_Ioc.mp hkB).1
                omega
              exact hnot_cop (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM_pos hMk))
            simp [EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight, hnp]
        rw [hdrop]
        have hfib : (B i).filter (fun k => k % q = a ∧ k.Coprime M) =
            Cset.biUnion (fun c => (B i).filter (fun k => k % M = c)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_biUnion, Cset, Finset.mem_range]
          constructor
          · rintro ⟨hkB, hkq, hkc⟩
            refine ⟨k % M, ⟨Nat.mod_lt k hM_pos, ?_, (coprime_mod_left_iff k M).mpr hkc⟩, hkB, rfl⟩
            rw [Nat.mod_mod_of_dvd k (Nat.dvd_lcm_right d q), hkq]
          · rintro ⟨c, ⟨_, hcq, hcc⟩, hkB, rfl⟩
            refine ⟨hkB, ?_, (coprime_mod_left_iff k M).mp hcc⟩
            rwa [Nat.mod_mod_of_dvd k (Nat.dvd_lcm_right d q)] at hcq
        have hdisj_c : Set.PairwiseDisjoint (Cset : Set ℕ) (fun c => (B i).filter (fun k => k % M = c)) := by
          intro c1 _ c2 _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
        rw [hfib, Finset.sum_biUnion hdisj_c]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hkM : k % M = c := (Finset.mem_filter.mp hk).2
        have hdvd_d : d ∣ (k - c) := by
          have h1 : M ∣ (k - k % M) := Nat.dvd_sub_mod k
          rw [hkM] at h1
          exact (Nat.dvd_lcm_left d q).trans h1
        obtain ⟨td, htd⟩ := hdvd_d
        have hph_eq : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * (r : ℝ) / (d : ℝ)) =
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (r : ℝ) / (d : ℝ)) := by
          have hk_eq : (k : ℝ) = (c : ℝ) + (d : ℝ) * (td : ℝ) := by
            have hle : c ≤ k := hkM ▸ Nat.mod_le k M
            have : k = c + d * td := by omega
            exact_mod_cast this
          have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
          have harg : (k : ℝ) * (r : ℝ) / (d : ℝ) = (c : ℝ) * (r : ℝ) / (d : ℝ) + (((td * r : ℕ) : ℤ) : ℝ) := by
            push_cast; rw [hk_eq]; field_simp
          rw [harg, BulkCircle.phase_add, phase_int ((td * r : ℕ) : ℤ), mul_one]
        rw [hph_eq, mul_comm]
      have hmean_eq : apUnitMean d q a r * (Δ : ℂ) =
          ∑ c ∈ Cset, EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (r : ℝ) / (d : ℝ)) *
            ((Δ : ℂ) / (M.totient : ℂ)) := by
        unfold apUnitMean
        dsimp only [Cset, M]
        rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro c _; ring
      rw [hsplit_sum, hmean_eq, ← Finset.sum_sub_distrib]
      have hCset_card : Cset.card ≤ M :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range M)
      calc
        ‖∑ c ∈ Cset, _‖
            ≤ ∑ c ∈ Cset, ‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((c : ℝ) * (r : ℝ) / (d : ℝ)) *
                ((∑ k ∈ (B i).filter (fun k => k % M = c),
                    (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ)) -
                  (Δ : ℂ) / (M.totient : ℂ))‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
              rw [← mul_sub]
        _ ≤ ∑ _c ∈ Cset, E_blk := by
              apply Finset.sum_le_sum
              intro c hc
              rw [norm_mul, BulkCircle.norm_phase, one_mul]
              obtain ⟨hc_rng, _, hc_cop⟩ := Finset.mem_filter.mp hc
              exact hsw i hiK c (Finset.mem_filter.mpr ⟨hc_rng, hc_cop⟩)
        _ = (Cset.card : ℝ) * E_blk := by simp
        _ ≤ (M : ℝ) * E_blk := mul_le_mul_of_nonneg_right (by exact_mod_cast hCset_card) hE
    have htri : ‖∑ k ∈ B i, item k‖ ≤ ‖∑ k ∈ B i, frozen k‖ + ‖∑ k ∈ B i, (item k - frozen k)‖ := by
      have h1 := norm_add_le (∑ k ∈ B i, frozen k) (∑ k ∈ B i, (item k - frozen k))
      rw [← Finset.sum_add_distrib] at h1
      simpa only [add_sub_cancel] using h1
    linarith only [htri, hfrozen_le, hfreeze_diff]
  have hsum_blk : ‖∑ i ∈ Finset.range K, ∑ k ∈ B i, item k‖ ≤
      (K : ℝ) * (M : ℝ) * E_blk +
        ((D : ℝ) + 1) * (Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * B_β) := by
    have hKΔR : (K : ℝ) * (Δ : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hKΔ_le
    calc
      ‖∑ i ∈ Finset.range K, ∑ k ∈ B i, item k‖
          ≤ ∑ i ∈ Finset.range K, ‖∑ k ∈ B i, item k‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range K,
            ((M : ℝ) * E_blk + (Δ : ℝ) * (Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * B_β)) :=
          Finset.sum_le_sum hblk_le
      _ = (K : ℝ) * (M : ℝ) * E_blk +
            ((K : ℝ) * (Δ : ℝ)) * ((Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * B_β)) := by
          simp; ring
      _ ≤ (K : ℝ) * (M : ℝ) * E_blk +
            ((D : ℝ) + 1) * ((Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * B_β)) := by
          gcongr
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add hsum_blk hrem_le)

/-- AP integrand for the asymmetric two-band representation on `I₁ × I₂`. -/
noncomputable def apIntegrand (L₁ Z q a b n : ℕ) (t : ℝ) : ℂ :=
  apBandSum L₁ Z q a t * apBandSum Z Z q b t *
    EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-(n : ℝ) * t)

/-- Main theorem of Section 3: uniform major-arc lower bound for `apIntegrand`
    when `q ≤ (1 + log X)^B`, `Q₀ ≤ (1 + log X)^D_Q`, `(1/2) * X^(8/11) ≤ Z ≤ X / 12`,
    `3 * X / 4 ≤ y ≤ X`, `n ∈ Icc (y - win11 Z) y`, `Even n`, `n % q = (a + b) % q`. -/
theorem eventually_ap_major_floor (B D_Q : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ Z y Q₀ q a b n : ℕ,
      (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ (Z : ℝ) → Z ≤ X / 12 →
      3 * X / 4 ≤ y → y ≤ X →
      1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      q ≤ Q₀ → (Q₀ : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ D_Q →
      a < q → b < q → a.Coprime q → b.Coprime q →
      n ∈ Finset.Icc (y - win11 Z) y → Even n → n % q = (a + b) % q →
      (Z : ℝ) / (288 * (q : ℝ)) ≤
        (GoldbachBlockGeometry.majorContribution Q₀ Z
          (apIntegrand (y - 2 * Z - 1) Z q a b n)).re := by
  -- Choose subdivision exponent `C_K` and Siegel-Walfisz saving `C_sw` with generous polylog margin.
  let K_M : ℕ := B + D_Q + 2
  let C_K : ℕ := 4 * D_Q + 2 * B + 12
  let C_sw : ℕ := 2 * C_K + 2 * B + 2 * D_Q + 10
  obtain ⟨X_short, hshort⟩ := pointwise_short_ap K_M C_sw
  obtain ⟨C_ap, hC_ap_pos, X_ap, hap⟩ := Conjectures.Goldbach.CosetLograngeAp (K_M + 1) C_sw
  -- Combine all eventual real asymptotic bounds in `X`.
  have hpow_Z : ∀ᶠ X : ℝ in atTop,
      (1 + Real.log X) ^ (C_K + 1) ≤ X ^ (7 / 1100 : ℝ) ∧
      (1 + Real.log X) ^ (2 * D_Q + 2) ≤ X ^ (1 / 11 : ℝ) ∧
      (1 + Real.log X) ^ (D_Q + B + 2) ≤ X ^ (1 / 11 : ℝ) ∧
      (1 + Real.log X) ^ (B + 2) ≤ X ^ (1 / 11 : ℝ) := by
    have h1 := eventually_polylog_le_rpow (2 ^ (C_K + 1)) (C_K + 1) (by norm_num : (0 : ℝ) < 7 / 1100)
    have h2 := eventually_polylog_le_rpow (2 ^ (2 * D_Q + 2)) (2 * D_Q + 2) (by norm_num : (0 : ℝ) < 1 / 11)
    have h3 := eventually_polylog_le_rpow (2 ^ (D_Q + B + 2)) (D_Q + B + 2) (by norm_num : (0 : ℝ) < 1 / 11)
    have h4 := eventually_polylog_le_rpow (2 ^ (B + 2)) (B + 2) (by norm_num : (0 : ℝ) < 1 / 11)
    filter_upwards [h1, h2, h3, h4, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with X h1 h2 h3 h4 hL
    have h1L : 1 + Real.log X ≤ 2 * Real.log X := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (pow_le_pow_left₀ (by linarith) h1L _).trans (by rw [mul_pow]; exact h1)
    · exact (pow_le_pow_left₀ (by linarith) h1L _).trans (by rw [mul_pow]; exact h2)
    · exact (pow_le_pow_left₀ (by linarith) h1L _).trans (by rw [mul_pow]; exact h3)
    · exact (pow_le_pow_left₀ (by linarith) h1L _).trans (by rw [mul_pow]; exact h4)
  let ErrConst : ℝ := 128 * ((4 : ℝ) ^ (C_sw + 1) * (C_ap + 1))
  have hlog_margin : ∀ᶠ X : ℝ in atTop,
      (288 * 16 * ErrConst * (1 + Real.log X) ^ (3 * D_Q + B + 1)) ≤
        (1 + Real.log X) ^ (C_K - (D_Q + 1)) ∧
      (1000 : ℝ) * (1 + Real.log X) ^ (D_Q + 1) ≤ X ^ (1 / 4 : ℝ) ∧
      (1000 : ℝ) * (X ^ (8 / 11 : ℝ) / 2) ^ (11 / 24 : ℝ) * (1 + Real.log X) ^ D_Q ≤ X ^ (8 / 11 : ℝ) / 2 ∧
      (2 : ℝ) * (X_ap : ℝ) + 1000 ≤ X ^ (8 / 11 : ℝ) / 2 ∧
      (2 : ℝ) ^ (B + D_Q) ≤ Real.log X ∧
      (2 : ℝ) ^ (K_M + 1) ≤ (Real.log X) / 2 ∧
      16 ≤ Real.log X := by
    have hA : ∀ᶠ X : ℝ in atTop,
        288 * 16 * ErrConst * (1 + Real.log X) ^ (3 * D_Q + B + 1) ≤
          (1 + Real.log X) ^ (C_K - (D_Q + 1)) := by
      have hexp : 3 * D_Q + B + 1 + 1 ≤ C_K - (D_Q + 1) := by dsimp [C_K]; omega
      let Const : ℝ := max 1 (288 * 16 * ErrConst)
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop Const] with X hX
      have hL1 : 1 ≤ 1 + Real.log X := by
        have : 1 ≤ Const := le_max_left _ _
        linarith
      have hC : 288 * 16 * ErrConst ≤ 1 + Real.log X := by
        have : 288 * 16 * ErrConst ≤ Const := le_max_right _ _
        linarith
      calc
        288 * 16 * ErrConst * (1 + Real.log X) ^ (3 * D_Q + B + 1)
            ≤ (1 + Real.log X) * (1 + Real.log X) ^ (3 * D_Q + B + 1) :=
            mul_le_mul_of_nonneg_right hC (by positivity)
        _ = (1 + Real.log X) ^ (3 * D_Q + B + 1 + 1) := by rw [← pow_succ']
        _ ≤ (1 + Real.log X) ^ (C_K - (D_Q + 1)) := pow_le_pow_right₀ hL1 hexp
    have hB := eventually_polylog_le_rpow (1000 * 2 ^ (D_Q + 1)) (D_Q + 1) (by norm_num : (0 : ℝ) < 1 / 4)
    have hC := eventually_polylog_le_rpow (2000 * 2 ^ D_Q) D_Q (by norm_num : (0 : ℝ) < 13 / 33)
    have hD := eventually_polylog_le_rpow (2 * (2 * (X_ap : ℝ) + 1000)) 0 (by norm_num : (0 : ℝ) < 8 / 11)
    filter_upwards [hA, hB, hC, hD,
      Real.tendsto_log_atTop.eventually_ge_atTop (max 16 (max ((2 : ℝ) ^ (B + D_Q)) (2 * (2 : ℝ) ^ (K_M + 1)))),
      eventually_gt_atTop (16 : ℝ)] with X hA hB hC hD hL hX16
    have hL16 : 16 ≤ Real.log X := (le_max_left _ _).trans hL
    have hLBD : (2 : ℝ) ^ (B + D_Q) ≤ Real.log X :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    have hLKM : (2 : ℝ) ^ (K_M + 1) ≤ Real.log X / 2 := by
      have : 2 * (2 : ℝ) ^ (K_M + 1) ≤ Real.log X :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hL)
      linarith
    have h1L : 1 + Real.log X ≤ 2 * Real.log X := by linarith
    have hXp : 0 < X := by linarith
    refine ⟨hA, ?_, ?_, ?_, hLBD, hLKM, hL16⟩
    · calc
        1000 * (1 + Real.log X) ^ (D_Q + 1)
            ≤ 1000 * (2 * Real.log X) ^ (D_Q + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1L _) (by norm_num)
        _ = (1000 * 2 ^ (D_Q + 1)) * (Real.log X) ^ (D_Q + 1) := by rw [mul_pow]; ring
        _ ≤ X ^ (1 / 4 : ℝ) := hB
    · have hpow_le : (X ^ (8 / 11 : ℝ) / 2) ^ (11 / 24 : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
        calc
          (X ^ (8 / 11 : ℝ) / 2) ^ (11 / 24 : ℝ) ≤ (X ^ (8 / 11 : ℝ)) ^ (11 / 24 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.rpow_pos_of_pos hXp (8 / 11 : ℝ)]) (by norm_num)
          _ = X ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hXp.le]; norm_num
      have hC' : 1000 * (1 + Real.log X) ^ D_Q ≤ X ^ (13 / 33 : ℝ) / 2 := by
        have h1 : 2000 * (1 + Real.log X) ^ D_Q ≤ X ^ (13 / 33 : ℝ) := by
          calc
            2000 * (1 + Real.log X) ^ D_Q ≤ 2000 * (2 * Real.log X) ^ D_Q :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1L _) (by norm_num)
            _ = (2000 * 2 ^ D_Q) * (Real.log X) ^ D_Q := by rw [mul_pow]; ring
            _ ≤ X ^ (13 / 33 : ℝ) := hC
        linarith
      calc
        1000 * (X ^ (8 / 11 : ℝ) / 2) ^ (11 / 24 : ℝ) * (1 + Real.log X) ^ D_Q
            = (1000 * (1 + Real.log X) ^ D_Q) * (X ^ (8 / 11 : ℝ) / 2) ^ (11 / 24 : ℝ) := by ring
        _ ≤ (X ^ (13 / 33 : ℝ) / 2) * X ^ (1 / 3 : ℝ) :=
            mul_le_mul hC' hpow_le (by positivity) (by positivity)
        _ = (X ^ (13 / 33 : ℝ) * X ^ (1 / 3 : ℝ)) / 2 := by ring
        _ = X ^ (8 / 11 : ℝ) / 2 := by rw [← Real.rpow_add hXp]; norm_num
    · simp only [pow_zero, mul_one] at hD; linarith
  -- Also ensure `1000 * (X^(8/11) / 2) ≥ X^(8/11) / 2` and `Z / K ≥ X^(72/100)` via `X^(8/11) / (4 * X^(7/1100)) ≥ X^(72/100)`.
  have hX_sep : ∀ᶠ X : ℝ in atTop,
      (8 : ℝ) ≤ X ^ (1 / 1100 : ℝ) ∧
      (100 : ℝ) * (1 + Real.log X) ^ (D_Q + 1) ≤ X ^ (1 / 3 : ℝ) ∧
      (2000 : ℝ) * (1 + Real.log X) ^ (D_Q + 1) ≤ (X ^ (8 / 11 : ℝ) / 2) ^ (13 / 24 : ℝ) := by
    have h1 := eventually_polylog_le_rpow 8 0 (by norm_num : (0 : ℝ) < 1 / 1100)
    have h2 := eventually_polylog_le_rpow (100 * 2 ^ (D_Q + 1)) (D_Q + 1) (by norm_num : (0 : ℝ) < 1 / 3)
    have h3 := eventually_polylog_le_rpow (4000 * 2 ^ (D_Q + 1)) (D_Q + 1) (by norm_num : (0 : ℝ) < 13 / 33)
    filter_upwards [h1, h2, h3, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      eventually_gt_atTop (16 : ℝ)] with X h1 h2 h3 hL hX16
    have h1L : 1 + Real.log X ≤ 2 * Real.log X := by linarith
    have hXp : 0 < X := by linarith
    refine ⟨by simpa using h1, ?_, ?_⟩
    · calc
        100 * (1 + Real.log X) ^ (D_Q + 1) ≤ 100 * (2 * Real.log X) ^ (D_Q + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1L _) (by norm_num)
        _ = (100 * 2 ^ (D_Q + 1)) * (Real.log X) ^ (D_Q + 1) := by rw [mul_pow]; ring
        _ ≤ X ^ (1 / 3 : ℝ) := h2
    · have hhalf : X ^ (13 / 33 : ℝ) / 2 ≤ (X ^ (8 / 11 : ℝ) / 2) ^ (13 / 24 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        have h1' : (X ^ (8 / 11 : ℝ)) ^ (13 / 24 : ℝ) = X ^ (13 / 33 : ℝ) := by
          rw [← Real.rpow_mul hXp.le]; norm_num
        rw [h1']
        have h2' : (2 : ℝ) ^ (13 / 24 : ℝ) ≤ 2 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (13 / 24 : ℝ) ≤ 1)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2'
      have h3' : 2000 * (1 + Real.log X) ^ (D_Q + 1) ≤ X ^ (13 / 33 : ℝ) / 2 := by
        have : 4000 * (1 + Real.log X) ^ (D_Q + 1) ≤ X ^ (13 / 33 : ℝ) := by
          calc
            4000 * (1 + Real.log X) ^ (D_Q + 1) ≤ 4000 * (2 * Real.log X) ^ (D_Q + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1L _) (by norm_num)
            _ = (4000 * 2 ^ (D_Q + 1)) * (Real.log X) ^ (D_Q + 1) := by rw [mul_pow]; ring
            _ ≤ X ^ (13 / 33 : ℝ) := h3
        linarith
      exact h3'.trans hhalf
  obtain ⟨X_ev, hX_ev⟩ := eventually_atTop.mp ((hpow_Z.and hlog_margin).and hX_sep)
  obtain ⟨N_ev, hN_ev⟩ := exists_nat_ge (max X_ev 100000)
  refine ⟨max (max X_short X_ap) N_ev, ?_⟩
  intro X hX Z y Q₀ q a b n hZ_lo hZ_hi hy_lo hy_hi hq1 hqB hqQ hQ₀D ha hb hcop_a hcop_b hn_win heven hn_mod
  have hX_sh : X_short ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX_evR : max X_ev 100000 ≤ (X : ℝ) := hN_ev.trans (by exact_mod_cast ((le_max_right _ _).trans hX))
  have hX100k : (100000 : ℝ) ≤ (X : ℝ) := (le_max_right _ _).trans hX_evR
  have hX100kN : 100000 ≤ X := by exact_mod_cast hX100k
  have hXp : (0 : ℝ) < X := by linarith
  obtain ⟨⟨⟨hpowCK, hpow2D, hpowDB, hpowB⟩, ⟨hbigM, h1000Q, hwinQ, hXapZ, hLBD, hLKM, hL16⟩⟩,
      ⟨h8pow, h100Q3, h1000Z13⟩⟩ := hX_ev (X : ℝ) ((le_max_left _ _).trans hX_evR)
  have hLpos : 0 < Real.log (X : ℝ) := by linarith
  have h1L_ge : 17 ≤ 1 + Real.log (X : ℝ) := by linarith
  have h1L_le : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
  -- Basic size bounds on Z, Q₀, q, win11 Z
  have hZ_ge_Xap : 2 * (X_ap : ℝ) + 1000 ≤ (Z : ℝ) := hXapZ.trans hZ_lo
  have hZ_pos : 0 < Z := by
    have : (1000 : ℝ) ≤ (Z : ℝ) := by linarith
    have : 1000 ≤ Z := by exact_mod_cast this
    omega
  have hZ1000 : 1000 ≤ Z := by
    have : (1000 : ℝ) ≤ (Z : ℝ) := by linarith
    exact_mod_cast this
  have hZ_ge_XapN : X_ap ≤ Z := by
    have : (X_ap : ℝ) ≤ (Z : ℝ) := by linarith
    exact_mod_cast this
  have hZp : (0 : ℝ) < Z := by exact_mod_cast hZ_pos
  have hQ₀1 : 1 ≤ Q₀ := hq1.trans hqQ
  have hQ₀p : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀1
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq1
  have h2Q2_lt_Z : 2 * Q₀ ^ 2 < Z := by
    have h1 : 2 * (Q₀ : ℝ) ^ 2 ≤ 2 * ((1 + Real.log (X : ℝ)) ^ D_Q) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₀D 2) (by norm_num)
    have h2 : 2 * ((1 + Real.log (X : ℝ)) ^ D_Q) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ (2 * D_Q + 2) := by
      rw [← pow_mul, Nat.mul_comm D_Q 2, show 2 * D_Q + 2 = (2 * D_Q) + 2 by omega, pow_add]
      have hsq : (2 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by nlinarith only [h1L_ge]
      nlinarith only [hsq, pow_nonneg (show 0 ≤ 1 + Real.log (X : ℝ) by linarith) (2 * D_Q)]
    have h3 : (X : ℝ) ^ (1 / 11 : ℝ) < (X : ℝ) ^ (8 / 11 : ℝ) / 2 := by
      have hX7 : (2 : ℝ) < (X : ℝ) ^ (7 / 11 : ℝ) := by
        have : (2 : ℝ) < (16 : ℝ) ^ (7 / 11 : ℝ) := by
          have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [h16, ← Real.rpow_mul (by norm_num)]
          have : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          conv_lhs => rw [this]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        exact this.trans_le (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
      have hm := mul_lt_mul_of_pos_left hX7 (Real.rpow_pos_of_pos hXp (1 / 11 : ℝ))
      rw [← Real.rpow_add hXp] at hm
      norm_num only [show (1 / 11 : ℝ) + 7 / 11 = 8 / 11 by norm_num] at hm
      linarith
    have h4 : (2 * Q₀ ^ 2 : ℝ) < (Z : ℝ) := by linarith [h1, h2, hpow2D, h3, hZ_lo]
    exact_mod_cast h4
  have h2Q_le_Z : 2 * Q₀ ≤ Z := by nlinarith only [h2Q2_lt_Z, hQ₀1]
  have hQ₀q_le_Z : Q₀ * q ≤ Z := by
    have : Q₀ * q ≤ Q₀ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left Q₀ hqQ
    omega
  have hwinZ : (win11 Z : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) := (win11_bounds (by omega)).2
  have hwinZ_lt_Z : win11 Z + 1 ≤ Z := by
    have h1 : (win11 Z : ℝ) + 1 ≤ (Z : ℝ) := by
      have h13 : (1 : ℝ) ≤ (Z : ℝ) ^ (13 / 24 : ℝ) := Real.one_le_rpow (by exact_mod_cast hZ_pos) (by norm_num)
      have hZpow : (Z : ℝ) ^ (11 / 24 : ℝ) * (Z : ℝ) ^ (13 / 24 : ℝ) = (Z : ℝ) := by
        rw [← Real.rpow_add hZp]; norm_num
      have hZ13_ge2 : (2 : ℝ) ≤ (Z : ℝ) ^ (13 / 24 : ℝ) := by
        have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ (13 / 24 : ℝ) := by
          calc
            (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (4 * (13 / 24 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = ((2 : ℝ) ^ (4 : ℝ)) ^ (13 / 24 : ℝ) := Real.rpow_mul (by norm_num) 4 (13 / 24)
            _ = (16 : ℝ) ^ (13 / 24 : ℝ) := by norm_num
        exact h16.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 16 ≤ Z by omega)) (by norm_num))
      have hZ11_ge2 : (2 : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) := by
        have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ (11 / 24 : ℝ) := by
          calc
            (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (4 * (11 / 24 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = ((2 : ℝ) ^ (4 : ℝ)) ^ (11 / 24 : ℝ) := Real.rpow_mul (by norm_num) 4 (11 / 24)
            _ = (16 : ℝ) ^ (11 / 24 : ℝ) := by norm_num
        exact h16.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 16 ≤ Z by omega)) (by norm_num))
      nlinarith only [hwinZ, hZpow, hZ13_ge2, hZ11_ge2]
    exact_mod_cast h1
  -- Set up `L₁ = y - 2*Z - 1` and `m = n - (y - Z + 1)` for `GoldbachEstermannKernel.twisted Z m`.
  let L₁ := y - 2 * Z - 1
  have h2Z1_le_y : 2 * Z + 1 ≤ y := by omega
  have hL1_ge : X / 2 ≤ L₁ := by omega
  have hL1_upper : L₁ + Z + 1 ≤ X := by omega
  have hL2_upper : Z + Z + 1 ≤ X := by omega
  have hn_ge : y - Z + 1 ≤ n := by
    have := (Finset.mem_Icc.mp hn_win).1
    omega
  have hn_le : n ≤ y := (Finset.mem_Icc.mp hn_win).2
  let m := n - (y - Z + 1)
  have hm_eq : n = m + (L₁ + 1) + (Z + 1) := by dsimp [m, L₁]; omega
  have hm_le : m ≤ Z := by dsimp [m]; omega
  have hZm_le : Z - m ≤ win11 Z + 1 := by
    have := (Finset.mem_Icc.mp hn_win).1
    dsimp [m]; omega
  -- Apply `GoldbachBlockGeometry.major_error` to `F := apIntegrand L₁ Z q a b n`.
  let F := apIntegrand L₁ Z q a b n
  let Ktw := GoldbachEstermannKernel.twisted Z m
  let C_arc (d r : ℕ) : ℂ :=
    apUnitMean d q a r * apUnitMean d q b r *
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
        (-(n : ℝ) * GoldbachBlockGeometry.center d r)
  have hC1 : C_arc 1 0 = C_arc 1 1 := by
    dsimp [C_arc, GoldbachBlockGeometry.center]
    rw [apUnitMean_one q a 0 (by omega) ha hcop_a, apUnitMean_one q b 0 (by omega) hb hcop_b,
        apUnitMean_one q a 1 (by omega) ha hcop_a, apUnitMean_one q b 1 (by omega) hb hcop_b]
    have h0 : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-(n : ℝ) * ((0 : ℕ) / (1 : ℕ))) = 1 := by
      simp [EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase]
    have h1 : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-(n : ℝ) * ((1 : ℕ) / (1 : ℕ))) = 1 := by
      have : -(n : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = ((-(n : ℤ)) : ℝ) := by push_cast; ring
      rw [this]; exact phase_int (-(n : ℤ))
    rw [h0, h1]
  have hFcont : Continuous F := by
    unfold F apIntegrand EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
    exact ((continuous_apBandSum L₁ Z q a).mul (continuous_apBandSum Z Z q b)).mul (by fun_prop)
  have hKcont : Continuous Ktw := by
    unfold Ktw GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  have hmaj_err := GoldbachBlockGeometry.major_error F Ktw hFcont hKcont C_arc hC1 h2Q2_lt_Z
  -- Lower bound the model term via `ap_anchoredModel_floor`.
  have hmodel_floor : (Z : ℝ) / (144 * (q : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 Q₀,
        (∑ r ∈ (Finset.range d).filter (fun r => r.Coprime d), C_arc d r) *
        ∫ β in -(GoldbachBlockGeometry.width Q₀ Z d)..GoldbachBlockGeometry.width Q₀ Z d, Ktw β).re := by
    have hfl := ap_anchoredModel_floor hZ_pos hq1 hqQ h2Q_le_Z hm_le heven ha hb hcop_a hcop_b hn_mod
    have hsqrt_loss : 4 * Real.sqrt Q₀ * ((Z : ℝ) - m) ≤ (Z : ℝ) / 144 := by
      have hZmR : (Z : ℝ) - m ≤ 2 * (Z : ℝ) ^ (11 / 24 : ℝ) := by
        have h1 : ((Z - m : ℕ) : ℝ) ≤ (win11 Z : ℝ) + 1 := by exact_mod_cast hZm_le
        rw [Nat.cast_sub hm_le] at h1
        have h2 : (1 : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast hZ_pos) (by norm_num)
        linarith only [h1, hwinZ, h2]
      have hsqQ : Real.sqrt Q₀ ≤ (1 + Real.log (X : ℝ)) ^ D_Q := by
        have h1 : Real.sqrt Q₀ ≤ (Q₀ : ℝ) := by
          have : (1 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀1
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [this]⟩
        exact h1.trans hQ₀D
      have hZ13 : 2000 * (1 + Real.log (X : ℝ)) ^ D_Q ≤ (Z : ℝ) ^ (13 / 24 : ℝ) := by
        have h1 : (1 + Real.log (X : ℝ)) ^ D_Q ≤ (1 + Real.log (X : ℝ)) ^ (D_Q + 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have h2 : (X ^ (8 / 11 : ℝ) / 2) ^ (13 / 24 : ℝ) ≤ (Z : ℝ) ^ (13 / 24 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hZ_lo (by norm_num)
        linarith only [h1, h1000Z13, h2]
      have hZprod : (Z : ℝ) ^ (13 / 24 : ℝ) * (Z : ℝ) ^ (11 / 24 : ℝ) = (Z : ℝ) := by
        rw [← Real.rpow_add hZp]; norm_num
      have hprod := mul_le_mul hZ13 (le_refl ((Z : ℝ) ^ (11 / 24 : ℝ))) (by positivity) (by positivity)
      rw [hZprod] at hprod
      calc
        4 * Real.sqrt Q₀ * ((Z : ℝ) - m)
            ≤ 4 * (1 + Real.log (X : ℝ)) ^ D_Q * (2 * (Z : ℝ) ^ (11 / 24 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqQ (by norm_num)) hZmR
            (sub_nonneg.mpr (by exact_mod_cast hm_le)) (by positivity)
        _ = 8 * ((1 + Real.log (X : ℝ)) ^ D_Q * (Z : ℝ) ^ (11 / 24 : ℝ)) := by ring
        _ ≤ (Z : ℝ) / 144 := by linarith only [hprod]
    have hq_phi : 1 / (q : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) ^ 2 := by
      have hφle : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
      have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [div_le_div_iff₀ hqp (sq_pos_of_pos hφpos)]
      nlinarith only [hφle, hqp, hφpos]
    have hinner_ge : (Z : ℝ) / 144 ≤ (Z : ℝ) / 72 - 4 * Real.sqrt Q₀ * ((Z : ℝ) - m) := by
      linarith only [hsqrt_loss]
    calc
      (Z : ℝ) / (144 * (q : ℝ)) = (1 / (q : ℝ)) * ((Z : ℝ) / 144) := by ring
      _ ≤ ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((Z : ℝ) / 72 - 4 * Real.sqrt Q₀ * ((Z : ℝ) - m)) :=
        mul_le_mul hq_phi hinner_ge (by positivity) (by positivity)
      _ ≤ _ := hfl
  -- Now bound the error integral on every major arc using `apBandSum_block_approx`.
  let K_sub : ℕ := ⌊(1 + Real.log (X : ℝ)) ^ C_K⌋₊
  have hK_lo : (1 + Real.log (X : ℝ)) ^ C_K / 2 ≤ (K_sub : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 + Real.log (X : ℝ)) ^ C_K)
    have hge2 : (2 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ C_K := by
      have h1 : (17 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ C_K :=
        h1L_ge.trans (le_self_pow₀ (by linarith) (by dsimp [C_K]; omega))
      linarith
    dsimp [K_sub]; linarith
  have hK_hi : (K_sub : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ C_K :=
    Nat.floor_le (by positivity)
  have hK_pos : 0 < K_sub := by
    have : (1 : ℝ) ≤ (K_sub : ℝ) := by
      have h1 : (2 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ C_K :=
        (by norm_num : (2 : ℝ) ≤ 17).trans (h1L_ge.trans (le_self_pow₀ (by linarith) (by dsimp [C_K]; omega)))
      linarith only [hK_lo, h1]
    exact_mod_cast this
  let Δ := (Z + 1) / K_sub
  have hΔ_lo : (X : ℝ) ^ (72 / 100 : ℝ) ≤ (Δ : ℝ) := by
    have hK_cap : (K_sub : ℝ) ≤ (X : ℝ) ^ (7 / 1100 : ℝ) / 2 := by
      have h1 : (1 + Real.log (X : ℝ)) ^ C_K * 2 ≤ (1 + Real.log (X : ℝ)) ^ (C_K + 1) := by
        rw [pow_succ (1 + Real.log (X : ℝ)) C_K]
        exact mul_le_mul_of_nonneg_left (by linarith only [h1L_ge])
          (pow_nonneg (show 0 ≤ 1 + Real.log (X : ℝ) by linarith only [h1L_ge]) C_K)
      linarith only [hK_hi, h1, hpowCK]
    have hdiv_ge : 2 * (X : ℝ) ^ (72 / 100 : ℝ) ≤ (Z : ℝ) / (K_sub : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hK_pos)]
      have h1 : 2 * (X : ℝ) ^ (72 / 100 : ℝ) * ((X : ℝ) ^ (7 / 1100 : ℝ) / 2) =
          (X : ℝ) ^ (799 / 1100 : ℝ) := by
        have : 2 * (X : ℝ) ^ (72 / 100 : ℝ) * ((X : ℝ) ^ (7 / 1100 : ℝ) / 2) =
            (X : ℝ) ^ (72 / 100 : ℝ) * (X : ℝ) ^ (7 / 1100 : ℝ) := by ring
        rw [this, ← Real.rpow_add hXp]; norm_num
      have h2 : (X : ℝ) ^ (799 / 1100 : ℝ) ≤ (X : ℝ) ^ (8 / 11 : ℝ) / 2 := by
        have h1' := mul_le_mul_of_nonneg_left h8pow (Real.rpow_nonneg hXp.le (799 / 1100 : ℝ))
        rw [← Real.rpow_add hXp] at h1'
        norm_num only [show (799 / 1100 : ℝ) + 1 / 1100 = 8 / 11 by norm_num] at h1'
        linarith
      calc
        2 * (X : ℝ) ^ (72 / 100 : ℝ) * (K_sub : ℝ)
            ≤ 2 * (X : ℝ) ^ (72 / 100 : ℝ) * ((X : ℝ) ^ (7 / 1100 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hK_cap (by positivity)
        _ = (X : ℝ) ^ (799 / 1100 : ℝ) := h1
        _ ≤ (Z : ℝ) := h2.trans hZ_lo
    have hlt := Nat.lt_mul_div_succ (Z + 1) hK_pos
    have hltR : (Z : ℝ) + 1 < (K_sub : ℝ) * ((Δ : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv_lt : (Z : ℝ) / (K_sub : ℝ) < (Δ : ℝ) + 1 := by
      rw [div_lt_iff₀ (by exact_mod_cast hK_pos)]
      linarith only [hltR]
    have hX72_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (72 / 100 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    linarith only [hdiv_ge, hdiv_lt, hX72_ge1]
  have hΔ_hi : Δ ≤ X / 4 := by
    have : Δ ≤ Z + 1 := Nat.div_le_self _ _
    omega
  have hΔ_le_ratio : (Δ : ℝ) ≤ ((Z : ℝ) + 1) / (K_sub : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hK_pos)]
    have : Δ * K_sub ≤ Z + 1 := Nat.div_mul_le_self (Z + 1) K_sub
    exact_mod_cast this
  -- Pointwise error bound on each major arc `(d, r)` with `1 ≤ d ≤ Q₀`, `|β| ≤ Q₀ / (d * Z)`.
  let E_pt : ℝ := ErrConst * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1))
  have hE_pt_nn : 0 ≤ E_pt := by dsimp [E_pt, ErrConst]; positivity
  have hpt_band (d r : ℕ) (hd1 : 1 ≤ d) (hdQ : d ≤ Q₀) (β : ℝ)
      (hβ : |β| ≤ GoldbachBlockGeometry.width Q₀ Z d) :
      ‖apBandSum L₁ Z q a ((r : ℝ) / (d : ℝ) + β) - apUnitMean d q a r * BulkCircle.U L₁ Z β‖ ≤ E_pt ∧
      ‖apBandSum Z Z q b ((r : ℝ) / (d : ℝ) + β) - apUnitMean d q b r * BulkCircle.U Z Z β‖ ≤ E_pt := by
    let M := Nat.lcm d q
    have hM_pos : 0 < M := Nat.lcm_pos hd1 (by omega)
    have hM_le_dq : M ≤ d * q := Nat.lcm_le_mul hd1 (by omega)
    have hM_le_Q0q : M ≤ Q₀ * q := hM_le_dq.trans (Nat.mul_le_mul_right q hdQ)
    have hM_le_Z : M ≤ Z := hM_le_Q0q.trans hQ₀q_le_Z
    have hM_le_L1 : M ≤ L₁ := by omega
    have hM_1L : (M : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (B + D_Q) := by
      calc
        (M : ℝ) ≤ (Q₀ : ℝ) * (q : ℝ) := by exact_mod_cast hM_le_Q0q
        _ ≤ (1 + Real.log (X : ℝ)) ^ D_Q * (1 + Real.log (X : ℝ)) ^ B :=
          mul_le_mul hQ₀D hqB (Nat.cast_nonneg _) (by positivity)
        _ = (1 + Real.log (X : ℝ)) ^ (B + D_Q) := by rw [← pow_add, add_comm D_Q B]
    have hM_poly : (M : ℝ) ≤ (Real.log (X : ℝ)) ^ K_M := by
      calc
        (M : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ (B + D_Q) :=
          hM_1L.trans (pow_le_pow_left₀ (by linarith) h1L_le _)
        _ = (2 : ℝ) ^ (B + D_Q) * (Real.log (X : ℝ)) ^ (B + D_Q) := mul_pow _ _ _
        _ ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (B + D_Q) :=
          mul_le_mul_of_nonneg_right hLBD (by positivity)
        _ = (Real.log (X : ℝ)) ^ (B + D_Q + 1) := by rw [← pow_succ']
        _ ≤ (Real.log (X : ℝ)) ^ K_M := pow_le_pow_right₀ (by linarith) (by dsimp [K_M]; omega)
    have hlogZ_ge : Real.log (X : ℝ) / 2 ≤ Real.log (Z : ℝ) := by
      have h1 : Real.log ((X : ℝ) ^ (8 / 11 : ℝ) / 2) ≤ Real.log (Z : ℝ) :=
        Real.log_le_log (by positivity) hZ_lo
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXp] at h1
      have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      linarith only [h1, hlog2_lt, hL16]
    have hlogZ_pos : 0 < Real.log (Z : ℝ) := by linarith only [hlogZ_ge, hL16]
    have hL_ratio : (1 + Real.log (X : ℝ)) ^ C_sw ≤ (2 : ℝ) ^ C_sw * (Real.log (X : ℝ)) ^ C_sw := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1L_le _
    have hLZ_ratio : (1 + Real.log (X : ℝ)) ^ C_sw ≤ (4 : ℝ) ^ C_sw * (Real.log (Z : ℝ)) ^ C_sw := by
      have h1 : 1 + Real.log (X : ℝ) ≤ 4 * Real.log (Z : ℝ) := by linarith only [h1L_le, hlogZ_ge]
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1 _
    have hbw_nn : 0 ≤ GoldbachBlockGeometry.width Q₀ Z d := by
      unfold GoldbachBlockGeometry.width; positivity
    have hbw_le : GoldbachBlockGeometry.width Q₀ Z d ≤ (Q₀ : ℝ) / (Z : ℝ) := by
      unfold GoldbachBlockGeometry.width
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hZp
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith only [this, hZp]
    have hfreeze_term :
        ((Z : ℝ) + 1) * (Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * GoldbachBlockGeometry.width Q₀ Z d) ≤
          64 * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
      have hZ1_le : (Z : ℝ) + 1 ≤ 2 * (Z : ℝ) := by linarith
      have hpi4 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      have hΔw : (Δ : ℝ) * GoldbachBlockGeometry.width Q₀ Z d ≤ 2 * (Q₀ : ℝ) / (K_sub : ℝ) := by
        calc
          (Δ : ℝ) * GoldbachBlockGeometry.width Q₀ Z d
              ≤ (((Z : ℝ) + 1) / (K_sub : ℝ)) * ((Q₀ : ℝ) / (Z : ℝ)) :=
            mul_le_mul hΔ_le_ratio hbw_le hbw_nn (by positivity)
          _ = (((Z : ℝ) + 1) / (Z : ℝ)) * ((Q₀ : ℝ) / (K_sub : ℝ)) := by ring
          _ ≤ 2 * ((Q₀ : ℝ) / (K_sub : ℝ)) :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hZp).mpr (by linarith)) (by positivity)
          _ = 2 * (Q₀ : ℝ) / (K_sub : ℝ) := by ring
      have hQ_K : (Real.log (X : ℝ) + 1) * ((Q₀ : ℝ) / (K_sub : ℝ)) ≤
          2 / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
        have hnum : (Real.log (X : ℝ) + 1) * (Q₀ : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (D_Q + 1) := by
          rw [pow_succ', add_comm (Real.log (X : ℝ)) 1]
          exact mul_le_mul_of_nonneg_left hQ₀D (by linarith)
        rw [mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast hK_pos) (by positivity)]
        have hexp : (D_Q + 1) + (C_K - (D_Q + 1)) = C_K := by dsimp [C_K]; omega
        calc
          (Real.log (X : ℝ) + 1) * (Q₀ : ℝ) * (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1))
              ≤ (1 + Real.log (X : ℝ)) ^ (D_Q + 1) * (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = (1 + Real.log (X : ℝ)) ^ C_K := by rw [← pow_add, hexp]
          _ ≤ 2 * (K_sub : ℝ) := by linarith only [hK_lo]
      calc
        ((Z : ℝ) + 1) * (Real.log (X : ℝ) + 1) * (2 * Real.pi * (Δ : ℝ) * GoldbachBlockGeometry.width Q₀ Z d)
            = ((Z : ℝ) + 1) * (2 * Real.pi) * ((Real.log (X : ℝ) + 1) * ((Δ : ℝ) * GoldbachBlockGeometry.width Q₀ Z d)) := by
          ring
        _ ≤ (2 * (Z : ℝ)) * 8 * ((Real.log (X : ℝ) + 1) * (2 * (Q₀ : ℝ) / (K_sub : ℝ))) := by gcongr
        _ = 32 * (Z : ℝ) * ((Real.log (X : ℝ) + 1) * ((Q₀ : ℝ) / (K_sub : ℝ))) := by ring
        _ ≤ 32 * (Z : ℝ) * (2 / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1))) :=
          mul_le_mul_of_nonneg_left hQ_K (by positivity)
        _ = 64 * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by ring
    have hrem_term : (K_sub : ℝ) * (Real.log (X : ℝ) + 1) ≤
        (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (K_sub : ℝ) * (Real.log (X : ℝ) + 1) ≤ (1 + Real.log (X : ℝ)) ^ (C_K + 1) := by
        rw [pow_succ, add_comm (Real.log (X : ℝ)) 1]
        exact mul_le_mul_of_nonneg_right hK_hi (by linarith)
      have h2 : (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) ≤ (1 + Real.log (X : ℝ)) ^ (C_K + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hprod : (1 + Real.log (X : ℝ)) ^ (C_K + 1) * (1 + Real.log (X : ℝ)) ^ (C_K + 1) ≤
          (X : ℝ) ^ (14 / 1100 : ℝ) := by
        calc
          _ ≤ (X : ℝ) ^ (7 / 1100 : ℝ) * (X : ℝ) ^ (7 / 1100 : ℝ) :=
            mul_le_mul hpowCK hpowCK (by positivity) (by positivity)
          _ = (X : ℝ) ^ (14 / 1100 : ℝ) := by rw [← Real.rpow_add hXp]; norm_num
      have hXleZ : (X : ℝ) ^ (14 / 1100 : ℝ) ≤ (Z : ℝ) := by
        have h1' : (X : ℝ) ^ (14 / 1100 : ℝ) ≤ (X : ℝ) ^ (799 / 1100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2' := mul_le_mul_of_nonneg_left h8pow (Real.rpow_nonneg hXp.le (799 / 1100 : ℝ))
        rw [← Real.rpow_add hXp] at h2'
        norm_num only [show (799 / 1100 : ℝ) + 1 / 1100 = 8 / 11 by norm_num] at h2'
        linarith only [h1', h2', hZ_lo]
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (hprod.trans hXleZ)
    have hconst_le : (65 : ℝ) + 8 * (4 : ℝ) ^ C_sw * (C_ap + 1) ≤ ErrConst := by
      dsimp [ErrConst]
      have h4p : (1 : ℝ) ≤ (4 : ℝ) ^ C_sw := one_le_pow₀ (by norm_num)
      have h4s : (4 : ℝ) ^ (C_sw + 1) = 4 * (4 : ℝ) ^ C_sw := by rw [pow_succ']
      rw [h4s]
      nlinarith only [h4p, hC_ap_pos]
    constructor
    · -- Band 1 (`I₁ = Ioc L₁ (L₁ + Z + 1)`): use `pointwise_short_ap`.
      have : NeZero M := ⟨hM_pos.ne'⟩
      have hsw1 (i : ℕ) (hi : i < K_sub) (c : ℕ)
          (hc : c ∈ (Finset.range M).filter (fun c => c.Coprime M)) :
          ‖(∑ k ∈ (Finset.Ioc (L₁ + i * Δ) (L₁ + (i + 1) * Δ)).filter (fun k => k % M = c),
              (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ)) -
            (Δ : ℂ) / (M.totient : ℂ)‖ ≤ (Δ : ℝ) / (Real.log (X : ℝ)) ^ C_sw := by
        obtain ⟨hc_rng, hc_cop⟩ := Finset.mem_filter.mp hc
        have hc_lt : c < M := Finset.mem_range.mp hc_rng
        have hi_le : L₁ + i * Δ ≤ X := by
          have h1 : i * Δ ≤ K_sub * Δ := Nat.mul_le_mul_right Δ hi.le
          have h2 : K_sub * Δ ≤ Z + 1 := Nat.mul_div_le (Z + 1) K_sub
          omega
        have hunit : IsUnit (c : ZMod M) := (ZMod.isUnit_iff_coprime c M).mpr hc_cop
        have hres := hshort X hX_sh (L₁ + i * Δ) Δ (by omega) hi_le hΔ_lo hΔ_hi M hM_poly (c : ZMod M) hunit
        have hfilt_eq :
            (Finset.Ioc (L₁ + i * Δ) (L₁ + (i + 1) * Δ)).filter (fun k => k % M = c) =
            (Finset.Ioc (L₁ + i * Δ) (L₁ + i * Δ + Δ)).filter (fun k : ℕ => (k : ZMod M) = (c : ZMod M)) := by
          have hadd : L₁ + (i + 1) * Δ = L₁ + i * Δ + Δ := by rw [Nat.add_mul, one_mul]; omega
          rw [hadd]
          ext k
          simp only [Finset.mem_filter, ZMod.natCast_eq_natCast_iff]
          constructor
          · rintro ⟨hk, hmod⟩; exact ⟨hk, by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hc_lt]⟩
          · rintro ⟨hk, hmod⟩; exact ⟨hk, by rw [Nat.ModEq, Nat.mod_eq_of_lt hc_lt] at hmod; exact hmod⟩
        rw [hfilt_eq]
        exact hres
      have happ1 := apBandSum_block_approx (r := r) hd1 (by omega) ha hK_pos (by omega) hL1_upper hM_le_L1
        hβ hbw_nn (by positivity) hsw1
      have hsw1_term : (K_sub : ℝ) * (M : ℝ) * ((Δ : ℝ) / (Real.log (X : ℝ)) ^ C_sw) ≤
          8 * (4 : ℝ) ^ C_sw * (C_ap + 1) * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
        have hKΔ : (K_sub : ℝ) * (Δ : ℝ) ≤ 2 * (Z : ℝ) := by
          have : K_sub * Δ ≤ Z + 1 := Nat.mul_div_le (Z + 1) K_sub
          have hR : (K_sub : ℝ) * (Δ : ℝ) ≤ (Z : ℝ) + 1 := by exact_mod_cast this
          linarith
        have h1 : (M : ℝ) / (Real.log (X : ℝ)) ^ C_sw ≤
            (4 : ℝ) ^ C_sw / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hexp : (B + D_Q) + (C_K - (D_Q + 1)) ≤ C_sw := by dsimp [C_sw, C_K]; omega
          have h2le4 : (2 : ℝ) ^ C_sw ≤ (4 : ℝ) ^ C_sw := pow_le_pow_left₀ (by norm_num) (by norm_num) C_sw
          calc
            (M : ℝ) * (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1))
                ≤ (1 + Real.log (X : ℝ)) ^ (B + D_Q) * (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) :=
              mul_le_mul_of_nonneg_right hM_1L (by positivity)
            _ = (1 + Real.log (X : ℝ)) ^ ((B + D_Q) + (C_K - (D_Q + 1))) := (pow_add _ _ _).symm
            _ ≤ (1 + Real.log (X : ℝ)) ^ C_sw := pow_le_pow_right₀ (by linarith) hexp
            _ ≤ (2 : ℝ) ^ C_sw * (Real.log (X : ℝ)) ^ C_sw := hL_ratio
            _ ≤ (4 : ℝ) ^ C_sw * (Real.log (X : ℝ)) ^ C_sw :=
              mul_le_mul_of_nonneg_right h2le4 (by positivity)
        have h2 : (K_sub : ℝ) * (M : ℝ) * ((Δ : ℝ) / (Real.log (X : ℝ)) ^ C_sw) =
            ((K_sub : ℝ) * (Δ : ℝ)) * ((M : ℝ) / (Real.log (X : ℝ)) ^ C_sw) := by ring
        rw [h2]
        calc
          ((K_sub : ℝ) * (Δ : ℝ)) * ((M : ℝ) / (Real.log (X : ℝ)) ^ C_sw)
              ≤ (2 * (Z : ℝ)) * ((4 : ℝ) ^ C_sw / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1))) :=
            mul_le_mul hKΔ h1 (by positivity) (by positivity)
          _ ≤ 8 * (4 : ℝ) ^ C_sw * (C_ap + 1) * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
            rw [show (2 * (Z : ℝ)) * ((4 : ℝ) ^ C_sw / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1))) =
                (2 * (4 : ℝ) ^ C_sw * (Z : ℝ)) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) by ring]
            apply div_le_div_of_nonneg_right _ (by positivity)
            have h4Z : 0 ≤ (4 : ℝ) ^ C_sw * (Z : ℝ) := by positivity
            have hcap : (2 : ℝ) ≤ 8 * (C_ap + 1) := by linarith only [hC_ap_pos]
            convert mul_le_mul_of_nonneg_right hcap h4Z using 1 <;> ring
      have htot := happ1.trans (add_le_add (add_le_add hsw1_term hfreeze_term) hrem_term)
      refine htot.trans ?_
      dsimp [E_pt]
      have hsum_eq : 8 * (4 : ℝ) ^ C_sw * (C_ap + 1) * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) +
          64 * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) +
          (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) =
          ((65 : ℝ) + 8 * (4 : ℝ) ^ C_sw * (C_ap + 1)) * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
        ring
      rw [hsum_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hZp.le) (by positivity)
    · -- Band 2 (`I₂ = Ioc Z (Z + Z + 1)`): use `Conjectures.Goldbach.CosetLograngeAp`.
      have hsw2 (i : ℕ) (hi : i < K_sub) (c : ℕ)
          (hc : c ∈ (Finset.range M).filter (fun c => c.Coprime M)) :
          ‖(∑ k ∈ (Finset.Ioc (Z + i * Δ) (Z + (i + 1) * Δ)).filter (fun k => k % M = c),
              (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ)) -
            (Δ : ℂ) / (M.totient : ℂ)‖ ≤ 6 * C_ap * (Z : ℝ) / (Real.log (Z : ℝ)) ^ C_sw := by
        obtain ⟨hc_rng, hc_cop⟩ := Finset.mem_filter.mp hc
        have hc_lt : c < M := Finset.mem_range.mp hc_rng
        let u := Z + i * Δ
        let v := Z + (i + 1) * Δ
        have huv : u ≤ v := Nat.add_le_add_left (Nat.mul_le_mul_right Δ (Nat.le_succ i)) Z
        have hu_ge : X_ap ≤ u := hZ_ge_XapN.trans (Nat.le_add_right Z _)
        have hv_ge : X_ap ≤ v := hu_ge.trans huv
        have hv_le : v ≤ 3 * Z := by
          have h1 : (i + 1) * Δ ≤ K_sub * Δ := Nat.mul_le_mul_right Δ hi
          have h2 : K_sub * Δ ≤ Z + 1 := Nat.mul_div_le (Z + 1) K_sub
          dsimp [v]; omega
        have hM_log (w : ℕ) (hw : Z ≤ w) : (M : ℝ) ≤ (Real.log (w : ℝ)) ^ (K_M + 1) := by
          have hlogw : Real.log (Z : ℝ) ≤ Real.log (w : ℝ) :=
            Real.log_le_log hZp (by exact_mod_cast hw)
          have hX2w : Real.log (X : ℝ) ≤ 2 * Real.log (w : ℝ) := by linarith only [hlogZ_ge, hlogw]
          have h2KM : (2 : ℝ) ^ K_M ≤ Real.log (w : ℝ) := by
            have h1 : (2 : ℝ) ^ K_M ≤ (2 : ℝ) ^ (K_M + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith only [h1, hLKM, hlogZ_ge, hlogw]
          calc
            (M : ℝ) ≤ (Real.log (X : ℝ)) ^ K_M := hM_poly
            _ ≤ (2 * Real.log (w : ℝ)) ^ K_M := pow_le_pow_left₀ hLpos.le hX2w K_M
            _ = (2 : ℝ) ^ K_M * (Real.log (w : ℝ)) ^ K_M := mul_pow _ _ _
            _ ≤ Real.log (w : ℝ) * (Real.log (w : ℝ)) ^ K_M :=
              mul_le_mul_of_nonneg_right h2KM (by positivity)
            _ = (Real.log (w : ℝ)) ^ (K_M + 1) := (pow_succ' _ _).symm
        have hu_err := hap u hu_ge M hM_pos (hM_log u (Nat.le_add_right Z _)) c hc_lt hc_cop
        have hv_err := hap v hv_ge M hM_pos (hM_log v (Nat.le_add_right Z _)) c hc_lt hc_cop
        dsimp only at hu_err hv_err
        -- Express the `Ioc u v` filtered sum as the difference of the two `range` sums.
        have hsum_diff :
            (∑ k ∈ (Finset.Ioc u v).filter (fun k => k % M = c),
                EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k) =
              (∑ k ∈ (Finset.range (v + 1)).filter (fun k => k % M = c),
                (if k.Prime then Real.log (k : ℝ) else 0)) -
              (∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % M = c),
                (if k.Prime then Real.log (k : ℝ) else 0)) := by
          have hunion : (Finset.range (v + 1)).filter (fun k => k % M = c) =
              (Finset.range (u + 1)).filter (fun k => k % M = c) ∪
              (Finset.Ioc u v).filter (fun k => k % M = c) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
            omega
          have hdisj : Disjoint ((Finset.range (u + 1)).filter (fun k => k % M = c))
              ((Finset.Ioc u v).filter (fun k => k % M = c)) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hk1 hk2
            omega
          rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
          rfl
        have hΔ_eq : (Δ : ℝ) = (v : ℝ) - (u : ℝ) := by
          have : u + Δ = v := by dsimp [u, v]; rw [Nat.add_mul, one_mul]; omega
          have hR : (u : ℝ) + (Δ : ℝ) = (v : ℝ) := by exact_mod_cast this
          linarith
        have hnorm_real :
            ‖(∑ k ∈ (Finset.Ioc u v).filter (fun k => k % M = c),
                (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ)) -
              (Δ : ℂ) / (M.totient : ℂ)‖ =
            |(∑ k ∈ (Finset.Ioc u v).filter (fun k => k % M = c),
                EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k) -
              (Δ : ℝ) / (M.totient : ℝ)| := by
          rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast Δ, ← Complex.ofReal_natCast M.totient,
            ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_real, hsum_diff, hΔ_eq, sub_div]
        have hrew :
            ((∑ k ∈ (Finset.range (v + 1)).filter (fun k => k % M = c),
                if k.Prime then Real.log (k : ℝ) else 0) -
              (∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % M = c),
                if k.Prime then Real.log (k : ℝ) else 0)) -
              ((v : ℝ) / (M.totient : ℝ) - (u : ℝ) / (M.totient : ℝ)) =
            ((∑ k ∈ (Finset.range (v + 1)).filter (fun k => k % M = c),
                if k.Prime then Real.log (k : ℝ) else 0) - (v : ℝ) / (M.totient : ℝ)) -
            ((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % M = c),
                if k.Prime then Real.log (k : ℝ) else 0) - (u : ℝ) / (M.totient : ℝ)) := by ring
        rw [hrew]
        have htri := abs_sub_le
          ((∑ k ∈ (Finset.range (v + 1)).filter (fun k => k % M = c),
              if k.Prime then Real.log (k : ℝ) else 0) - (v : ℝ) / (M.totient : ℝ))
          0
          ((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % M = c),
              if k.Prime then Real.log (k : ℝ) else 0) - (u : ℝ) / (M.totient : ℝ))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        have hu_le3 : (u : ℝ) ≤ 3 * (Z : ℝ) := by exact_mod_cast huv.trans hv_le
        have hv_le3 : (v : ℝ) ≤ 3 * (Z : ℝ) := by exact_mod_cast hv_le
        have hlogu : Real.log (Z : ℝ) ≤ Real.log (u : ℝ) :=
          Real.log_le_log hZp (by exact_mod_cast Nat.le_add_right Z (i * Δ))
        have hlogv : Real.log (Z : ℝ) ≤ Real.log (v : ℝ) :=
          Real.log_le_log hZp (by exact_mod_cast Nat.le_add_right Z ((i + 1) * Δ))
        have hu_b : C_ap * (u : ℝ) / (Real.log (u : ℝ)) ^ C_sw ≤ 3 * C_ap * (Z : ℝ) / (Real.log (Z : ℝ)) ^ C_sw :=
          div_le_div₀ (by positivity) (by nlinarith only [hu_le3, hC_ap_pos])
            (pow_pos hlogZ_pos C_sw) (pow_le_pow_left₀ hlogZ_pos.le hlogu C_sw)
        have hv_b : C_ap * (v : ℝ) / (Real.log (v : ℝ)) ^ C_sw ≤ 3 * C_ap * (Z : ℝ) / (Real.log (Z : ℝ)) ^ C_sw :=
          div_le_div₀ (by positivity) (by nlinarith only [hv_le3, hC_ap_pos])
            (pow_pos hlogZ_pos C_sw) (pow_le_pow_left₀ hlogZ_pos.le hlogv C_sw)
        have hsum6 : 3 * C_ap * (Z : ℝ) / (Real.log (Z : ℝ)) ^ C_sw +
            3 * C_ap * (Z : ℝ) / (Real.log (Z : ℝ)) ^ C_sw =
            6 * C_ap * (Z : ℝ) / (Real.log (Z : ℝ)) ^ C_sw := by ring
        linarith only [htri, hu_err, hv_err, hu_b, hv_b, hsum6]
      have happ2 := apBandSum_block_approx (r := r) hd1 (by omega) hb hK_pos (by omega) hL2_upper hM_le_Z
        hβ hbw_nn (by positivity) hsw2
      have hsw2_term : (K_sub : ℝ) * (M : ℝ) * (6 * C_ap * (Z : ℝ) / (Real.log (Z : ℝ)) ^ C_sw) ≤
          8 * (4 : ℝ) ^ C_sw * (C_ap + 1) * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
        have h1 : (K_sub : ℝ) * (M : ℝ) / (Real.log (Z : ℝ)) ^ C_sw ≤
            (4 : ℝ) ^ C_sw / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hexp : (C_K + (B + D_Q)) + (C_K - (D_Q + 1)) ≤ C_sw := by dsimp [C_sw, C_K]; omega
          calc
            (K_sub : ℝ) * (M : ℝ) * (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1))
                ≤ ((1 + Real.log (X : ℝ)) ^ C_K * (1 + Real.log (X : ℝ)) ^ (B + D_Q)) *
                    (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hK_hi hM_1L (Nat.cast_nonneg _) (by positivity))
                (by positivity)
            _ = (1 + Real.log (X : ℝ)) ^ ((C_K + (B + D_Q)) + (C_K - (D_Q + 1))) := by
              rw [← pow_add, ← pow_add]
            _ ≤ (1 + Real.log (X : ℝ)) ^ C_sw := pow_le_pow_right₀ (by linarith) hexp
            _ ≤ (4 : ℝ) ^ C_sw * (Real.log (Z : ℝ)) ^ C_sw := hLZ_ratio
        have hrew : (K_sub : ℝ) * (M : ℝ) * (6 * C_ap * (Z : ℝ) / (Real.log (Z : ℝ)) ^ C_sw) =
            (6 * C_ap * (Z : ℝ)) * ((K_sub : ℝ) * (M : ℝ) / (Real.log (Z : ℝ)) ^ C_sw) := by ring
        rw [hrew]
        calc
          (6 * C_ap * (Z : ℝ)) * ((K_sub : ℝ) * (M : ℝ) / (Real.log (Z : ℝ)) ^ C_sw)
              ≤ (6 * C_ap * (Z : ℝ)) * ((4 : ℝ) ^ C_sw / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (6 * (4 : ℝ) ^ C_sw * C_ap * (Z : ℝ)) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by ring
          _ ≤ 8 * (4 : ℝ) ^ C_sw * (C_ap + 1) * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have h4Z : 0 ≤ (4 : ℝ) ^ C_sw * (Z : ℝ) := by positivity
            have hcap : 6 * C_ap ≤ 8 * (C_ap + 1) := by linarith only [hC_ap_pos]
            convert mul_le_mul_of_nonneg_right hcap h4Z using 1 <;> ring
      have htot := happ2.trans (add_le_add (add_le_add hsw2_term hfreeze_term) hrem_term)
      refine htot.trans ?_
      dsimp [E_pt]
      have hsum_eq : 8 * (4 : ℝ) ^ C_sw * (C_ap + 1) * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) +
          64 * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) +
          (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) =
          ((65 : ℝ) + 8 * (4 : ℝ) ^ C_sw * (C_ap + 1)) * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) := by
        ring
      rw [hsum_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hZp.le) (by positivity)
  -- Bound the total `major_error` RHS over all arcs `(d, r)`.
  have hnorm_S (L : ℕ) (hL_up : L + Z + 1 ≤ X) (c : ℕ) (t : ℝ) :
      ‖apBandSum L Z q c t‖ ≤ 2 * (Z : ℝ) * (1 + Real.log (X : ℝ)) := by
    unfold apBandSum
    have hcard : ((Finset.Ioc L (L + Z + 1)).filter (fun k => k % q = c)).card ≤ Z + 1 := by
      calc
        _ ≤ (Finset.Ioc L (L + Z + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Z + 1 := by rw [Nat.card_Ioc]; omega
    have hpt (k : ℕ) (hk : k ∈ (Finset.Ioc L (L + Z + 1)).filter (fun k => k % q = c)) :
        ‖(EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
          EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * t)‖ ≤ 1 + Real.log (X : ℝ) := by
      rw [norm_mul, BulkCircle.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hkX : k ≤ X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2.trans hL_up
      unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight
      split_ifs with hp
      · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
        have := Real.log_le_log (by exact_mod_cast hp.pos : (0 : ℝ) < (k : ℝ))
          (by exact_mod_cast hkX : (k : ℝ) ≤ (X : ℝ))
        linarith
      · rw [abs_zero]; linarith
    calc
      ‖∑ k ∈ (Finset.Ioc L (L + Z + 1)).filter (fun k => k % q = c), _‖
          ≤ ∑ k ∈ (Finset.Ioc L (L + Z + 1)).filter (fun k => k % q = c), _ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ (Finset.Ioc L (L + Z + 1)).filter (fun k => k % q = c), (1 + Real.log (X : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (((Finset.Ioc L (L + Z + 1)).filter (fun k => k % q = c)).card : ℝ) * (1 + Real.log (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Z : ℝ) + 1) * (1 + Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
      _ ≤ (2 * (Z : ℝ)) * (1 + Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hnorm_U (L : ℕ) (β : ℝ) : ‖BulkCircle.U L Z β‖ ≤ 2 * (Z : ℝ) * (1 + Real.log (X : ℝ)) := by
    rw [BulkCircle.shifted_kernel, norm_mul, BulkCircle.norm_phase, one_mul]
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernel
    have h1 : ‖∑ k ∈ Finset.range (Z + 1),
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * β)‖ ≤ (Z : ℝ) + 1 := by
      calc
        _ ≤ ∑ k ∈ Finset.range (Z + 1),
            ‖EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((k : ℝ) * β)‖ := norm_sum_le _ _
        _ = (Z : ℝ) + 1 := by simp [BulkCircle.norm_phase]
    have h2 : (Z : ℝ) + 1 ≤ 2 * (Z : ℝ) := by linarith
    have h3 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith
    nlinarith only [h1, h2, h3, hZp]
  have herr_sum :
      (∑ d ∈ Finset.Icc 1 Q₀, ∑ r ∈ Finset.range (d + 1),
        ∫ β in -(GoldbachBlockGeometry.width Q₀ Z d)..GoldbachBlockGeometry.width Q₀ Z d,
          ‖F (GoldbachBlockGeometry.center d r + β) - C_arc d r * Ktw β‖) ≤
      (Z : ℝ) / (288 * (q : ℝ)) := by
    have harc (d r : ℕ) (hd : d ∈ Finset.Icc 1 Q₀) :
        (∫ β in -(GoldbachBlockGeometry.width Q₀ Z d)..GoldbachBlockGeometry.width Q₀ Z d,
          ‖F (GoldbachBlockGeometry.center d r + β) - C_arc d r * Ktw β‖) ≤
        8 * (Q₀ : ℝ) * (1 + Real.log (X : ℝ)) * E_pt := by
      obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hd
      let Wd := GoldbachBlockGeometry.width Q₀ Z d
      have hWd_nn : 0 ≤ Wd := by dsimp [Wd, GoldbachBlockGeometry.width]; positivity
      have hWd_le : Wd ≤ (Q₀ : ℝ) / (Z : ℝ) := by
        dsimp [Wd, GoldbachBlockGeometry.width]
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hZp
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith only [this, hZp]
      have hpt_F (β : ℝ) (hβ : β ∈ Set.Icc (-Wd) Wd) :
          ‖F (GoldbachBlockGeometry.center d r + β) - C_arc d r * Ktw β‖ ≤
            4 * (Z : ℝ) * (1 + Real.log (X : ℝ)) * E_pt := by
        have hβ' : |β| ≤ Wd := abs_le.mpr hβ
        obtain ⟨h1, h2⟩ := hpt_band d r hd1 hdQ β hβ'
        -- Show `C_arc d r * Ktw β = (apUnitMean d q a r * U L₁ Z β) * (apUnitMean d q b r * U Z Z β) * phase (-n * (center d r + β))`.
        have hmodel_eq :
            (apUnitMean d q a r * BulkCircle.U L₁ Z β) * (apUnitMean d q b r * BulkCircle.U Z Z β) *
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                (-(n : ℝ) * (GoldbachBlockGeometry.center d r + β)) =
            C_arc d r * Ktw β := by
          rw [BulkCircle.shifted_kernel L₁ Z β, BulkCircle.shifted_kernel Z Z β]
          have hph_comb :
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (((L₁ : ℝ) + 1) * β) *
                EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (((Z : ℝ) + 1) * β) *
                EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                  (-(n : ℝ) * (GoldbachBlockGeometry.center d r + β)) =
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                (-(n : ℝ) * GoldbachBlockGeometry.center d r) *
              EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-(m : ℝ) * β) := by
            rw [← BulkCircle.phase_add, ← BulkCircle.phase_add, ← BulkCircle.phase_add]
            congr 1
            have hnR : (n : ℝ) = (m : ℝ) + ((L₁ : ℝ) + 1) + ((Z : ℝ) + 1) := by exact_mod_cast hm_eq
            rw [hnR]; ring
          dsimp [C_arc, Ktw, GoldbachEstermannKernel.twisted]
          change _ = _ * ((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernel Z β) ^ 2 *
            EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-(m : ℝ) * β))
          calc
            _ = apUnitMean d q a r * apUnitMean d q b r *
                  (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernel Z β) ^ 2 *
                  (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (((L₁ : ℝ) + 1) * β) *
                    EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (((Z : ℝ) + 1) * β) *
                    EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
                      (-(n : ℝ) * (GoldbachBlockGeometry.center d r + β))) := by ring
            _ = _ := by rw [hph_comb]; ring
        dsimp [F, apIntegrand]
        rw [← hmodel_eq, ← sub_mul, norm_mul, BulkCircle.norm_phase, mul_one]
        let S1 := apBandSum L₁ Z q a (GoldbachBlockGeometry.center d r + β)
        let S2 := apBandSum Z Z q b (GoldbachBlockGeometry.center d r + β)
        let M1 := apUnitMean d q a r * BulkCircle.U L₁ Z β
        let M2 := apUnitMean d q b r * BulkCircle.U Z Z β
        have hsplit : S1 * S2 - M1 * M2 = (S1 - M1) * S2 + M1 * (S2 - M2) := by ring
        have hM1_le : ‖M1‖ ≤ 2 * (Z : ℝ) * (1 + Real.log (X : ℝ)) := by
          dsimp [M1]
          rw [norm_mul]
          calc
            _ ≤ 1 * (2 * (Z : ℝ) * (1 + Real.log (X : ℝ))) :=
              mul_le_mul (norm_apUnitMean_le_one d q a r hd1 (by omega)) (hnorm_U L₁ β)
                (norm_nonneg _) zero_le_one
            _ = 2 * (Z : ℝ) * (1 + Real.log (X : ℝ)) := one_mul _
        have hS2_le : ‖S2‖ ≤ 2 * (Z : ℝ) * (1 + Real.log (X : ℝ)) := hnorm_S Z hL2_upper b _
        calc
          ‖S1 * S2 - M1 * M2‖ ≤ ‖(S1 - M1) * S2‖ + ‖M1 * (S2 - M2)‖ := by
            rw [hsplit]; exact norm_add_le _ _
          _ = ‖S1 - M1‖ * ‖S2‖ + ‖M1‖ * ‖S2 - M2‖ := by rw [norm_mul, norm_mul]
          _ ≤ E_pt * (2 * (Z : ℝ) * (1 + Real.log (X : ℝ))) +
                (2 * (Z : ℝ) * (1 + Real.log (X : ℝ))) * E_pt :=
            (add_le_add (mul_le_mul h1 hS2_le (norm_nonneg _) hE_pt_nn)
              (mul_le_mul hM1_le h2 (norm_nonneg _) (by positivity)))
          _ = 4 * (Z : ℝ) * (1 + Real.log (X : ℝ)) * E_pt := by ring
      have hc_int : Continuous (fun β => ‖F (GoldbachBlockGeometry.center d r + β) - C_arc d r * Ktw β‖) :=
        ((hFcont.comp (continuous_const.add continuous_id)).sub (continuous_const.mul hKcont)).norm
      calc
        (∫ β in -Wd..Wd, ‖F (GoldbachBlockGeometry.center d r + β) - C_arc d r * Ktw β‖)
            ≤ ∫ _β in -Wd..Wd, (4 * (Z : ℝ) * (1 + Real.log (X : ℝ)) * E_pt) :=
          intervalIntegral.integral_mono_on (by linarith only [hWd_nn])
            (hc_int.intervalIntegrable _ _) intervalIntegrable_const hpt_F
        _ = 2 * Wd * (4 * (Z : ℝ) * (1 + Real.log (X : ℝ)) * E_pt) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ 2 * ((Q₀ : ℝ) / (Z : ℝ)) * (4 * (Z : ℝ) * (1 + Real.log (X : ℝ)) * E_pt) :=
          mul_le_mul_of_nonneg_right (by linarith only [hWd_le]) (by positivity)
        _ = 8 * (Q₀ : ℝ) * (1 + Real.log (X : ℝ)) * E_pt := by field_simp; ring
    have hsum1 :
        (∑ d ∈ Finset.Icc 1 Q₀, ∑ r ∈ Finset.range (d + 1),
          ∫ β in -(GoldbachBlockGeometry.width Q₀ Z d)..GoldbachBlockGeometry.width Q₀ Z d,
            ‖F (GoldbachBlockGeometry.center d r + β) - C_arc d r * Ktw β‖) ≤
        16 * (Q₀ : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * E_pt := by
      calc
        _ ≤ ∑ d ∈ Finset.Icc 1 Q₀, ∑ _r ∈ Finset.range (d + 1),
              (8 * (Q₀ : ℝ) * (1 + Real.log (X : ℝ)) * E_pt) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r _ => harc d r hd
        _ = ∑ d ∈ Finset.Icc 1 Q₀, (((d + 1 : ℕ) : ℝ) * (8 * (Q₀ : ℝ) * (1 + Real.log (X : ℝ)) * E_pt)) := by
          simp
        _ ≤ ∑ _d ∈ Finset.Icc 1 Q₀, ((2 * (Q₀ : ℝ)) * (8 * (Q₀ : ℝ) * (1 + Real.log (X : ℝ)) * E_pt)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdQ : d ≤ Q₀ := (Finset.mem_Icc.mp hd).2
          have hd2 : ((d + 1 : ℕ) : ℝ) ≤ 2 * (Q₀ : ℝ) := by
            have : d + 1 ≤ 2 * Q₀ := by omega
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hd2 (by positivity)
        _ = (Q₀ : ℝ) * ((2 * (Q₀ : ℝ)) * (8 * (Q₀ : ℝ) * (1 + Real.log (X : ℝ)) * E_pt)) := by
          simp [Nat.card_Icc]
        _ = 16 * (Q₀ : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * E_pt := by ring
    refine hsum1.trans ?_
    dsimp [E_pt]
    rw [show 16 * (Q₀ : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) *
          (ErrConst * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1))) =
        (16 * ErrConst * (Q₀ : ℝ) ^ 3 * (1 + Real.log (X : ℝ))) * (Z : ℝ) /
          (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ3q : (Q₀ : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (q : ℝ) ≤
        (1 + Real.log (X : ℝ)) ^ (3 * D_Q + B + 1) := by
      have hQ3 : (Q₀ : ℝ) ^ 3 ≤ (1 + Real.log (X : ℝ)) ^ (3 * D_Q) := by
        rw [Nat.mul_comm 3 D_Q, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₀D 3
      calc
        (Q₀ : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (q : ℝ)
            ≤ (1 + Real.log (X : ℝ)) ^ (3 * D_Q) * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ B := by
          gcongr
        _ = (1 + Real.log (X : ℝ)) ^ (3 * D_Q + B + 1) := by rw [pow_succ, pow_add]; ring
    have hcoeff_le : 288 * 16 * ErrConst * ((Q₀ : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (q : ℝ)) ≤
        (1 + Real.log (X : ℝ)) ^ (C_K - (D_Q + 1)) :=
      (mul_le_mul_of_nonneg_left hQ3q (by dsimp [ErrConst]; positivity)).trans hbigM
    have hmul := mul_le_mul_of_nonneg_right hcoeff_le hZp.le
    convert hmul using 1 <;> ring
  -- Combine `hmodel_floor`, `hmaj_err`, and `herr_sum`.
  have hre_diff := Complex.re_le_norm
    ((∑ d ∈ Finset.Icc 1 Q₀,
      (∑ r ∈ (Finset.range d).filter (fun r => r.Coprime d), C_arc d r) *
      ∫ β in -(GoldbachBlockGeometry.width Q₀ Z d)..GoldbachBlockGeometry.width Q₀ Z d, Ktw β) -
    GoldbachBlockGeometry.majorContribution Q₀ Z F)
  rw [Complex.sub_re, norm_sub_rev] at hre_diff
  have hhalf : (Z : ℝ) / (288 * (q : ℝ)) + (Z : ℝ) / (288 * (q : ℝ)) = (Z : ℝ) / (144 * (q : ℝ)) := by ring
  linarith only [hmodel_floor, hre_diff, hmaj_err, herr_sum, hhalf]

end APMajorArcFloor

/-! ## Section 4: Bilinear Local Bessel, Window Cover, and Main Theorem -/

namespace BilinearBesselAndMainTheorem

open Finset Filter MeasureTheory Set Complex
open scoped BigOperators Topology
open Conjectures.Goldbach
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachBeaumontParameters

/-- Integral orthogonality of `phase ((m : ℝ) * t)` over `[0, 1]` for `m : ℤ`. -/
theorem integral_phase_int_mul (m : ℤ) :
    (∫ t in (0 : ℝ)..1,
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((m : ℝ) * t)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase]
  · let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
    have he (t : ℝ) : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((m : ℝ) * t) =
        Complex.exp (c * (t : ℂ)) := by
      unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      dsimp [c]; congr 1; push_cast; ring
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

/-- If `n` has no Goldbach representation `p₁ + p₂ = n` with `p₁ % q = a` and `p₂ % q = b`,
    then the full circle integral of `apIntegrand L₁ Z q a b n` vanishes. -/
theorem apIntegrand_integral_eq_zero_of_no_rep (L₁ Z q a b n : ℕ)
    (hno : ({p ∈ Finset.range (n + 1) |
      Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}).card = 0) :
    (∫ t in (0 : ℝ)..1, apIntegrand L₁ Z q a b n t) = 0 := by
  let I₁ := (Finset.Ioc L₁ (L₁ + Z + 1)).filter (fun k => k % q = a)
  let I₂ := (Finset.Ioc Z (Z + Z + 1)).filter (fun k => k % q = b)
  let term (k₁ k₂ : ℕ) (t : ℝ) : ℂ :=
    ((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k₁ : ℂ) *
      (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k₂ : ℂ)) *
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
        ((((k₁ : ℤ) + (k₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)
  have hcont (k₁ k₂ : ℕ) : Continuous (term k₁ k₂) := by
    dsimp [term]
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
    fun_prop
  have hpoint (t : ℝ) : apIntegrand L₁ Z q a b n t = ∑ k₁ ∈ I₁, ∑ k₂ ∈ I₂, term k₁ k₂ t := by
    unfold apIntegrand apBandSum
    dsimp only [I₁, I₂]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp [term]
    have harg : ((((k₁ : ℤ) + (k₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) =
        ((k₁ : ℝ) * t + (k₂ : ℝ) * t) + (-(n : ℝ) * t) := by push_cast; ring
    rw [harg, BulkCircle.phase_add, BulkCircle.phase_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k₁ _ =>
    (continuous_finsetSum I₂ (fun k₂ _ => hcont k₁ k₂)).intervalIntegrable _ _)]
  apply Finset.sum_eq_zero
  intro k₁ hk₁
  rw [intervalIntegral.integral_finsetSum (fun k₂ _ => (hcont k₁ k₂).intervalIntegrable _ _)]
  apply Finset.sum_eq_zero
  intro k₂ hk₂
  dsimp [term]
  rw [intervalIntegral.integral_const_mul, integral_phase_int_mul]
  by_cases heq : (k₁ : ℤ) + (k₂ : ℤ) - (n : ℤ) = 0
  · have hsum : k₁ + k₂ = n := by omega
    have hk1_mod : k₁ % q = a := (Finset.mem_filter.mp hk₁).2
    have hk2_mod : k₂ % q = b := (Finset.mem_filter.mp hk₂).2
    have hzero : EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k₁ *
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k₂ = 0 := by
      by_cases hp1 : k₁.Prime
      · by_cases hp2 : k₂.Prime
        · exfalso
          have hmem : k₁ ∈ {p ∈ Finset.range (n + 1) |
              Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b} := by
            rw [Finset.mem_filter, Finset.mem_range]
            have hsub : n - k₁ = k₂ := by omega
            exact ⟨by omega, hp1, hsub ▸ hp2, hk1_mod, hsub ▸ hk2_mod⟩
          have hpos := Finset.card_pos.mpr ⟨k₁, hmem⟩
          omega
        · simp [EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight, hp2]
      · simp [EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight, hp1]
    simp only [heq, if_true, mul_one]
    exact_mod_cast hzero
  · simp [heq]

/-- Parseval L^2 energy bound for `apBandSum L D q a`. -/
theorem parseval_apBandSum (L D X q a : ℕ) (hX1 : 1 ≤ X) (hupper : L + D + 1 ≤ X) :
    (∫ t in (0 : ℝ)..1, ‖apBandSum L D q a t‖ ^ 2) ≤ ((D : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by
  let I := (Finset.Ioc L (L + D + 1)).filter (fun k => k % q = a)
  let term (k j : ℕ) (t : ℝ) : ℂ :=
    ((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k : ℂ) *
      (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight j : ℂ)) *
      EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
        ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by
    dsimp [term]
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
    fun_prop
  have hpoint (t : ℝ) : ((‖apBandSum L D q a t‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    have hnorm : ((‖apBandSum L D q a t‖ ^ 2 : ℝ) : ℂ) =
        apBandSum L D q a t * (starRingEnd ℂ) (apBandSum L D q a t) := by
      rw [Complex.mul_conj']
      norm_cast
    rw [hnorm]
    unfold apBandSum
    dsimp only [I]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    have hconj_ph : (starRingEnd ℂ)
        (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase ((j : ℝ) * t)) =
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase (-(j : ℝ) * t) := by
      unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [map_mul, Complex.conj_ofReal, hconj_ph]
    have harg : ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * t) = (k : ℝ) * t + -(j : ℝ) * t := by push_cast; ring
    rw [harg, BulkCircle.phase_add]
    ring
  have hparseval : (∫ t in (0 : ℝ)..1, ‖apBandSum L D q a t‖ ^ 2) =
      ∑ k ∈ I, (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k) ^ 2 := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum (fun k _ =>
      (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
    have hinner :
        (∑ j ∈ I, ∫ t in (0 : ℝ)..1, term k j t) =
          ∑ j ∈ I, if j = k then
            (((EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k) ^ 2 : ℝ) : ℂ)
          else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [term]
      rw [intervalIntegral.integral_const_mul, integral_phase_int_mul]
      by_cases hjk : j = k
      · subst hjk
        simp [sq]
      · have hne : (k : ℤ) - (j : ℤ) ≠ 0 := by omega
        simp [hne, hjk]
    rw [hinner, Finset.sum_ite_eq' I k, if_pos hk]
  rw [hparseval]
  have hcard : I.card ≤ D + 1 := by
    calc
      I.card ≤ (Finset.Ioc L (L + D + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = D + 1 := by rw [Nat.card_Ioc]; omega
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
  have hterm (k : ℕ) (hk : k ∈ I) :
      (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 := by
    have hkX : k ≤ X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2.trans hupper
    unfold EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight
    split_ifs with hp
    · have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have hlog_le : Real.log (k : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp.pos : (0 : ℝ) < (k : ℝ))
          (by exact_mod_cast hkX : (k : ℝ) ≤ (X : ℝ))
      exact pow_le_pow_left₀ hlog_nn hlog_le 2
    · rw [zero_pow (by norm_num)]; exact sq_nonneg _
  calc
    ∑ k ∈ I, (EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight k) ^ 2
        ≤ ∑ _k ∈ I, (Real.log (X : ℝ)) ^ 2 := Finset.sum_le_sum hterm
    _ = (I.card : ℝ) * (Real.log (X : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((D : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- Bilinear short-window Bessel inequality: if `S₂` has minor-arc L^2 mass at most `E` on every
    cell `[j/N, (j+1)/N]`, then the masked Fourier coefficients of `S₁ * S₂` over any window of
    length `N` have squared norm sum bounded by `2 * (1 + 4π) * N * E * ∫_0^1 ‖S₁‖^2`. -/
theorem bilinear_masked_window_bessel (N y : ℕ) (hN : 0 < N) (W : Set ℝ)
    (hW : MeasurableSet W) (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
        W.indicator (fun u => ‖S₂ u‖ ^ 2) t) ≤ E) :
    (∑ n ∈ Finset.Icc y (y + N),
      ‖GoldbachBeaumontLocalBessel.maskedCoeff W (fun t => S₁ t * S₂ t) n‖ ^ 2) ≤
      (2 * (1 + 4 * Real.pi) * (N : ℝ) * E) * (∫ t in (0 : ℝ)..1, ‖S₁ t‖ ^ 2) := by
  let f : ℝ → ℂ := GoldbachBeaumontLocalBessel.shiftedMask W (fun t => S₁ t * S₂ t) y
  let A : ℝ := ∑ k ∈ Finset.range (N + 1), ‖GoldbachBeaumontLocalBessel.coeff f k‖ ^ 2
  let D : ℝ := 2 * (1 + 4 * Real.pi) * (N : ℝ) * E
  let T : ℝ → ℂ := GoldbachBeaumontLocalBessel.poly N (GoldbachBeaumontLocalBessel.coeff f)
  let w : ℝ → ℝ := W.indicator (fun u => ‖S₂ u‖ ^ 2)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 < D := by dsimp [D]; positivity
  have hTc : Continuous T := GoldbachBeaumontLocalBessel.poly_cont ..
  have hf_int (l r : ℝ) : IntervalIntegrable f volume l r :=
    GoldbachBeaumontLocalBessel.shiftedMask_integrable W hW (fun t => S₁ t * S₂ t) (hS₁.mul hS₂) y l r
  have hw_nn (t : ℝ) : 0 ≤ w t := by
    dsimp [w]
    by_cases ht : t ∈ W <;> simp [ht, sq_nonneg]
  have hwi (l r : ℝ) : IntervalIntegrable w volume l r := by
    have h := (hS₂.norm.pow 2).intervalIntegrable (μ := volume) l r
    exact ⟨h.1.indicator hW, h.2.indicator hW⟩
  have hs1_int : IntervalIntegrable (fun t => ‖S₁ t‖ ^ 2) volume 0 1 :=
    (hS₁.norm.pow 2).intervalIntegrable (μ := volume) 0 1
  have hfT : IntervalIntegrable (fun t => ‖f t‖ * ‖T t‖) volume 0 1 :=
    (hf_int 0 1).norm.mul_continuousOn hTc.norm.continuousOn
  have hwT2 : IntervalIntegrable (fun t => w t * ‖T t‖ ^ 2) volume 0 1 :=
    (hwi 0 1).mul_continuousOn (hTc.norm.pow 2).continuousOn
  have hfirst : A ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ * ‖T t‖ := by
    have hd := GoldbachBeaumontLocalBessel.coefficient_duality N f (hf_int 0 1)
    have he : ‖((A : ℝ) : ℂ)‖ = A := by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
    calc
      A = ‖((A : ℝ) : ℂ)‖ := he.symm
      _ = ‖∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (T t)‖ := by rw [hd]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖f t * (starRingEnd ℂ) (T t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = _ := by simp only [norm_mul, Complex.norm_conj]
  have hweighted : (∫ t in (0 : ℝ)..1, w t * ‖T t‖ ^ 2) ≤ D * A := by
    have h := GoldbachBeaumontLocalBessel.weighted_poly_energy hN
      (GoldbachBeaumontLocalBessel.coeff f) w E hw_nn hE.le hwi hloc
    exact h.trans_eq (by dsimp [D, A]; ring)
  have hpoint (t : ℝ) : 2 * D * (‖f t‖ * ‖T t‖) ≤ D ^ 2 * ‖S₁ t‖ ^ 2 + w t * ‖T t‖ ^ 2 := by
    have hfn : ‖f t‖ = W.indicator (fun u => ‖S₁ u * S₂ u‖) t :=
      GoldbachBeaumontLocalBessel.shiftedMask_norm W (fun u => S₁ u * S₂ u) y t
    rw [hfn]
    dsimp [w]
    by_cases ht : t ∈ W
    · simp only [Set.indicator_of_mem ht, norm_mul]
      have hsq := sq_nonneg (D * ‖S₁ t‖ - ‖S₂ t‖ * ‖T t‖)
      nlinarith only [hsq]
    · simp only [Set.indicator_of_notMem ht, zero_mul, mul_zero, add_zero]
      positivity
  have hyoung := intervalIntegral.integral_mono (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1) (hfT.const_mul (2 * D))
    ((hs1_int.const_mul (D ^ 2)).add hwT2) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hs1_int.const_mul (D ^ 2)) hwT2,
    intervalIntegral.integral_const_mul] at hyoung
  have h2 := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2 * D)
  have hfinal : D * A ≤ D * (D * (∫ t in (0 : ℝ)..1, ‖S₁ t‖ ^ 2)) := by
    nlinarith only [h2, hyoung, hweighted]
  have hA_le : A ≤ D * (∫ t in (0 : ℝ)..1, ‖S₁ t‖ ^ 2) := (mul_le_mul_iff_right₀ hD).mp hfinal
  have hsum :
      (∑ n ∈ Finset.Icc y (y + N),
        ‖GoldbachBeaumontLocalBessel.maskedCoeff W (fun t => S₁ t * S₂ t) n‖ ^ 2) = A := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    rw [show y + N + 1 - y = N + 1 by omega]
    dsimp [A, f]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [GoldbachBeaumontLocalBessel.coeff_shiftedMask]
  rw [hsum]
  exact hA_le

/-- Single short-window exceptional set bound on `Icc (y - win11 Z) y` for `Z ∈ [X^(8/11)/2, X/12]`
    and `y ∈ [3*X/4, X]`. -/
theorem ap_single_window_bound (B A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ Z y q a b : ℕ,
      (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ (Z : ℝ) → Z ≤ X / 12 →
      3 * X / 4 ≤ y → y ≤ X →
      1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      a < q → b < q → a.Coprime q → b.Coprime q →
      (({n ∈ Finset.Icc (y - win11 Z) y |
          Even n ∧ n % q = (a + b) % q ∧
          ¬ (0 : ℕ) < ({p ∈ Finset.range (n + 1) |
            Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}).card}).card : ℝ) ≤
        C * (win11 Z : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  let m : ℕ := A + 2 * B + 4
  have hm : 1 ≤ m := by dsimp [m]; omega
  let D_Q : ℕ := B + 18 * m + 2
  obtain ⟨Z_min, hZ_min⟩ := eventually_atTop.mp (eventually_ap_local_minor11 m hm)
  obtain ⟨X_maj, hX_maj⟩ := eventually_ap_major_floor B D_Q
  let C_win : ℝ := 24 * (1 + 4 * Real.pi) * 288 ^ 2 * (2 : ℝ) ^ (3 * m)
  have hC_win_pos : 0 < C_win := by dsimp [C_win]; positivity
  -- Eventual real bounds for comparing `logScale Z`, `1 + log X`, and `X^(8/11)`.
  have hreal_ev : ∀ᶠ X : ℝ in atTop,
      (2 : ℝ) * (Z_min : ℝ) + 1000 ≤ X ^ (8 / 11 : ℝ) / 2 ∧
      (1 + Real.log X) ^ D_Q ≤ X ^ (8 / 11 : ℝ) / 4 ∧
      (2 : ℝ) ^ (18 * m) ≤ (1 + Real.log X) ^ 2 ∧
      (64 : ℝ) ≤ Real.log X := by
    have h1 := eventually_polylog_le_rpow (2 * (2 * (Z_min : ℝ) + 1000)) 0
      (by norm_num : (0 : ℝ) < 8 / 11)
    have h2 := eventually_polylog_le_rpow (4 * (2 : ℝ) ^ D_Q) D_Q
      (by norm_num : (0 : ℝ) < 8 / 11)
    filter_upwards [h1, h2,
      Real.tendsto_log_atTop.eventually_ge_atTop (max 64 ((2 : ℝ) ^ (9 * m)))] with X h1 h2 hL
    have hL64 : 64 ≤ Real.log X := (le_max_left _ _).trans hL
    have hL2 : (2 : ℝ) ^ (9 * m) ≤ Real.log X := (le_max_right _ _).trans hL
    have h1L : 1 + Real.log X ≤ 2 * Real.log X := by linarith
    refine ⟨?_, ?_, ?_, hL64⟩
    · simp only [pow_zero, mul_one] at h1; linarith
    · have h2' : 4 * (1 + Real.log X) ^ D_Q ≤ X ^ (8 / 11 : ℝ) := by
        calc
          4 * (1 + Real.log X) ^ D_Q ≤ 4 * (2 * Real.log X) ^ D_Q :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1L _) (by norm_num)
          _ = (4 * (2 : ℝ) ^ D_Q) * (Real.log X) ^ D_Q := by rw [mul_pow]; ring
          _ ≤ X ^ (8 / 11 : ℝ) := h2
      linarith
    · calc
        (2 : ℝ) ^ (18 * m) = ((2 : ℝ) ^ (9 * m)) ^ 2 := by rw [← pow_mul]; congr 1; ring
        _ ≤ (1 + Real.log X) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  obtain ⟨X_ev, hX_ev⟩ := eventually_atTop.mp hreal_ev
  obtain ⟨N_ev, hN_ev⟩ := exists_nat_ge (max X_ev 100000)
  refine ⟨C_win, hC_win_pos, max X_maj N_ev, ?_⟩
  intro X hX Z y q a b hZ_lo hZ_hi hy_lo hy_hi hq1 hqB ha hb hcop_a hcop_b
  have hX_maj_le : X_maj ≤ X := (le_max_left _ _).trans hX
  have hX_evR : max X_ev 100000 ≤ (X : ℝ) := hN_ev.trans (by exact_mod_cast ((le_max_right _ _).trans hX))
  have hX100k : (100000 : ℝ) ≤ (X : ℝ) := (le_max_right _ _).trans hX_evR
  have hX100kN : 100000 ≤ X := by exact_mod_cast hX100k
  have hXp : (0 : ℝ) < (X : ℝ) := by linarith
  obtain ⟨hZmin_lo, hDQ_lo, h2m_le, hL64⟩ := hX_ev (X : ℝ) ((le_max_left _ _).trans hX_evR)
  have hLpos : 0 < Real.log (X : ℝ) := by linarith
  have h1L_pos : 0 < 1 + Real.log (X : ℝ) := by linarith
  have h1L_ge1 : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
  have hZ_ge_1000 : 1000 ≤ Z := by
    have : (1000 : ℝ) ≤ (Z : ℝ) := by linarith [hZmin_lo, hZ_lo]
    exact_mod_cast this
  have hZ_ge_Zmin : Z_min ≤ Z := by
    have : (Z_min : ℝ) ≤ (Z : ℝ) := by linarith [hZmin_lo, hZ_lo]
    exact_mod_cast this
  have hZ_pos : 0 < Z := by omega
  have hZp : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ_pos
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  -- Compare `logScale Z` with `1 + Real.log X`.
  have hlogScale_hi : (logScale Z : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hpow : 2 ^ logScale Z ≤ 3 * Z + 2 := by
      unfold logScale
      exact Nat.pow_log_le_self 2 (by omega)
    have hleX : (2 : ℝ) ^ logScale Z ≤ (X : ℝ) := by
      have : 2 ^ logScale Z ≤ X := hpow.trans (by omega)
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) hleX
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) (logScale Z)]
  have hlogScale_lo : (1 + Real.log (X : ℝ)) / 2 ≤ (logScale Z : ℝ) := by
    have hlt : 3 * Z + 2 < 2 ^ (logScale Z + 1) := by
      unfold logScale
      exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (3 * Z + 2)
    have hltR : (X : ℝ) ^ (8 / 11 : ℝ) / 2 < (2 : ℝ) ^ (logScale Z + 1) := by
      have h1 : (Z : ℝ) < ((3 * Z + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : ((3 * Z + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (logScale Z + 1) := by exact_mod_cast hlt
      linarith only [hZ_lo, h1, h2]
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXp, Real.log_pow] at hlog
    have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    push_cast at hlog
    have hadd : ((logScale Z : ℝ) + 1) * Real.log 2 + Real.log 2 =
        ((logScale Z : ℝ) + 2) * Real.log 2 := by ring
    have hmul : ((logScale Z : ℝ) + 2) * Real.log 2 ≤ ((logScale Z : ℝ) + 2) * (7 / 10) :=
      mul_le_mul_of_nonneg_left hlog2_lt.le (by positivity)
    linarith only [hlog, hadd, hmul, hL64]
  have hlogScale_pos : (0 : ℝ) < (logScale Z : ℝ) := by linarith only [hlogScale_lo, hL64]
  -- Choose major-arc cutoff `Q₀ := q * majCut11 m Z`.
  let Q₀ : ℕ := q * majCut11 m Z
  have hmajCut_pos : 1 ≤ majCut11 m Z :=
    Nat.one_le_pow _ _ (GoldbachBeaumontParameters.logScale_pos Z)
  have hq_le_Q₀ : q ≤ Q₀ := Nat.le_mul_of_pos_right q hmajCut_pos
  have hQ₀_le_DQ : (Q₀ : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ D_Q := by
    have hcut_le : (majCut11 m Z : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (18 * m + 2) := by
      dsimp [majCut11]
      rw [Nat.cast_pow]
      calc
        (logScale Z : ℝ) ^ (18 * m) ≤ (2 * Real.log (X : ℝ)) ^ (18 * m) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hlogScale_hi _
        _ = (2 : ℝ) ^ (18 * m) * (Real.log (X : ℝ)) ^ (18 * m) := mul_pow _ _ _
        _ ≤ (1 + Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ (18 * m) :=
          mul_le_mul h2m_le (pow_le_pow_left₀ hLpos.le (by linarith) _) (by positivity) (by positivity)
        _ = (1 + Real.log (X : ℝ)) ^ (18 * m + 2) := by rw [← pow_add, add_comm 2 (18 * m)]
    dsimp [Q₀]
    rw [Nat.cast_mul]
    calc
      (q : ℝ) * (majCut11 m Z : ℝ)
          ≤ (1 + Real.log (X : ℝ)) ^ B * (1 + Real.log (X : ℝ)) ^ (18 * m + 2) :=
        mul_le_mul hqB hcut_le (Nat.cast_nonneg _) (by positivity)
      _ = (1 + Real.log (X : ℝ)) ^ D_Q := by
        rw [← pow_add, show B + (18 * m + 2) = D_Q by dsimp [D_Q]; omega]
  have hQ₀_lt_Z : Q₀ < Z := by
    have hlt : (Q₀ : ℝ) < (Z : ℝ) := by
      have hpos : (0 : ℝ) < (X : ℝ) ^ (8 / 11 : ℝ) := Real.rpow_pos_of_pos hXp _
      linarith only [hQ₀_le_DQ, hDQ_lo, hZ_lo, hpos]
    exact_mod_cast hlt
  -- Bounds on `H₀ := win11 Z`.
  let H₀ : ℕ := win11 Z
  have hH₀_pos : 0 < H₀ := by
    have hlo := (win11_bounds (by omega : 16 ≤ Z)).1
    have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ (11 / 24 : ℝ) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (4 * (11 / 24 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (4 : ℝ)) ^ (11 / 24 : ℝ) := Real.rpow_mul (by norm_num) 4 (11 / 24)
        _ = (16 : ℝ) ^ (11 / 24 : ℝ) := by norm_num
    have hZ11 : (2 : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) :=
      h16.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 16 ≤ Z by omega)) (by norm_num))
    have h1 : (1 : ℝ) ≤ (H₀ : ℝ) := by dsimp [H₀]; linarith only [hlo, hZ11]
    have : 0 < (H₀ : ℝ) := by linarith
    exact_mod_cast this
  have hH₀_le_y : H₀ ≤ y := by
    have h1 : (H₀ : ℝ) ≤ (Z : ℝ) := by
      have h2 := (win11_bounds (by omega : 16 ≤ Z)).2
      have h3 : (Z : ℝ) ^ (11 / 24 : ℝ) ≤ (Z : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hZ_pos : (1 : ℝ) ≤ (Z : ℝ))
            (by norm_num : (11 / 24 : ℝ) ≤ 1)
      exact h2.trans h3
    have h2 : H₀ ≤ Z := by exact_mod_cast h1
    omega
  -- Define band 1 start `L₁` and exceptional set `E_set`.
  let L₁ : ℕ := y - 2 * Z - 1
  have hL1_upper : L₁ + Z + 1 ≤ X := by omega
  let W : Set ℝ := (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ
  have hW_meas : MeasurableSet W := (GoldbachEstermann.measurable_block_arcs Q₀ Z).compl
  let E_set := {n ∈ Finset.Icc (y - H₀) y |
    Even n ∧ n % q = (a + b) % q ∧
    ¬ (0 : ℕ) < ({p ∈ Finset.range (n + 1) |
      Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}).card}
  -- Lower bound `‖maskedCoeff‖ ≥ Z / (288 * q)` for every `n ∈ E_set`.
  have hminor_lo (n : ℕ) (hn : n ∈ E_set) :
      (Z : ℝ) / (288 * (q : ℝ)) ≤
        ‖GoldbachBeaumontLocalBessel.maskedCoeff W
          (fun t => apBandSum L₁ Z q a t * apBandSum Z Z q b t) n‖ := by
    obtain ⟨hn_win, heven, hn_mod, hno_pos⟩ := Finset.mem_filter.mp hn
    have hcard0 : ({p ∈ Finset.range (n + 1) |
        Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}).card = 0 := by omega
    have hfull0 : (∫ t in (0 : ℝ)..1, apIntegrand L₁ Z q a b n t) = 0 :=
      apIntegrand_integral_eq_zero_of_no_rep L₁ Z q a b n hcard0
    have hFcont : Continuous (apIntegrand L₁ Z q a b n) := by
      unfold apIntegrand EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      exact ((continuous_apBandSum L₁ Z q a).mul (continuous_apBandSum Z Z q b)).mul (by fun_prop)
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split
      (GoldbachEstermann.measurable_block_arcs Q₀ Z) (hFcont.intervalIntegrable 0 1)
    have hmaj := hX_maj X hX_maj_le Z y Q₀ q a b n hZ_lo hZ_hi hy_lo hy_hi hq1 hqB
      hq_le_Q₀ hQ₀_le_DQ ha hb hcop_a hcop_b hn_win heven hn_mod
    have hmask_eq :
        GoldbachBeaumontLocalBessel.maskedCoeff W
          (fun t => apBandSum L₁ Z q a t * apBandSum Z Z q b t) n =
        ∫ t in (0 : ℝ)..1, W.indicator (apIntegrand L₁ Z q a b n) t := by
      unfold GoldbachBeaumontLocalBessel.maskedCoeff apIntegrand
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      simp_rw [GoldbachBeaumontLocalBessel.conj_wave]
    have hneg : GoldbachBeaumontLocalBessel.maskedCoeff W
          (fun t => apBandSum L₁ Z q a t * apBandSum Z Z q b t) n =
        -(GoldbachBlockGeometry.majorContribution Q₀ Z (apIntegrand L₁ Z q a b n)) := by
      rw [hmask_eq]
      change (∫ t in (0 : ℝ)..1, (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator (apIntegrand L₁ Z q a b n) t) =
        -(∫ t in (0 : ℝ)..1, (GoldbachBlockGeometry.arcs Q₀ Z).indicator (apIntegrand L₁ Z q a b n) t)
      rw [hfull0] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit
    rw [hneg, norm_neg]
    exact hmaj.trans (Complex.re_le_norm _)
  -- Combine lower bound with `bilinear_masked_window_bessel`, `eventually_ap_local_minor11`, and `parseval_apBandSum`.
  have hcell (j : ℕ) (hj : j < H₀) :
      (∫ t in ((j : ℝ) / (H₀ : ℝ))..(((j : ℝ) + 1) / (H₀ : ℝ)),
        W.indicator (fun u => ‖apBandSum Z Z q b u‖ ^ 2) t) ≤
      6 * (Z : ℝ) / (logScale Z : ℝ) ^ (3 * m) :=
    hZ_min Z hZ_ge_Zmin Q₀ q b hq1 hb le_rfl hQ₀_lt_Z j hj
  have hbessel := bilinear_masked_window_bessel H₀ (y - H₀) hH₀_pos W hW_meas
    (apBandSum L₁ Z q a) (apBandSum Z Z q b)
    (continuous_apBandSum L₁ Z q a) (continuous_apBandSum Z Z q b)
    (6 * (Z : ℝ) / (logScale Z : ℝ) ^ (3 * m)) (by positivity) hcell
  rw [Nat.sub_add_cancel hH₀_le_y] at hbessel
  have hparseval : (∫ t in (0 : ℝ)..1, ‖apBandSum L₁ Z q a t‖ ^ 2) ≤
      2 * (Z : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 := by
    have hp := parseval_apBandSum L₁ Z X q a (by omega) hL1_upper
    have hZ1 : (Z : ℝ) + 1 ≤ 2 * (Z : ℝ) := by linarith
    have hLsq : (Real.log (X : ℝ)) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hLpos.le (by linarith) 2
    exact hp.trans (mul_le_mul hZ1 hLsq (sq_nonneg _) (by positivity))
  have hsum_lo : (E_set.card : ℝ) * ((Z : ℝ) / (288 * (q : ℝ))) ^ 2 ≤
      ∑ n ∈ Finset.Icc (y - H₀) y,
        ‖GoldbachBeaumontLocalBessel.maskedCoeff W
          (fun t => apBandSum L₁ Z q a t * apBandSum Z Z q b t) n‖ ^ 2 := by
    calc
      (E_set.card : ℝ) * ((Z : ℝ) / (288 * (q : ℝ))) ^ 2
          = ∑ _n ∈ E_set, ((Z : ℝ) / (288 * (q : ℝ))) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ E_set,
            ‖GoldbachBeaumontLocalBessel.maskedCoeff W
              (fun t => apBandSum L₁ Z q a t * apBandSum Z Z q b t) n‖ ^ 2 :=
        Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hminor_lo n hn) 2
      _ ≤ ∑ n ∈ Finset.Icc (y - H₀) y,
            ‖GoldbachBeaumontLocalBessel.maskedCoeff W
              (fun t => apBandSum L₁ Z q a t * apBandSum Z Z q b t) n‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hsum_hi :
      (∑ n ∈ Finset.Icc (y - H₀) y,
        ‖GoldbachBeaumontLocalBessel.maskedCoeff W
          (fun t => apBandSum L₁ Z q a t * apBandSum Z Z q b t) n‖ ^ 2) ≤
      (2 * (1 + 4 * Real.pi) * (H₀ : ℝ) * (6 * (Z : ℝ) / (logScale Z : ℝ) ^ (3 * m))) *
        (2 * (Z : ℝ) * (1 + Real.log (X : ℝ)) ^ 2) :=
    hbessel.trans (mul_le_mul_of_nonneg_left hparseval (by positivity))
  have hfloor_pos : 0 < ((Z : ℝ) / (288 * (q : ℝ))) ^ 2 := by positivity
  have hcard_bound : (E_set.card : ℝ) ≤
      (24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (q : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 /
        (logScale Z : ℝ) ^ (3 * m) := by
    have hcomb := hsum_lo.trans hsum_hi
    have hrhs_eq :
        (2 * (1 + 4 * Real.pi) * (H₀ : ℝ) * (6 * (Z : ℝ) / (logScale Z : ℝ) ^ (3 * m))) *
          (2 * (Z : ℝ) * (1 + Real.log (X : ℝ)) ^ 2) =
        ((24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (q : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 /
          (logScale Z : ℝ) ^ (3 * m)) * ((Z : ℝ) / (288 * (q : ℝ))) ^ 2 := by
      field_simp
      ring
    rw [hrhs_eq] at hcomb
    exact (mul_le_mul_iff_left₀ hfloor_pos).mp hcomb
  refine hcard_bound.trans ?_
  -- Replace `(logScale Z)^(3*m)` by `((1 + log X)/2)^(3*m)` and cancel `q^2 * (1 + log X)^2`.
  have hls_pow : (1 + Real.log (X : ℝ)) ^ (3 * m) / (2 : ℝ) ^ (3 * m) ≤ (logScale Z : ℝ) ^ (3 * m) := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hlogScale_lo (3 * m)
  have hq2L2 : (q : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ (2 * B + 2) := by
    have hq2 : (q : ℝ) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ (2 * B) := by
      rw [Nat.mul_comm 2 B, pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hqB 2
    calc
      (q : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2
          ≤ (1 + Real.log (X : ℝ)) ^ (2 * B) * (1 + Real.log (X : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
      _ = (1 + Real.log (X : ℝ)) ^ (2 * B + 2) := (pow_add _ _ _).symm
  have hexp_ge : A + (2 * B + 2) ≤ 3 * m := by dsimp [m]; omega
  rw [div_le_div_iff₀ (pow_pos hlogScale_pos (3 * m)) (pow_pos h1L_pos A)]
  have h1 : (24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (q : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 *
      (1 + Real.log (X : ℝ)) ^ A ≤
      (24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (1 + Real.log (X : ℝ)) ^ (3 * m) := by
    have hpow_le : (q : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ A ≤
        (1 + Real.log (X : ℝ)) ^ (3 * m) := by
      calc
        (q : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ A
            ≤ (1 + Real.log (X : ℝ)) ^ (2 * B + 2) * (1 + Real.log (X : ℝ)) ^ A :=
          mul_le_mul_of_nonneg_right hq2L2 (by positivity)
        _ = (1 + Real.log (X : ℝ)) ^ (A + (2 * B + 2)) := by rw [← pow_add, add_comm (2 * B + 2) A]
        _ ≤ (1 + Real.log (X : ℝ)) ^ (3 * m) := pow_le_pow_right₀ h1L_ge1 hexp_ge
    calc
      (24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (q : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 *
          (1 + Real.log (X : ℝ)) ^ A
          = ((24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ)) *
              ((q : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ A) := by ring
      _ ≤ ((24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ)) * (1 + Real.log (X : ℝ)) ^ (3 * m) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (1 + Real.log (X : ℝ)) ^ (3 * m) := by ring
  have h2 : (24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (1 + Real.log (X : ℝ)) ^ (3 * m) ≤
      C_win * (H₀ : ℝ) * (logScale Z : ℝ) ^ (3 * m) := by
    have hmul := mul_le_mul_of_nonneg_left hls_pow
      (show 0 ≤ (24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (2 : ℝ) ^ (3 * m) by positivity)
    dsimp [C_win]
    have hlhs : (24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (2 : ℝ) ^ (3 * m) *
        ((1 + Real.log (X : ℝ)) ^ (3 * m) / (2 : ℝ) ^ (3 * m)) =
        (24 * (1 + 4 * Real.pi) * 288 ^ 2) * (H₀ : ℝ) * (1 + Real.log (X : ℝ)) ^ (3 * m) := by
      field_simp
    rw [hlhs] at hmul
    convert hmul using 1
    ring
  exact h1.trans h2

/-- Covering `[X - H, X]` by subwindows of length `win11 Z` for `X^(1/3) ≤ H < X^(1/2)`. -/
theorem main_short_window_ap (B A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X →
      ∀ a b q : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      a < q → b < q → a.Coprime q → b.Coprime q →
      (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) → (X : ℝ) ^ (1 / 3 : ℝ) ≤ (H : ℝ) →
      (({n ∈ Finset.Icc (X - H) X |
          Even n ∧ n % q = (a + b) % q ∧
          ¬ (0 : ℕ) < ({p ∈ Finset.range (n + 1) |
            Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}).card}).card : ℝ) ≤
        C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  obtain ⟨C_win, hC_win_pos, X_win, hwin⟩ := ap_single_window_bound B A
  -- Asymptotic real conditions on `X` for the window reduction.
  have hcov_ev : ∀ᶠ X : ℝ in atTop,
      (2 : ℝ) ≤ X ^ (8 / 11 : ℝ) ∧
      X ^ (8 / 11 : ℝ) / 2 ≤ X / 12 - 1 ∧
      X ^ (1 / 2 : ℝ) ≤ X / 4 - 1 := by
    have h1 := eventually_polylog_le_rpow 2 0 (by norm_num : (0 : ℝ) < 8 / 11)
    have h2 := eventually_polylog_le_rpow 24 0 (by norm_num : (0 : ℝ) < 3 / 11)
    have h3 := eventually_polylog_le_rpow 8 0 (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h1, h2, h3, eventually_ge_atTop (1000 : ℝ)] with X h1 h2 h3 hX
    have hXp : 0 < X := by linarith
    simp only [pow_zero, mul_one] at h1 h2 h3
    refine ⟨h1, ?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hXp.le (8 / 11 : ℝ))
      rw [← Real.rpow_add hXp] at hm
      norm_num only [show (8 / 11 : ℝ) + 3 / 11 = 1 by norm_num, Real.rpow_one] at hm
      linarith
    · have hm := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hXp.le (1 / 2 : ℝ))
      rw [← Real.rpow_add hXp] at hm
      norm_num only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hm
      linarith
  obtain ⟨X_cov, hX_cov⟩ := eventually_atTop.mp hcov_ev
  obtain ⟨N_cov, hN_cov⟩ := exists_nat_ge (max X_cov 100000)
  refine ⟨2 * C_win, by positivity, max X_win N_cov, ?_⟩
  intro X H hX hHX a b q hq1 hqB ha hb hcop_a hcop_b hH_hi hH_lo
  have hX_win : X_win ≤ X := (le_max_left _ _).trans hX
  have hX_covR : max X_cov 100000 ≤ (X : ℝ) := hN_cov.trans (by exact_mod_cast ((le_max_right _ _).trans hX))
  have hX100k : (100000 : ℝ) ≤ (X : ℝ) := (le_max_right _ _).trans hX_covR
  have hX100kN : 100000 ≤ X := by exact_mod_cast hX100k
  have hXp : (0 : ℝ) < (X : ℝ) := by linarith
  obtain ⟨hX8_ge2, hX8_le_12, hX2_le_4⟩ := hX_cov (X : ℝ) ((le_max_left _ _).trans hX_covR)
  have hH_lt_X4 : H ≤ X / 4 := by
    have h1 : (H : ℝ) < (X : ℝ) / 4 - 1 := lt_of_lt_of_le hH_hi hX2_le_4
    have h2 : (X : ℝ) / 4 - 1 ≤ ((X / 4 : ℕ) : ℝ) := by
      have : X < 4 * (X / 4 + 1) := Nat.lt_mul_div_succ X (by norm_num)
      have hR : (X : ℝ) < 4 * (((X / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have h3 : (H : ℝ) ≤ ((X / 4 : ℕ) : ℝ) := by linarith
    exact_mod_cast h3
  -- Choose scale `Z := min ⌊H^(24/11)⌋₊ (X / 12)` and subwindow length `H₀ := win11 Z`.
  let Z : ℕ := min ⌊(H : ℝ) ^ (24 / 11 : ℝ)⌋₊ (X / 12)
  let H₀ : ℕ := win11 Z
  have hZ_hi : Z ≤ X / 12 := Nat.min_le_right _ _
  have hZ_lo : (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ (Z : ℝ) := by
    dsimp [Z]
    rw [Nat.cast_min]
    apply le_min
    · have hHpow : (X : ℝ) ^ (8 / 11 : ℝ) ≤ (H : ℝ) ^ (24 / 11 : ℝ) := by
        calc
          (X : ℝ) ^ (8 / 11 : ℝ) = ((X : ℝ) ^ (1 / 3 : ℝ)) ^ (24 / 11 : ℝ) := by
            rw [← Real.rpow_mul hXp.le]; norm_num
          _ ≤ (H : ℝ) ^ (24 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hH_lo (by norm_num)
      have hfl := Nat.lt_floor_add_one ((H : ℝ) ^ (24 / 11 : ℝ))
      linarith only [hHpow, hfl, hX8_ge2]
    · have hdiv : (X : ℝ) / 12 - 1 ≤ ((X / 12 : ℕ) : ℝ) := by
        have : X < 12 * (X / 12 + 1) := Nat.lt_mul_div_succ X (by norm_num)
        have hR : (X : ℝ) < 12 * (((X / 12 : ℕ) : ℝ) + 1) := by exact_mod_cast this
        linarith
      linarith only [hX8_le_12, hdiv]
  have hZ_ge_16 : 16 ≤ Z := by
    have h1 : (16 : ℝ) ≤ (Z : ℝ) := by
      have h16 : (32 : ℝ) ≤ (X : ℝ) ^ (8 / 11 : ℝ) := by
        calc
          (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (16 * (8 / 11 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (16 : ℝ)) ^ (8 / 11 : ℝ) := Real.rpow_mul (by norm_num) 16 (8 / 11)
          _ = (65536 : ℝ) ^ (8 / 11 : ℝ) := by norm_num
          _ ≤ (X : ℝ) ^ (8 / 11 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      linarith only [h16, hZ_lo]
    exact_mod_cast h1
  have hH₀_pos : 0 < H₀ := by
    have hlo := (win11_bounds hZ_ge_16).1
    have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ (11 / 24 : ℝ) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (4 * (11 / 24 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (4 : ℝ)) ^ (11 / 24 : ℝ) := Real.rpow_mul (by norm_num) 4 (11 / 24)
        _ = (16 : ℝ) ^ (11 / 24 : ℝ) := by norm_num
    have hZ11 : (2 : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) :=
      h16.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hZ_ge_16) (by norm_num))
    have h1 : (1 : ℝ) ≤ (H₀ : ℝ) := by dsimp [H₀]; linarith only [hlo, hZ11]
    have : 0 < (H₀ : ℝ) := by linarith
    exact_mod_cast this
  have hH₀_le_H : H₀ ≤ H := by
    have hZ_le_fl : Z ≤ ⌊(H : ℝ) ^ (24 / 11 : ℝ)⌋₊ := Nat.min_le_left _ _
    have hZ_le_Hp : (Z : ℝ) ≤ (H : ℝ) ^ (24 / 11 : ℝ) :=
      (by exact_mod_cast hZ_le_fl : (Z : ℝ) ≤ (⌊(H : ℝ) ^ (24 / 11 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hH₀_R : (H₀ : ℝ) ≤ (H : ℝ) := by
      calc
        (H₀ : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) := (win11_bounds hZ_ge_16).2
        _ ≤ ((H : ℝ) ^ (24 / 11 : ℝ)) ^ (11 / 24 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hZ_le_Hp (by norm_num)
        _ = (H : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    exact_mod_cast hH₀_R
  -- Cover `Icc (X - H) X` by `k := H / H₀ + 1` subwindows `Icc (y_of j - H₀) (y_of j)`.
  let P (n : ℕ) : Prop :=
    Even n ∧ n % q = (a + b) % q ∧
    ¬ (0 : ℕ) < ({p ∈ Finset.range (n + 1) |
      Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}).card
  let k : ℕ := H / H₀ + 1
  let y_of (j : ℕ) : ℕ := if j < H / H₀ then X - j * H₀ else (X - H) + H₀
  have hcover : {n ∈ Finset.Icc (X - H) X | P n} ⊆
      (Finset.range k).biUnion (fun j => {n ∈ Finset.Icc (y_of j - H₀) (y_of j) | P n}) := by
    intro n hn
    obtain ⟨hn_icc, hPn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
    rw [Finset.mem_biUnion]
    by_cases hlow : n ≤ (X - H) + H₀
    · refine ⟨H / H₀, Finset.mem_range.mpr (by dsimp [k]; omega), Finset.mem_filter.mpr ⟨?_, hPn⟩⟩
      have hy : y_of (H / H₀) = (X - H) + H₀ := by simp [y_of]
      rw [hy, Finset.mem_Icc]
      omega
    · let j : ℕ := (X - n) / H₀
      have hXn_lt : X - n < H - H₀ := by omega
      have hj_mul_le : j * H₀ ≤ X - n := Nat.div_mul_le_self (X - n) H₀
      have hlt_j1 : X - n < (j + 1) * H₀ := by
        have := Nat.lt_mul_div_succ (X - n) hH₀_pos
        rw [Nat.mul_comm] at this
        exact this
      have hj_lt : j < H / H₀ := by
        have h1 : (j + 1) * H₀ ≤ H := by
          rw [Nat.add_mul, one_mul]
          omega
        have h2 : j + 1 ≤ H / H₀ := (Nat.le_div_iff_mul_le hH₀_pos).mpr h1
        omega
      refine ⟨j, Finset.mem_range.mpr (by dsimp [k]; omega), Finset.mem_filter.mpr ⟨?_, hPn⟩⟩
      have hy : y_of j = X - j * H₀ := ite_eq_left hj_lt
      rw [hy, Finset.mem_Icc]
      rw [Nat.add_mul, one_mul] at hlt_j1
      omega
  have hy_bounds (j : ℕ) (hj : j ∈ Finset.range k) : 3 * X / 4 ≤ y_of j ∧ y_of j ≤ X := by
    dsimp [y_of]
    split_ifs with hlt
    · have h1 : j * H₀ ≤ (H / H₀) * H₀ := Nat.mul_le_mul_right H₀ hlt.le
      have h2 : (H / H₀) * H₀ ≤ H := Nat.div_mul_le_self H H₀
      omega
    · omega
  have hcard_le : (({n ∈ Finset.Icc (X - H) X | P n}).card : ℝ) ≤
      ∑ j ∈ Finset.range k, (({n ∈ Finset.Icc (y_of j - H₀) (y_of j) | P n}).card : ℝ) := by
    have hnat : ({n ∈ Finset.Icc (X - H) X | P n}).card ≤
        ∑ j ∈ Finset.range k, ({n ∈ Finset.Icc (y_of j - H₀) (y_of j) | P n}).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_le :
      (∑ j ∈ Finset.range k, (({n ∈ Finset.Icc (y_of j - H₀) (y_of j) | P n}).card : ℝ)) ≤
      (k : ℝ) * (C_win * (H₀ : ℝ) / (1 + Real.log (X : ℝ)) ^ A) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, (C_win * (H₀ : ℝ) / (1 + Real.log (X : ℝ)) ^ A) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hy1, hy2⟩ := hy_bounds j hj
        exact hwin X hX_win Z (y_of j) q a b hZ_lo hZ_hi hy1 hy2 hq1 hqB ha hb hcop_a hcop_b
      _ = (k : ℝ) * (C_win * (H₀ : ℝ) / (1 + Real.log (X : ℝ)) ^ A) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hkH₀ : (k : ℝ) * (H₀ : ℝ) ≤ 2 * (H : ℝ) := by
    have hnat : k * H₀ ≤ 2 * H := by
      dsimp [k]
      rw [Nat.add_mul, one_mul]
      have h1 : (H / H₀) * H₀ ≤ H := Nat.div_mul_le_self H H₀
      omega
    exact_mod_cast hnat
  have h1L_pos : 0 < 1 + Real.log (X : ℝ) := by
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
    linarith
  refine hcard_le.trans (hsum_le.trans ?_)
  calc
    (k : ℝ) * (C_win * (H₀ : ℝ) / (1 + Real.log (X : ℝ)) ^ A)
        = (C_win * ((k : ℝ) * (H₀ : ℝ))) / (1 + Real.log (X : ℝ)) ^ A := by ring
    _ ≤ (C_win * (2 * (H : ℝ))) / (1 + Real.log (X : ℝ)) ^ A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkH₀ hC_win_pos.le) (by positivity)
    _ = (2 * C_win) * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by ring

end BilinearBesselAndMainTheorem

end Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux

end

theorem Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2 :
    ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑x7 : ℝ) ^ (1 / 3 : ℝ) ≤ (↑x8 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4 := by
  intro x1 _x2 _hx2 x4
  obtain ⟨C, hC, X₀, hmain⟩ :=
    Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux.BilinearBesselAndMainTheorem.main_short_window_ap x1 x4
  exact ⟨C, hC, X₀, fun x7 x8 hx7 hx8 _ x12 x13 x14 hq1 hqB ha hb hca hcb hhi hlo =>
    hmain x7 x8 hx7 hx8 x12 x13 x14 hq1 hqB ha hb hca hcb hhi hlo⟩

