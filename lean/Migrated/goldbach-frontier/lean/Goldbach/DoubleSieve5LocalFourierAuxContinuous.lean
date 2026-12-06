import Goldbach.DoubleSieve5Defs
import Goldbach.MajorArcSqrtAuxOscillatory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Oscillation in a continuous smooth coordinate of the principal product. -/

namespace Goldbach.DoubleSieve5LocalFourier

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- A continuous smooth side gains the geometric factor `1 / (1 + D |β|)` on every
subinterval of its dyad. This applies with a different interval for each fixed outer tuple. -/
theorem continuous_smooth_interval (useLog : Bool) {D l r M : ℝ} (hD : 0 < D) (hl : D ≤ l)
    (hlr : l ≤ r) (hr : r ≤ 2 * D) (hM : 1 ≤ M)
    (hweight : ∀ u ∈ Icc l r, ‖DS5Plan.smooth useLog u‖ ≤ M) (β : ℝ) :
    ‖∫ u in l..r, DS5Plan.smooth useLog u * e (u * β)‖ ≤ 4 * D * M / (1 + D * |β|) := by
  let w := DS5Plan.smooth useLog
  let I := ‖∫ u in l..r, w u * e (u * β)‖
  have hlen : r - l ≤ D := by linarith
  have hI : I ≤ D * M := by
    calc
      _ ≤ M * |r - l| := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
        rw [norm_mul, norm_e, mul_one]
        exact hweight u (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hlr] using hu)))
      _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.mpr hlr), mul_comm M]; gcongr
  have hI' : I * |β| ≤ 3 * M := by
    by_cases hβ : β = 0
    · simp [hβ]; positivity
    let a : ℂ := ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I
    have haz : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hβ)) Complex.I_ne_zero
    let v (u : ℝ) := e (u * β) / a
    let w' (u : ℝ) : ℂ := if useLog then ((u⁻¹ : ℝ) : ℂ) else 0
    have hpos (u : ℝ) (hu : u ∈ Icc l r) : 0 < u := (hD.trans_le hl).trans_le hu.1
    have hwd (u : ℝ) (hu : u ∈ Icc l r) : HasDerivAt w (w' u) u := by
      cases useLog
      · exact hasDerivAt_const u 1
      · exact (Real.hasDerivAt_log (hpos u hu).ne').ofReal_comp
    have hvd (u : ℝ) : HasDerivAt v (e (u * β)) u := by
      refine ((majorArc_hasDerivAt_twist β u).div_const a).congr_deriv ?_
      change a * e (u * β) / a = _
      field_simp [haz]
    have hwc : ContinuousOn w (Icc l r) := fun u hu => (hwd u hu).continuousAt.continuousWithinAt
    have hvc : Continuous v := continuous_iff_continuousAt.mpr fun u => (hvd u).continuousAt
    have hw'c : ContinuousOn w' (Icc l r) := by
      cases useLog
      · exact continuousOn_const
      · exact Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.inv₀ fun u hu => (hpos u hu).ne')
    have hvn (u : ℝ) : ‖v u‖ ≤ 1 / |β| := by
      have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      dsimp [v, a]
      rw [norm_div, norm_e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      exact one_div_le_one_div_of_le (abs_pos.mpr hβ) (le_mul_of_one_le_left (abs_nonneg _) hπ)
    have hwn (u : ℝ) (hu : u ∈ Icc l r) : ‖w' u‖ ≤ 1 / D := by
      cases useLog
      · simp [w']; positivity
      · rw [show w' u = ((u⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hpos u hu)), ← one_div]
        exact one_div_le_one_div_of_le hD (hl.trans hu.1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := w) (v := v) (u' := w') (v' := fun u => e (u * β))
      (by simpa only [uIcc_of_le hlr] using hwc) hvc.continuousOn
      (fun u hu => hwd u (Ioo_subset_Icc_self (by simpa only [min_eq_left hlr, max_eq_right hlr] using hu)))
      (fun u _ => hvd u) (hw'c.intervalIntegrable_of_Icc hlr)
      ((majorArc_continuous_twist β).intervalIntegrable l r)
    have hbd (u : ℝ) (hu : u ∈ Icc l r) : ‖w u * v u‖ ≤ M * (1 / |β|) := by
      rw [norm_mul]
      exact mul_le_mul (hweight u hu) (hvn u) (norm_nonneg _) (zero_le_one.trans hM)
    have hInt : ‖∫ u in l..r, w' u * v u‖ ≤ 1 / |β| := by
      calc
        _ ≤ (1 / D * (1 / |β|)) * |r - l| := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
          rw [norm_mul]
          exact mul_le_mul (hwn u (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hlr] using hu)))
            (hvn u) (norm_nonneg _) (by positivity))
        _ ≤ (1 / D * (1 / |β|)) * D := by rw [abs_of_nonneg (sub_nonneg.mpr hlr)]; gcongr
        _ = _ := by field_simp [hD.ne', abs_ne_zero.mpr hβ]
    have hB : I ≤ (3 * M) / |β| := by
      dsimp only [I]
      rw [hibp]
      calc
        _ ≤ (‖w r * v r‖ + ‖w l * v l‖) + ‖∫ u in l..r, w' u * v u‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ (M * (1 / |β|) + M * (1 / |β|)) + 1 / |β| :=
          add_le_add (add_le_add (hbd r ⟨hlr, le_rfl⟩) (hbd l ⟨le_rfl, hlr⟩)) hInt
        _ ≤ (M * (1 / |β|) + M * (1 / |β|)) + M * (1 / |β|) := by
          exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hM)
        _ = _ := by ring
    exact (le_div_iff₀ (abs_pos.mpr hβ)).mp hB
  change I ≤ _
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    I * (1 + D * |β|) = I + D * (I * |β|) := by ring
    _ ≤ D * M + D * (3 * M) := add_le_add hI (mul_le_mul_of_nonneg_left hI' hD.le)
    _ = _ := by ring

/-- In a product interval at scale `X`, a continuous integration with multiplier `c`
gains the factor in the assigned chart height. -/
theorem continuous_smooth_product_interval (useLog : Bool) {D l r M X c : ℝ}
    (hD : 0 < D) (hl : D ≤ l) (hlr : l ≤ r) (hr : r ≤ 2 * D) (hM : 1 ≤ M)
    (hweight : ∀ u ∈ Icc l r, ‖DS5Plan.smooth useLog u‖ ≤ M) (hX : 0 ≤ X) (hc : 0 ≤ c)
    (hscale : X ≤ 16 * D * c) (β : ℝ) :
    ‖∫ u in l..r, DS5Plan.smooth useLog u * e (β * (c * u))‖ ≤
      64 * D * M / (1 + X * |β|) := by
  have h := continuous_smooth_interval useLog hD hl hlr hr hM hweight (c * β)
  simp only [abs_mul, abs_of_nonneg hc] at h
  have hphase (u : ℝ) : β * (c * u) = u * (c * β) := by ring
  simp only [hphase]
  apply h.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : 1 + X * |β| ≤ 16 * (1 + D * (c * |β|)) := by
    linarith [mul_le_mul_of_nonneg_right hscale (abs_nonneg β)]
  calc
    _ ≤ (4 * D * M) * (16 * (1 + D * (c * |β|))) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

/-- The continuous part of a smooth side, in the original units of the box. -/
def continuousSide (X d v : ℕ) (D : ℝ) (cut : Set ℝ) (useLog : Bool) (f : ℝ → ℂ) : ℂ :=
  (((Nat.totient v : ℝ) / ((v : ℝ) * d) : ℝ) : ℂ) *
    ∫ u in Ico D (min (2 * D) (x (Y X))) ∩ cut, DS5Plan.smooth useLog u * f u

theorem smooth_weight_le (X : ℕ) (useLog : Bool) {u : ℝ}
    (hu : 1 ≤ u) (hYu : u ≤ x (Y X)) : ‖DS5Plan.smooth useLog u‖ ≤ L X := by
  have hY : x (Y X) = 2 * x X := by simp [Y, x]
  have hXL : 1 ≤ 2 * x X := hu.trans (hYu.trans_eq hY)
  cases useLog
  · simpa [DS5Plan.smooth, L] using Real.log_nonneg hXL
  · simp only [DS5Plan.smooth, if_true, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hu)]
    unfold L
    linarith [Real.log_le_log (zero_lt_one.trans_le hu) (hYu.trans_eq hY)]

theorem smooth_height_le_log (X : ℕ) (hX : 3 ≤ X) : 1 ≤ L X := by
  have hx : 1 ≤ 2 * x X := by unfold x; exact_mod_cast (show 1 ≤ 2 * X by omega)
  unfold L
  linarith [Real.log_nonneg hx]

theorem height_subpower (η : ℝ) (hη : 0 < η) : ∃ M : ℝ, 0 < M ∧
    ∀ X : ℕ, 3 ≤ X → L X ≤ M * x X ^ η := by
  refine ⟨1 + Real.log 2 + 1 / η, by positivity, fun X hX => ?_⟩
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold L
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
  calc
    _ ≤ 1 + Real.log 2 + x X ^ η / η := by
      linarith [Real.log_le_rpow_div (zero_le_one.trans hx) hη]
    _ ≤ (1 + Real.log 2) * x X ^ η + x X ^ η / η :=
      add_le_add (le_mul_of_one_le_right (show 0 ≤ 1 + Real.log 2 by linarith)
        (Real.one_le_rpow hx hη.le)) le_rfl
    _ = _ := by ring

private theorem continuous_clip_bound (X : ℕ) (hX : 3 ≤ X) (useLog : Bool)
    {D l r lo hi : ℝ} (hD : 1 ≤ D) (hlo : x X / 8 ≤ lo) (β c : ℝ) :
    ‖∫ u in Ico D (min (2 * D) (x (Y X))) ∩ Ioc l r,
      DS5Plan.smooth useLog u * (if c * u ∈ Ioc lo hi then e (β * (c * u)) else 0)‖ ≤
      64 * D * L X / (1 + x X * |β|) := by
  let J : Set ℝ := Ico D (min (2 * D) (x (Y X))) ∩ Ioc l r
  let P : Set ℝ := (fun u : ℝ => c * u) ⁻¹' Ioc lo hi
  let f (u : ℝ) := DS5Plan.smooth useLog u * e (β * (c * u))
  have hXp : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hLX : 0 ≤ L X := zero_le_one.trans (smooth_height_le_log X hX)
  have hP : MeasurableSet P := (measurable_const.mul measurable_id) measurableSet_Ioc
  have hfun : (fun u : ℝ => DS5Plan.smooth useLog u *
      (if c * u ∈ Ioc lo hi then e (β * (c * u)) else 0)) = P.indicator f := by
    funext u
    by_cases hu : c * u ∈ Ioc lo hi <;> simp [P, f, hu]
  rw [hfun, setIntegral_indicator hP]
  by_cases hc : 0 < c
  · let a := max (max D l) (lo / c)
    let b := min (min (min (2 * D) (x (Y X))) r) (hi / c)
    have hP' : P = Ioc (lo / c) (hi / c) := by
      ext u
      simp only [P, mem_preimage, mem_Ioc]
      rw [div_lt_iff₀ hc, le_div_iff₀ hc, mul_comm u c]
    have hset : (J ∩ P : Set ℝ) =ᵐ[volume] Ioc a b := by
      rw [hP']
      have hDae : Ico D (min (2 * D) (x (Y X))) =ᵐ[volume]
          Ioc D (min (2 * D) (x (Y X))) := Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm
      have h := ae_eq_set_inter (ae_eq_set_inter hDae (ae_eq_refl (Ioc l r)))
        (ae_eq_refl (Ioc (lo / c) (hi / c)))
      simpa only [J, a, b, Set.Ioc_inter_Ioc] using h
    rw [setIntegral_congr_set hset]
    by_cases hab : a < b
    · rw [← intervalIntegral.integral_of_le hab.le]
      have haD : D ≤ a := (le_max_left D l).trans (le_max_left _ _)
      have hD2 : b ≤ min (2 * D) (x (Y X)) := (min_le_left _ _).trans (min_le_left _ _)
      have haL : lo / c ≤ a := le_max_right _ _
      have hscale : x X ≤ 16 * D * c := by
        have haL' := (div_le_iff₀ hc).mp haL
        have ha2 : a ≤ 2 * D := hab.le.trans (hD2.trans (min_le_left _ _))
        linarith [mul_le_mul_of_nonneg_right ha2 hc.le]
      exact continuous_smooth_product_interval useLog hD' haD hab.le (hD2.trans (min_le_left _ _))
        (smooth_height_le_log X hX) (fun u hu => smooth_weight_le X useLog
          (hD.trans (haD.trans hu.1)) (hu.2.trans (hD2.trans (min_le_right _ _))))
        hXp.le hc.le hscale β
    · rw [Ioc_eq_empty hab, setIntegral_empty, norm_zero]
      positivity
  · have h0 : J ∩ P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hj : u ∈ J := hu.1
      have hp : c * u ∈ Ioc lo hi := hu.2
      have hpos : 0 ≤ u := hD'.le.trans hj.1.1
      have hcu : c * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) hpos
      linarith [hp.1]
    rw [h0, setIntegral_empty, norm_zero]
    positivity

/-- For a frozen box fiber, clipping by the product interval gives the full arc-height decay
and the density supplies the factor (1/d). -/
theorem continuousSide_product_bound (X d v : ℕ) (hX : 3 ≤ X) (hd : 0 < d)
    (useLog : Bool) {D l r lo hi : ℝ} (hD : 1 ≤ D) (hlo : x X / 8 ≤ lo) (β c : ℝ) :
    ‖continuousSide X d v D (Ioc l r) useLog
        (fun u => if c * u ∈ Ioc lo hi then e (β * (c * u)) else 0)‖ ≤
      64 * (D / d) * L X / (1 + x X * |β|) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hXp : 0 ≤ x X := by unfold x; positivity
  have hv : (Nat.totient v : ℝ) / ((v : ℝ) * d) ≤ 1 / (d : ℝ) := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hd'.le
    by_cases hv : v = 0
    · simp [hv]
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hv)).mpr
      (by exact_mod_cast Nat.totient_le v)
  unfold continuousSide
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1 / (d : ℝ)) * (64 * D * L X / (1 + x X * |β|)) :=
      mul_le_mul hv (continuous_clip_bound X hX useLog hD hlo β c) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end

end Goldbach.DoubleSieve5LocalFourier
