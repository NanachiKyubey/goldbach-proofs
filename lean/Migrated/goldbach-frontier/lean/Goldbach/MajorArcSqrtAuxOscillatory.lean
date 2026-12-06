import Goldbach.MajorArcGRHAux

/-!
# Twisted zero integrals

Write the derivative of `x^ρ e(xβ)` as `(1/2 + iD) x^(ρ-1) e(xβ)`,
where `D = ρ.im + 2πβx`. Integration by parts with `-iD/(δ² + D²)`
handles both the stationary range (take `δ = √|ρ.im|`) and the range
where `D` stays away from zero (take `δ = 0`).
-/

namespace Goldbach

open Complex MeasureTheory Set
open scoped Interval

theorem majorArc_hasDerivAt_twist (β x : ℝ) :
    HasDerivAt (fun t : ℝ => e (t * β))
      ((((2 * Real.pi * β : ℝ) : ℂ) * I) * e (x * β)) x := by
  have he (t : ℝ) : Complex.exp (((2 * Real.pi * β * t : ℝ) : ℂ) * I) = e (t * β) := by
    unfold e
    push_cast
    congr 1
    ring
  have h := ((((hasDerivAt_id x).const_mul (2 * Real.pi * β)).ofReal_comp).mul_const I).cexp
  simpa only [id_eq, mul_one, he, mul_comm (e (x * β))] using h

theorem majorArc_continuous_twist (β : ℝ) : Continuous (fun t : ℝ => e (t * β)) :=
  continuous_iff_continuousAt.mpr fun t => (majorArc_hasDerivAt_twist β t).continuousAt

private theorem critical_ne_zero {ρ : ℂ} (hρ : ρ.re = 1 / 2) : ρ ≠ 0 := by
  rintro rfl
  norm_num at hρ

private theorem critical_norm {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖ρ‖ ≤ 1 / 2 + |ρ.im| := by
  simpa [hρ, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] using
    Complex.norm_le_abs_re_add_abs_im ρ

private theorem norm_zero_integrand {ρ : ℂ} (hρ : ρ.re = 1 / 2) {x : ℝ}
    (hx : 0 < x) (β : ℝ) :
    ‖(x : ℂ) ^ (ρ - 1) * e (x * β)‖ = 1 / Real.sqrt x := by
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one,
    norm_mul, norm_div, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, hρ, ← Real.sqrt_eq_rpow]
  exact (div_eq_div_iff hx.ne' (Real.sqrt_pos.2 hx).ne').2 (by
    rw [Real.mul_self_sqrt hx.le, one_mul])

private theorem hasDerivAt_twisted_zero {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    {x : ℝ} (hx : 0 < x) (β : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ ρ * e (t * β))
      (((x : ℂ) ^ (ρ - 1) * e (x * β)) *
        (1 / 2 + ((ρ.im + (2 * Real.pi * β) * x : ℝ) : ℂ) * I)) x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  refine ((hasDerivAt_ofReal_cpow_const hx.ne' (critical_ne_zero hρ)).mul
    (majorArc_hasDerivAt_twist β x)).congr_deriv ?_
  rw [Complex.cpow_sub _ _ hxC, Complex.cpow_one]
  have hrepr : (1 / 2 : ℂ) + (ρ.im : ℂ) * I = ρ := by
    simpa [hρ] using Complex.re_add_im ρ
  push_cast
  rw [show (1 / 2 : ℂ) + ((ρ.im : ℂ) + (2 * (Real.pi : ℂ) * (β : ℂ)) * (x : ℂ)) * I =
      (1 / 2 + (ρ.im : ℂ) * I) + (2 * (Real.pi : ℂ) * β) * x * I by ring, hrepr]
  field_simp

theorem majorArc_continuousOn_zero_integrand (ρ : ℂ) (β : ℝ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ (ρ - 1) * e (x * β)) (Ioi 0) := by
  refine ContinuousOn.mul ?_ (majorArc_continuous_twist β).continuousOn
  intro x hx
  have hx' : x ≠ 0 := (mem_Ioi.mp hx).ne'
  by_cases h : ρ - 1 = 0
  · simp only [h, Complex.cpow_zero]
    exact continuousWithinAt_const
  · exact (hasDerivAt_ofReal_cpow_const hx' h).continuousAt.continuousWithinAt

private theorem reciprocal_integral_bound {X Y γ w delta : ℝ} (hdelta : 0 < delta)
    (hw : w ≠ 0) :
    (∫ x in X..Y, |w| / (delta ^ 2 + (γ + w * x) ^ 2)) ≤ 4 / delta := by
  let D (x : ℝ) := γ + w * x
  let P (x : ℝ) := (|w| / w / delta) * Real.arctan (D x / delta)
  have hd (x : ℝ) : HasDerivAt D w x := by
    simpa [D] using ((hasDerivAt_id x).const_mul w).const_add γ
  have hp (x : ℝ) : HasDerivAt P (|w| / (delta ^ 2 + D x ^ 2)) x := by
    have h := (((hd x).div_const delta).arctan).const_mul (|w| / w / delta)
    refine h.congr_deriv ?_
    have hpos : 0 < delta ^ 2 + D x ^ 2 := by positivity
    have hone : 0 < 1 + (D x / delta) ^ 2 := by positivity
    field_simp [hdelta.ne', hw, hpos.ne', hone.ne']
  have hD : Continuous D := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hdencont : Continuous (fun x : ℝ => delta ^ 2 + D x ^ 2) :=
    continuous_const.add (hD.pow 2)
  have hc : Continuous (fun x : ℝ => |w| / (delta ^ 2 + D x ^ 2)) :=
    continuous_const.div hdencont (fun x => (show 0 < delta ^ 2 + D x ^ 2 by positivity).ne')
  change (∫ x in X..Y, |w| / (delta ^ 2 + D x ^ 2)) ≤ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x) (hc.intervalIntegrable X Y)]
  have hb (x : ℝ) : |P x| ≤ 2 / delta := by
    have hangle : |Real.arctan (D x / delta)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (D x / delta), Real.pi_lt_four],
        by linarith [Real.arctan_lt_pi_div_two (D x / delta), Real.pi_lt_four]⟩
    dsimp [P]
    rw [abs_mul, abs_div, abs_div, abs_abs, div_self (abs_ne_zero.mpr hw), abs_of_pos hdelta]
    calc
      _ ≤ 1 / delta * 2 := mul_le_mul_of_nonneg_left hangle (by positivity)
      _ = _ := by ring
  calc
    P Y - P X = P Y + (-P X) := sub_eq_add_neg _ _
    _ ≤ 2 / delta + 2 / delta :=
      add_le_add ((le_abs_self _).trans (hb Y)) ((neg_le_abs _).trans (hb X))
    _ = _ := by ring

/-- An integration by parts estimate with a regularized reciprocal of the phase derivative. -/
private theorem regularized_integral_bound {ρ : ℂ} (hρ : ρ.re = 1 / 2) (β : ℝ)
    {X Y delta c : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hY : Y ≤ 2 * X) :
    let w := 2 * Real.pi * β
    let D (x : ℝ) := ρ.im + w * x
    let den (x : ℝ) := delta ^ 2 + D x ^ 2
    (∀ x ∈ Icc X Y, 0 < den x) →
    (∀ x ∈ Icc X Y, |D x / den x| ≤ c) →
    ‖∫ x in X..Y, (x : ℂ) ^ (ρ - 1) * e (x * β)‖ ≤
      5 * Real.sqrt X * c + 2 * Real.sqrt X * (∫ x in X..Y, |w| / den x) +
        (∫ x in X..Y, delta ^ 2 / den x) / Real.sqrt X := by
  dsimp only
  let w := 2 * Real.pi * β
  let D (x : ℝ) := ρ.im + w * x
  let den (x : ℝ) := delta ^ 2 + D x ^ 2
  intro hden hc
  change (∀ x ∈ Icc X Y, 0 < den x) at hden
  change (∀ x ∈ Icc X Y, |D x / den x| ≤ c) at hc
  change ‖∫ x in X..Y, (x : ℂ) ^ (ρ - 1) * e (x * β)‖ ≤
    5 * Real.sqrt X * c + 2 * Real.sqrt X * (∫ x in X..Y, |w| / den x) +
      (∫ x in X..Y, delta ^ 2 / den x) / Real.sqrt X
  let F (x : ℝ) := (x : ℂ) ^ ρ * e (x * β)
  let g (x : ℝ) := (x : ℂ) ^ (ρ - 1) * e (x * β)
  let F' (x : ℝ) := g x * (1 / 2 + (D x : ℂ) * I)
  let b (x : ℝ) := D x / den x
  let b' (x : ℝ) := w * (delta ^ 2 - D x ^ 2) / den x ^ 2
  let A (x : ℝ) := -I * (b x : ℂ)
  let A' (x : ℝ) := -I * (b' x : ℂ)
  let J (x : ℝ) := |w| / den x
  let B (x : ℝ) := delta ^ 2 / den x
  have hs := Real.sqrt_pos.2 hX
  have hs2 := Real.mul_self_sqrt hX.le
  have hu (x : ℝ) (hx : x ∈ Icc X Y) : 0 < x := hX.trans_le hx.1
  have hsqrt (x : ℝ) (hx : x ∈ Icc X Y) : Real.sqrt x ≤ 2 * Real.sqrt X := by
    apply (Real.sqrt_le_left (by positivity)).2
    calc
      x ≤ 2 * X := hx.2.trans hY
      _ ≤ (2 * Real.sqrt X) ^ 2 := by nlinarith only [Real.sq_sqrt hX.le]
  have hF (x : ℝ) (hx : x ∈ Icc X Y) : ‖F x‖ = Real.sqrt x := by
    dsimp [F]
    rw [norm_mul, norm_e, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos (hu x hx),
      hρ, ← Real.sqrt_eq_rpow]
  have hg (x : ℝ) (hx : x ∈ Icc X Y) : ‖g x‖ ≤ 1 / Real.sqrt X := by
    rw [show g x = (x : ℂ) ^ (ρ - 1) * e (x * β) from rfl, norm_zero_integrand hρ (hu x hx)]
    exact one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt hx.1)
  have hA (x : ℝ) (hx : x ∈ Icc X Y) : ‖A x‖ ≤ c := by
    simpa only [A, b, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] using hc x hx
  have hA' (x : ℝ) (hx : x ∈ Icc X Y) : ‖A' x‖ ≤ J x := by
    simp only [A', b', J, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos (hden x hx) 2)]
    have h : |delta ^ 2 - D x ^ 2| ≤ den x := by
      apply abs_le.2
      dsimp [den]
      constructor <;> nlinarith only [sq_nonneg delta, sq_nonneg (D x)]
    calc
      _ ≤ |w| * den x / den x ^ 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (by positivity)
      _ = _ := by field_simp
  have hJ (x : ℝ) : 0 ≤ J x := by dsimp [J, den]; positivity
  have hB (x : ℝ) : 0 ≤ B x := by dsimp [B, den]; positivity
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc X ⟨le_rfl, hXY⟩)
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hdencont : Continuous den := by dsimp [den]; fun_prop
  have hJcont : ContinuousOn J (Icc X Y) :=
    continuousOn_const.div hdencont.continuousOn (fun x hx => (hden x hx).ne')
  have hBcont : ContinuousOn B (Icc X Y) :=
    continuousOn_const.div hdencont.continuousOn (fun x hx => (hden x hx).ne')
  have hFderiv (x : ℝ) (hx : x ∈ Icc X Y) : HasDerivAt F (F' x) x :=
    hasDerivAt_twisted_zero hρ (hu x hx) β
  have hAderiv (x : ℝ) (hx : x ∈ Icc X Y) : HasDerivAt A (A' x) x := by
    have hD' : HasDerivAt D w x := by
      simpa [D] using ((hasDerivAt_id x).const_mul w).const_add ρ.im
    have hden' := (hD'.pow 2).const_add (delta ^ 2)
    have hb' : HasDerivAt b (b' x) x := by
      refine (hD'.div hden' (hden x hx).ne').congr_deriv ?_
      change (w * den x - D x * (2 * D x ^ (2 - 1 : ℕ) * w)) / den x ^ 2 = b' x
      unfold b'
      congr 1
      dsimp [den]
      ring
    exact hb'.ofReal_comp.const_mul (-I)
  have hgcont : ContinuousOn g (Icc X Y) :=
    (majorArc_continuousOn_zero_integrand ρ β).mono fun x hx => hu x hx
  have hF'cont : ContinuousOn F' (Icc X Y) := by dsimp [F']; fun_prop
  have hA'cont : ContinuousOn A' (Icc X Y) := by
    have hdenpow : ContinuousOn (fun x => den x ^ 2) (Icc X Y) :=
      (hdencont.pow 2).continuousOn
    have hnum : Continuous (fun x : ℝ => w * (delta ^ 2 - D x ^ 2)) :=
      continuous_const.mul (continuous_const.sub (hD.pow 2))
    have hden_ne (x : ℝ) (hx : x ∈ Icc X Y) : den x ^ 2 ≠ 0 :=
      pow_ne_zero 2 (hden x hx).ne'
    have hquot : ContinuousOn b' (Icc X Y) := hnum.continuousOn.div hdenpow hden_ne
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hquot)
  have hFcont : ContinuousOn F (Icc X Y) :=
    fun x hx => (hFderiv x hx).continuousAt.continuousWithinAt
  have hAcont : ContinuousOn A (Icc X Y) :=
    fun x hx => (hAderiv x hx).continuousAt.continuousWithinAt
  have hip : (∫ x in X..Y, A x * F' x) = A Y * F Y - A X * F X -
      ∫ x in X..Y, A' x * F x := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul
    · rwa [uIcc_of_le hXY]
    · rwa [uIcc_of_le hXY]
    · exact hA'cont.intervalIntegrable_of_Icc hXY
    · exact hF'cont.intervalIntegrable_of_Icc hXY
  have hJbd : ‖∫ x in X..Y, A' x * F x‖ ≤ 2 * Real.sqrt X * ∫ x in X..Y, J x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hXY
      (Filter.Eventually.of_forall fun x hx => ?_)
      ((continuousOn_const.mul hJcont).intervalIntegrable_of_Icc hXY)
    have hx' := Ioc_subset_Icc_self hx
    rw [norm_mul, hF x hx', mul_comm (2 * Real.sqrt X)]
    exact mul_le_mul (hA' x hx') (hsqrt x hx') (Real.sqrt_nonneg _) (hJ x)
  have hpoint (x : ℝ) (hx : x ∈ Icc X Y) :
      ‖g x - A x * F' x‖ ≤ (B x + c / 2) / Real.sqrt X := by
    have heq : g x - A x * F' x = g x * ((B x : ℂ) + I * (b x : ℂ) / 2) := by
      have hr : 1 - b x * D x = B x := by
        dsimp only [b, B]
        field_simp [(hden x hx).ne']
        simp only [den]
        ring
      have hrel := congrArg (fun y : ℝ => (y : ℂ)) hr
      push_cast at hrel
      dsimp only [A, F']
      rw [← hrel]
      linear_combination g x * (b x : ℂ) * (D x : ℂ) * Complex.I_sq
    rw [heq, norm_mul, show (B x + c / 2) / Real.sqrt X =
      (1 / Real.sqrt X) * (B x + c / 2) by ring]
    refine mul_le_mul (hg x hx) ?_ (norm_nonneg _) (by positivity : 0 ≤ 1 / Real.sqrt X)
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hB x), norm_div, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    exact div_le_div_of_nonneg_right (hc x hx) (by norm_num : (0 : ℝ) ≤ 2)
  have hRes : ‖∫ x in X..Y, g x - A x * F' x‖ ≤
      (∫ x in X..Y, B x) / Real.sqrt X + (Real.sqrt X * c) / 2 := by
    have haux := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun x => g x - A x * F' x) hXY
      (Filter.Eventually.of_forall fun x hx => hpoint x (Ioc_subset_Icc_self hx))
      (((hBcont.add continuousOn_const).div_const _).intervalIntegrable_of_Icc hXY)
    apply haux.trans
    have hsplit :
        (∫ x in X..Y, (B x + c / 2) / Real.sqrt X) =
          (∫ x in X..Y, B x / Real.sqrt X) + (∫ _x in X..Y, (c / 2) / Real.sqrt X) := by
      simp only [add_div]
      exact intervalIntegral.integral_add ((hBcont.div_const _).intervalIntegrable_of_Icc hXY)
        (continuous_const.intervalIntegrable X Y)
    rw [hsplit, intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul]
    refine add_le_add le_rfl ?_
    have hlen : (Y - X) / Real.sqrt X ≤ Real.sqrt X := by
      apply (div_le_iff₀ hs).2
      rw [hs2]
      linarith
    calc
      _ = ((Y - X) / Real.sqrt X) * (c / 2) := by ring
      _ ≤ Real.sqrt X * (c / 2) := mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = _ := by ring
  have hends (x : ℝ) (hx : x ∈ Icc X Y) : ‖A x * F x‖ ≤ (2 * Real.sqrt X) * c := by
    rw [norm_mul, hF x hx, mul_comm (2 * Real.sqrt X)]
    exact mul_le_mul (hA x hx) (hsqrt x hx) (Real.sqrt_nonneg _) hc0
  have hsplit : (∫ x in X..Y, g x) =
      (∫ x in X..Y, g x - A x * F' x) + (∫ x in X..Y, A x * F' x) := by
    have he := intervalIntegral.integral_sub (μ := volume) (hgcont.intervalIntegrable_of_Icc hXY)
      ((hAcont.mul hF'cont).intervalIntegrable_of_Icc hXY)
    change (∫ x in X..Y, g x - A x * F' x) =
      (∫ x in X..Y, g x) - (∫ x in X..Y, A x * F' x) at he
    rw [he, sub_add_cancel]
  change ‖∫ x in X..Y, g x‖ ≤ _
  rw [hsplit, hip]
  calc
    _ ≤ ‖∫ x in X..Y, g x - A x * F' x‖ +
        (‖A Y * F Y‖ + ‖A X * F X‖ + ‖∫ x in X..Y, A' x * F x‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le (A Y * F Y) (A X * F X)) le_rfl)))
    _ ≤ 5 * Real.sqrt X * c + 2 * Real.sqrt X * (∫ x in X..Y, J x) +
        (∫ x in X..Y, B x) / Real.sqrt X := by
      linarith only [hRes, hJbd, hends X ⟨le_rfl, hXY⟩, hends Y ⟨hXY, le_rfl⟩, mul_nonneg hs.le hc0]

-- Keep the real-variable reciprocal estimates separate from the complex
-- integrand, so the applications below do not have to unfold the phase to
-- synthesize the continuity and interval-integrability arguments.
private theorem zero_regularized_phase_bound {d u : ℝ} (hu : 0 < u) (hd : u ≤ |d|) :
    |d / ((0 : ℝ) ^ 2 + d ^ 2)| ≤ 1 / u := by
  have hdz : d ≠ 0 := abs_pos.mp (hu.trans_le hd)
  have heq : d / d ^ 2 = 1 / d := by
    field_simp [hdz] <;> ring
  rw [zero_pow (two_ne_zero : (2 : ℕ) ≠ 0), zero_add, heq, abs_div, abs_one]
  exact one_div_le_one_div_of_le hu hd

private theorem far_reciprocal_integral_bound {X Y G w : ℝ} {D : ℝ → ℝ}
    (hXY : X ≤ Y) (hlen : Y - X ≤ X) (hG : 0 < G)
    (hfar : 4 * X * |w| ≤ G) (hD : Continuous D)
    (hd : ∀ x ∈ Icc X Y, G / 2 ≤ |D x|) :
    (∫ x in X..Y, |w| / D x ^ 2) ≤ 1 / G := by
  have hhalf : 0 < G / 2 := half_pos hG
  have hz (x : ℝ) (hx : x ∈ Icc X Y) : 0 < D x ^ 2 :=
    sq_pos_of_ne_zero (abs_pos.mp (hhalf.trans_le (hd x hx)))
  have hconst : ContinuousOn (fun _ : ℝ => |w|) (Icc X Y) := continuousOn_const
  have hDsq : ContinuousOn (fun x : ℝ => D x ^ 2) (Icc X Y) := (hD.pow 2).continuousOn
  have hden_ne (x : ℝ) (hx : x ∈ Icc X Y) : D x ^ 2 ≠ 0 := (hz x hx).ne'
  have hu : ContinuousOn (fun x : ℝ => |w| / D x ^ 2) (Icc X Y) :=
    hconst.div hDsq hden_ne
  have huint : IntervalIntegrable (fun x : ℝ => |w| / D x ^ 2) volume X Y :=
    hu.intervalIntegrable_of_Icc hXY
  have hcint : IntervalIntegrable (fun _ : ℝ => |w| / (G / 2) ^ 2) volume X Y :=
    continuous_const.intervalIntegrable X Y
  have hpoint (x : ℝ) (hx : x ∈ Icc X Y) :
      |w| / D x ^ 2 ≤ |w| / (G / 2) ^ 2 := by
    apply div_le_div_of_nonneg_left (abs_nonneg w) (pow_pos hhalf 2)
    rw [← sq_abs (D x)]
    exact pow_le_pow_left₀ hhalf.le (hd x hx) 2
  have hmono := intervalIntegral.integral_mono_on hXY huint hcint hpoint
  calc
    _ ≤ ∫ _x in X..Y, |w| / (G / 2) ^ 2 := hmono
    _ = ((Y - X) * |w|) / (G / 2) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc]
    _ ≤ (G / 4) / (G / 2) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hlen (abs_nonneg w)
      apply div_le_div_of_nonneg_right _ (pow_nonneg hhalf.le 2)
      linarith only [hm, hfar]
    _ = 1 / G := by
      field_simp [hG.ne'] <;> ring

private theorem zero_integral_far_bound {ρ : ℂ} (hρ : ρ.re = 1 / 2) {X Y : ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (hY : Y ≤ 2 * X) (β : ℝ)
    (hG : 0 < |ρ.im|) (hfar : 4 * X * |2 * Real.pi * β| ≤ |ρ.im|) :
    ‖∫ x in X..Y, (x : ℂ) ^ (ρ - 1) * e (x * β)‖ ≤ 12 * Real.sqrt X / |ρ.im| := by
  let w := 2 * Real.pi * β
  let G := |ρ.im|
  let D (x : ℝ) := ρ.im + w * x
  let E := ‖∫ x in X..Y, (x : ℂ) ^ (ρ - 1) * e (x * β)‖
  change E ≤ 12 * Real.sqrt X / G
  change 0 < G at hG
  change 4 * X * |w| ≤ G at hfar
  have hlen : Y - X ≤ X := by linarith only [hY]
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hd (x : ℝ) (hx : x ∈ Icc X Y) : G / 2 ≤ |D x| := by
    have hrev := abs_add_le (D x) (-(w * x))
    have heq : D x + -(w * x) = ρ.im := by dsimp only [D]; ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (hX.le.trans hx.1)] at hrev
    have hm := mul_le_mul_of_nonneg_left (hx.2.trans hY) (abs_nonneg w)
    linarith only [hfar, hm, show G ≤ |D x| + |w| * x from hrev]
  have hden0 (x : ℝ) (hx : x ∈ Icc X Y) : 0 < 0 ^ 2 + D x ^ 2 := by
    have hz : 0 < D x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp ((half_pos hG).trans_le (hd x hx)))
    simpa only [zero_pow (two_ne_zero : (2 : ℕ) ≠ 0), zero_add] using hz
  have hb0 (x : ℝ) (hx : x ∈ Icc X Y) : |D x / (0 ^ 2 + D x ^ 2)| ≤ 2 / G := by
    have hb := zero_regularized_phase_bound (half_pos hG) (hd x hx)
    simpa only [one_div_div] using hb
  have hreg := regularized_integral_bound (ρ := ρ) (X := X) (Y := Y)
    (delta := 0) (c := 2 / G) hρ β hX hXY hY hden0 hb0
  change E ≤ 5 * Real.sqrt X * (2 / G) +
    2 * Real.sqrt X * (∫ x in X..Y, |w| / (0 ^ 2 + D x ^ 2)) +
    (∫ x in X..Y, (0 : ℝ) ^ 2 / (0 ^ 2 + D x ^ 2)) / Real.sqrt X at hreg
  simp only [zero_pow (two_ne_zero : (2 : ℕ) ≠ 0), zero_add, zero_div,
    intervalIntegral.integral_zero, add_zero] at hreg
  have hj := far_reciprocal_integral_bound (X := X) (Y := Y) (w := w) (G := G)
    (D := D) hXY hlen hG hfar hD hd
  have hm := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2 * Real.sqrt X by positivity)
  refine hreg.trans ((add_le_add le_rfl hm).trans_eq ?_)
  ring

private theorem positive_regularized_phase_bound {delta : ℝ} (hdelta : 0 < delta) (d : ℝ) :
    |d / (delta ^ 2 + d ^ 2)| ≤ 1 / delta := by
  have hden : 0 < delta ^ 2 + d ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hdelta 2) (sq_nonneg d)
  rw [abs_div, abs_of_pos hden]
  apply (div_le_div_iff₀ hden hdelta).2
  nlinarith only [sq_nonneg (delta - |d|), sq_abs d, mul_nonneg hdelta.le (abs_nonneg d)]

private theorem scaled_regularized_integral_bound {X Y delta w : ℝ} {D : ℝ → ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (hdelta : 0 < delta) (hD : Continuous D)
    (hscale : delta ^ 2 ≤ 4 * X * |w|)
    (hj : (∫ x in X..Y, |w| / (delta ^ 2 + D x ^ 2)) ≤ 4 / delta) :
    (∫ x in X..Y, delta ^ 2 / (delta ^ 2 + D x ^ 2)) ≤ 4 * X * (4 / delta) := by
  have hdencont : Continuous (fun x : ℝ => delta ^ 2 + D x ^ 2) :=
    continuous_const.add (hD.pow 2)
  have hden_ne (x : ℝ) : delta ^ 2 + D x ^ 2 ≠ 0 :=
    (show 0 < delta ^ 2 + D x ^ 2 by positivity).ne'
  have hjcont : Continuous (fun x : ℝ => |w| / (delta ^ 2 + D x ^ 2)) :=
    continuous_const.div hdencont hden_ne
  have hbcont : Continuous (fun x : ℝ => delta ^ 2 / (delta ^ 2 + D x ^ 2)) :=
    continuous_const.div hdencont hden_ne
  have hbint : IntervalIntegrable (fun x : ℝ => delta ^ 2 / (delta ^ 2 + D x ^ 2)) volume X Y :=
    hbcont.intervalIntegrable X Y
  have hjint : IntervalIntegrable (fun x : ℝ => (4 * X) * (|w| / (delta ^ 2 + D x ^ 2))) volume X Y :=
    (continuous_const.mul hjcont).intervalIntegrable X Y
  have hpoint (x : ℝ) (_hx : x ∈ Icc X Y) :
      delta ^ 2 / (delta ^ 2 + D x ^ 2) ≤ (4 * X) * (|w| / (delta ^ 2 + D x ^ 2)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hscale (add_nonneg (sq_nonneg delta) (sq_nonneg (D x)))
  have hmono := intervalIntegral.integral_mono_on hXY hbint hjint hpoint
  calc
    _ ≤ ∫ x in X..Y, (4 * X) * (|w| / (delta ^ 2 + D x ^ 2)) := hmono
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hj (by positivity)

private theorem zero_integral_near_bound {ρ : ℂ} (hρ : ρ.re = 1 / 2) {X Y : ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (hY : Y ≤ 2 * X) (β : ℝ)
    (hG : 0 < |ρ.im|) (hfar : ¬ 4 * X * |2 * Real.pi * β| ≤ |ρ.im|) :
    ‖∫ x in X..Y, (x : ℂ) ^ (ρ - 1) * e (x * β)‖ ≤ 29 * Real.sqrt X / Real.sqrt |ρ.im| := by
  let w := 2 * Real.pi * β
  let G := |ρ.im|
  let D (x : ℝ) := ρ.im + w * x
  let E := ‖∫ x in X..Y, (x : ℂ) ^ (ρ - 1) * e (x * β)‖
  let delta := Real.sqrt G
  change E ≤ 29 * Real.sqrt X / delta
  change 0 < G at hG
  change ¬ 4 * X * |w| ≤ G at hfar
  have hs := Real.sqrt_pos.2 hX
  have hdelta : 0 < delta := Real.sqrt_pos.2 hG
  have hdelta2 : delta ^ 2 = G := Real.sq_sqrt hG.le
  have hw : w ≠ 0 := by
    intro hw
    apply hfar
    rw [hw, abs_zero, mul_zero]
    exact hG.le
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hj := reciprocal_integral_bound (X := X) (Y := Y) (γ := ρ.im) (w := w) hdelta hw
  change (∫ x in X..Y, |w| / (delta ^ 2 + D x ^ 2)) ≤ _ at hj
  have hden (x : ℝ) (_hx : x ∈ Icc X Y) : 0 < delta ^ 2 + D x ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos hdelta 2) (sq_nonneg (D x))
  have hc (x : ℝ) (_hx : x ∈ Icc X Y) : |D x / (delta ^ 2 + D x ^ 2)| ≤ 1 / delta :=
    positive_regularized_phase_bound hdelta (D x)
  have hreg := regularized_integral_bound (ρ := ρ) (X := X) (Y := Y)
    (delta := delta) (c := 1 / delta) hρ β hX hXY hY hden hc
  change E ≤ 5 * Real.sqrt X * (1 / delta) +
    2 * Real.sqrt X * (∫ x in X..Y, |w| / (delta ^ 2 + D x ^ 2)) +
    (∫ x in X..Y, delta ^ 2 / (delta ^ 2 + D x ^ 2)) / Real.sqrt X at hreg
  have hscale : delta ^ 2 ≤ 4 * X * |w| := by
    rw [hdelta2]
    exact (lt_of_not_ge hfar).le
  have hb := scaled_regularized_integral_bound (X := X) (Y := Y) (w := w) (D := D)
    hX hXY hdelta hD hscale hj
  have hres := div_le_div_of_nonneg_right hb hs.le
  have he : 4 * X * (4 / delta) / Real.sqrt X = 16 * Real.sqrt X / delta := by
    calc
      _ = 16 * (Real.sqrt X * Real.sqrt X) / delta / Real.sqrt X := by
        rw [Real.mul_self_sqrt hX.le]
        ring
      _ = _ := by field_simp [hs.ne', hdelta.ne'] <;> ring
  rw [he] at hres
  have hj' := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2 * Real.sqrt X by positivity)
  exact hreg.trans ((add_le_add (add_le_add le_rfl hj') hres).trans_eq (by ring))

private theorem zero_integral_trivial_bound {ρ : ℂ} (hρ : ρ.re = 1 / 2) {X Y : ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (hY : Y ≤ 2 * X) (β : ℝ) :
    ‖∫ x in X..Y, (x : ℂ) ^ (ρ - 1) * e (x * β)‖ ≤ Real.sqrt X := by
  have hs := Real.sqrt_pos.2 hX
  have hlen : Y - X ≤ X := by linarith only [hY]
  have hpt (x : ℝ) (hx : x ∈ uIoc X Y) :
      ‖(x : ℂ) ^ (ρ - 1) * e (x * β)‖ ≤ 1 / Real.sqrt X := by
    rw [uIoc_of_le hXY] at hx
    rw [norm_zero_integrand hρ (hX.trans hx.1)]
    exact one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt hx.1.le)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := X) (b := Y)
    (C := 1 / Real.sqrt X) (f := fun x : ℝ => (x : ℂ) ^ (ρ - 1) * e (x * β)) hpt
  refine hnorm.trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hXY)]
  calc
    _ = (Y - X) / Real.sqrt X := by ring
    _ ≤ _ := (div_le_iff₀ hs).mpr (by rwa [Real.mul_self_sqrt hX.le])

/-- On a block of ratio at most two, a critical-line zero contributes a reciprocal-height
bound with square-root dependence on the twist. -/
theorem majorArc_zero_integral_le {ρ : ℂ} (hρ : ρ.re = 1 / 2) {X Y : ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (hY : Y ≤ 2 * X) (β : ℝ) :
    ‖∫ x in X..Y, (x : ℂ) ^ (ρ - 1) * e (x * β)‖ ≤
      1000 * Real.sqrt X * Real.sqrt (1 + X * |β|) / ‖ρ‖ := by
  let w := 2 * Real.pi * β
  let G := |ρ.im|
  let S := Real.sqrt (1 + X * |β|)
  let E := ‖∫ x in X..Y, (x : ℂ) ^ (ρ - 1) * e (x * β)‖
  change E ≤ 1000 * Real.sqrt X * S / ‖ρ‖
  have hS : 1 ≤ S := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have hs := Real.sqrt_pos.2 hX
  have hn := norm_pos_iff.mpr (critical_ne_zero hρ)
  have hρn : ‖ρ‖ ≤ 1 / 2 + G := critical_norm hρ
  by_cases hsmall : G ≤ 1
  · have htriv := zero_integral_trivial_bound (ρ := ρ) (X := X) (Y := Y) hρ hX hXY hY β
    change E ≤ Real.sqrt X at htriv
    apply (le_div_iff₀ hn).2
    calc
      _ ≤ Real.sqrt X * 2 := mul_le_mul htriv (by linarith only [hρn, hsmall]) hn.le hs.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hS hs.le, hs.le]
  have hG : 1 < G := lt_of_not_ge hsmall
  have hGpos : 0 < G := zero_lt_one.trans hG
  have hnG : ‖ρ‖ ≤ 2 * G := by linarith only [hρn, hG]
  by_cases hfar : 4 * X * |w| ≤ G
  · have hfar' := zero_integral_far_bound (ρ := ρ) (X := X) (Y := Y) hρ hX hXY hY β hGpos hfar
    change E ≤ 12 * Real.sqrt X / G at hfar'
    apply (le_div_iff₀ hn).2
    calc
      _ ≤ (12 * Real.sqrt X / G) * (2 * G) := mul_le_mul hfar' hnG hn.le (by positivity)
      _ = 24 * Real.sqrt X := by
        field_simp [hGpos.ne'] <;> ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hS hs.le, hs.le]
  · let delta := Real.sqrt G
    have hdelta : 0 < delta := Real.sqrt_pos.2 hGpos
    have hdelta2 : delta ^ 2 = G := Real.sq_sqrt hGpos.le
    have hne' := zero_integral_near_bound (ρ := ρ) (X := X) (Y := Y) hρ hX hXY hY β hGpos hfar
    change E ≤ 29 * Real.sqrt X / delta at hne'
    have hwβ : |w| ≤ 8 * |β| := by
      dsimp [w]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg β)
    have hdeltaS : delta ≤ 6 * S := by
      have h := mul_le_mul_of_nonneg_left hwβ (show 0 ≤ 4 * X by positivity)
      apply le_of_sq_le_sq _ (by positivity : 0 ≤ 6 * S)
      dsimp only [S]
      rw [hdelta2, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [h, lt_of_not_ge hfar, mul_nonneg hX.le (abs_nonneg β)]
    apply (le_div_iff₀ hn).2
    calc
      _ ≤ (29 * Real.sqrt X / delta) * (2 * G) := mul_le_mul hne' hnG hn.le (by positivity)
      _ = 58 * Real.sqrt X * delta := by
        rw [← hdelta2]
        field_simp [hdelta.ne'] <;> ring
      _ ≤ 58 * Real.sqrt X * (6 * S) := mul_le_mul_of_nonneg_left hdeltaS (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hs.le (Real.sqrt_nonneg (1 + X * |β|))]

end Goldbach
