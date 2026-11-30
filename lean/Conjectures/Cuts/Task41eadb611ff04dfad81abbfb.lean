import Mathlib
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Conjectures.Cuts.Task4719470d11b6443738146164

/- Uses the published B13 bilateral Vaughan reduction and the independently
proved sharp short-step lemma Task4719470d11b6443738146164. -/

section
open MeasureTheory
open scoped FourierTransform

namespace B13GaussianMajorKernel

noncomputable def frequencyWeight (a t : ℝ) : ℂ :=
  Real.exp (-(Real.pi*a)*t^2)

noncomputable def response (a x : ℝ) : ℝ :=
  (Real.sqrt a)⁻¹ * Real.exp (-(Real.pi/a)*x^2)

set_option maxHeartbeats 13000000 in
theorem fourier_frequencyWeight {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (𝓕 (frequencyWeight a)) x = (response a x : ℂ) := by
  have hf : frequencyWeight a = fun t : ℝ =>
      Complex.exp (-(Real.pi : ℂ)*(a : ℂ)*(t : ℂ)^2) := by
    funext t
    unfold frequencyWeight
    rw [Complex.ofReal_exp]
    push_cast
    simp only [neg_mul]
  rw [hf, fourier_gaussian_pi (by simpa using ha : 0 < (a : ℂ).re)]
  have hs : (a : ℂ)^(1/2 : ℂ) = (Real.sqrt a : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    norm_num
  unfold response
  rw [hs]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  simp [one_div, neg_div]

set_option maxHeartbeats 13000000 in
theorem response_nonnegative (a x : ℝ) : 0 ≤ response a x := by
  unfold response
  positivity

set_option maxHeartbeats 13000000 in
theorem response_integrable {a : ℝ} (ha : 0 < a) : Integrable (response a) := by
  unfold response
  exact (integrable_exp_neg_mul_sq (div_pos Real.pi_pos ha)).const_mul _

set_option maxHeartbeats 13000000 in
theorem integral_response {a : ℝ} (ha : 0 < a) : (∫ x : ℝ, response a x) = 1 := by
  unfold response
  rw [integral_const_mul, integral_gaussian]
  have h : Real.pi / (Real.pi / a) = a := by field_simp [ha.ne',Real.pi_ne_zero]
  rw [h, inv_mul_cancel₀ (Real.sqrt_pos.2 ha).ne']

set_option maxHeartbeats 13000000 in
theorem response_off_center {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    response a x ≤ Real.sqrt a / (Real.pi * x^2) := by
  let s := Real.pi/a*x^2
  have hs : 0 < s := mul_pos (div_pos Real.pi_pos ha) (sq_pos_of_ne_zero hx)
  have hse : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have he : Real.exp (-s) ≤ s⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hs hse
  have ht : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  unfold response
  rw [neg_mul]
  calc
    _ ≤ (Real.sqrt a)⁻¹*s⁻¹ := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      dsimp only [s]
      field_simp [ha.ne',hx,ht,Real.pi_ne_zero]
      nlinarith only [Real.sq_sqrt ha.le]

set_option maxHeartbeats 13000000 in
theorem response_upper_tail {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (∫ x in Set.Ioi δ, response a x) ≤ Real.sqrt a / (Real.pi * δ) := by
  let c := Real.sqrt a / Real.pi
  have hg : IntegrableOn (fun x : ℝ => c * x ^ (-2 : ℝ)) (Set.Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ).const_mul c
  calc
    _ ≤ ∫ x in Set.Ioi δ, c * x ^ (-2 : ℝ) := by
      apply integral_mono_ae (response_integrable ha).integrableOn hg
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hδ.trans hx
      refine (response_off_center ha hx0.ne').trans_eq ?_
      rw [show (-2 : ℝ) = (- (2 : ℝ)) from rfl, Real.rpow_neg hx0.le,
        Real.rpow_two]
      dsimp only [c]
      rw [div_mul_eq_mul_div, mul_comm Real.pi, ← div_div]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ]
      norm_num [c, Real.rpow_neg_one]
      ring

set_option maxHeartbeats 13000000 in
theorem response_lower_tail {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (∫ x in Set.Iic (-δ), response a x) ≤ Real.sqrt a / (Real.pi * δ) := by
  have heven (x : ℝ) : response a (-x) = response a x := by
    simp [response]
  have h := integral_comp_neg_Ioi δ (response a)
  simp only [heven] at h
  rw [← h]
  exact response_upper_tail ha hδ

set_option maxHeartbeats 13000000 in
theorem response_Ioc_approx {a l u δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlu : l ≤ u)
    (hl : δ ≤ |l|) (hu : δ ≤ |u|) :
    |(∫ t in Set.Ioc l u, response a t) - (if l < 0 ∧ 0 ≤ u then 1 else 0)| ≤
      2 * (Real.sqrt a / (Real.pi * δ)) := by
  let C := Real.sqrt a / (Real.pi * δ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpos : ∀ x, 0 ≤ response a x := response_nonnegative a
  have hi := response_integrable ha
  have hmass := integral_response ha
  have hIt : 0 ≤ ∫ t in Set.Ioc l u, response a t := integral_nonneg hpos
  have htailU : (∫ t in Set.Ioi δ, response a t) ≤ C := response_upper_tail ha hδ
  have htailL : (∫ t in Set.Iic (-δ), response a t) ≤ C := response_lower_tail ha hδ
  by_cases hL : l < 0
  · by_cases hU : 0 ≤ u
    · have hlδ : l ≤ -δ := by rw [abs_of_neg hL] at hl; linarith
      have huδ : δ ≤ u := by simpa only [abs_of_nonneg hU] using hu
      have hleft : (∫ t in Set.Iic l, response a t) ≤ C := by
        exact (setIntegral_mono_set hi.integrableOn (ae_of_all _ hpos)
          (Filter.Eventually.of_forall (Set.Iic_subset_Iic.mpr hlδ))).trans htailL
      have hright : (∫ t in Set.Ioi u, response a t) ≤ C := by
        exact (setIntegral_mono_set hi.integrableOn (ae_of_all _ hpos)
          (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi huδ))).trans htailU
      have hc : (Set.Ioc l u)ᶜ = Set.Iic l ∪ Set.Ioi u := by
        ext t
        simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic,
          Set.mem_Ioi, not_and_or, not_lt, not_le]
      have hd := Set.Iic_disjoint_Ioi hlu
      have hsum := integral_add_compl (s := Set.Ioc l u) (μ := volume) measurableSet_Ioc hi
      rw [hc, setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn,
        hmass] at hsum
      have hleft0 : 0 ≤ (∫ t in Set.Iic l, response a t) := integral_nonneg hpos
      have hright0 : 0 ≤ (∫ t in Set.Ioi u, response a t) := integral_nonneg hpos
      rw [ite_eq_left ⟨hL, hU⟩, abs_of_nonpos (by linarith)]
      change _ ≤ 2 * C
      linarith
    · have huδ : u ≤ -δ := by rw [abs_of_neg (lt_of_not_ge hU)] at hu; linarith
      have hsmall : (∫ t in Set.Ioc l u, response a t) ≤ C := by
        have hs : Set.Ioc l u ⊆ Set.Iic (-δ) := fun _ ht => ht.2.trans huδ
        exact (setIntegral_mono_set hi.integrableOn (ae_of_all _ hpos)
          (Filter.Eventually.of_forall hs)).trans htailL
      rw [ite_eq_right (fun h => hU h.2), sub_zero, abs_of_nonneg hIt]
      change _ ≤ 2 * C
      linarith
  · have hlδ : δ ≤ l := by simpa only [abs_of_nonneg (le_of_not_gt hL)] using hl
    have hsmall : (∫ t in Set.Ioc l u, response a t) ≤ C := by
      have hs : Set.Ioc l u ⊆ Set.Ioi δ := fun _ ht => hlδ.trans_lt ht.1
      exact (setIntegral_mono_set hi.integrableOn (ae_of_all _ hpos)
        (Filter.Eventually.of_forall hs)).trans htailU
    rw [ite_eq_right (fun h => hL h.1), sub_zero, abs_of_nonneg hIt]
    change _ ≤ 2 * C
    linarith

set_option maxHeartbeats 13000000 in
theorem response_interval_approx {a l u x δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlu : l ≤ u) (hl : δ ≤ |l - x|) (hu : δ ≤ |u - x|) :
    |(∫ t in l..u, response a (t - x)) - (if l < x ∧ x ≤ u then 1 else 0)| ≤
      2 * (Real.sqrt a / (Real.pi * δ)) := by
  rw [intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le (sub_le_sub_right hlu x)]
  simpa only [sub_neg, sub_nonneg] using
    response_Ioc_approx ha hδ (sub_le_sub_right hlu x) hl hu

set_option maxHeartbeats 13000000 in
theorem frequencyWeight_integrable {a : ℝ} (ha : 0 < a) : Integrable (frequencyWeight a) := by
  exact (integrable_exp_neg_mul_sq (mul_pos Real.pi_pos ha)).ofReal

noncomputable def smoothedInterval (a l u x : ℝ) : ℂ :=
  ∫ t : ℝ, ∫ s in Set.Ioc l u,
    Real.fourierChar (-(t * (s - x))) • frequencyWeight a t

set_option maxHeartbeats 13000000 in
theorem smoothedInterval_eq {a l u x : ℝ} (ha : 0 < a) :
    smoothedInterval a l u x = Complex.ofReal (∫ s in Set.Ioc l u, response a (s - x)) := by
  have h : Integrable (fun p : ℝ × ℝ =>
      Real.fourierChar (-(p.1 * (p.2 - x))) • frequencyWeight a p.1)
      (volume.prod (volume.restrict (Set.Ioc l u))) := by
    have h₀ := (frequencyWeight_integrable ha).comp_fst (volume.restrict (Set.Ioc l u))
    apply h₀.mono
    · have hphase : Continuous (fun p : ℝ × ℝ => Real.fourierChar (-(p.1 * (p.2 - x)))) :=
        Real.continuous_fourierChar.comp (by fun_prop)
      exact hphase.aestronglyMeasurable.fun_smul h₀.aestronglyMeasurable
    · exact ae_of_all _ fun p => (Circle.norm_smul _ _).le
  unfold smoothedInterval
  rw [integral_integral_swap h, ← integral_complex_ofReal]
  congr with s
  rw [← fourier_frequencyWeight ha (s - x), Real.fourier_eq]
  congr with t
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

set_option maxHeartbeats 13000000 in
theorem smoothedInterval_approx {a l u x δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlu : l ≤ u) (hl : δ ≤ |l - x|) (hu : δ ≤ |u - x|) :
    ‖smoothedInterval a l u x - (if l < x ∧ x ≤ u then 1 else 0)‖ ≤
      2 * (Real.sqrt a / (Real.pi * δ)) := by
  rw [smoothedInterval_eq ha]
  have hcast : Complex.ofReal (if l < x ∧ x ≤ u then 1 else 0) =
      (if l < x ∧ x ≤ u then 1 else 0 : ℂ) := by split <;> simp
  rw [← hcast, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  simpa only [intervalIntegral.integral_of_le hlu] using response_interval_approx ha hδ hlu hl hu

set_option maxHeartbeats 13000000 in
theorem norm_smoothedInterval_sub_one_le {a l u x : ℝ} (ha : 0 < a) :
    ‖smoothedInterval a l u x - 1‖ ≤ 1 := by
  have hI : Integrable (fun s => response a (s-x)) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right volume (-x)).integrable_comp_of_integrable (response_integrable ha)
  have hpos : 0 ≤ ∫ s in Set.Ioc l u, response a (s-x) :=
    integral_nonneg fun s => response_nonnegative a (s-x)
  have hupper : (∫ s in Set.Ioc l u, response a (s-x)) ≤ 1 := by
    refine (setIntegral_le_integral hI (ae_of_all _ (fun s => response_nonnegative a (s-x)))).trans_eq ?_
    simp_rw [sub_eq_add_neg]
    rw [integral_add_right_eq_self,integral_response ha]
  rw [smoothedInterval_eq ha,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith only [hpos]

noncomputable def cutoffDifference (a T t : ℝ) : ℝ :=
  (if |t| ≤ T then 1 else 0) - Real.exp (-(Real.pi*a)*t^2)

set_option maxHeartbeats 13000000 in
theorem abs_cutoffDifference_le_one {a : ℝ} (ha : 0 ≤ a) (T t : ℝ) :
    |cutoffDifference a T t| ≤ 1 := by
  have hnon := Real.exp_nonneg (-(Real.pi*a)*t^2)
  have hs : 0 ≤ Real.pi*a*t^2 := by positivity
  have hupper : Real.exp (-(Real.pi*a)*t^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by simpa only [neg_mul] using neg_nonpos.mpr hs)
  unfold cutoffDifference
  split <;> rw [abs_le] <;> constructor <;> linarith only [hnon,hupper]

set_option maxHeartbeats 13000000 in
theorem abs_cutoffDifference_le_quadratic {a T t : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hwide : 1 ≤ Real.pi*a*T^2) : |cutoffDifference a T t| ≤ Real.pi*a*t^2 := by
  have hnon : 0 ≤ Real.pi*a*t^2 := by positivity
  have hupper : Real.exp (-(Real.pi*a)*t^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by simpa only [neg_mul] using neg_nonpos.mpr hnon)
  by_cases htt : |t| ≤ T
  · have hexp := Real.add_one_le_exp (-(Real.pi*a)*t^2)
    unfold cutoffDifference
    rw [ite_eq_left htt,abs_of_nonneg (sub_nonneg.mpr hupper)]
    linarith only [hexp]
  · have hsq : T^2 ≤ t^2 := by
      calc
        T^2 ≤ |t|^2 := pow_le_pow_left₀ hT (le_of_not_ge htt) 2
        _ = t^2 := sq_abs _
    exact (abs_cutoffDifference_le_one ha T t).trans
      (hwide.trans (mul_le_mul_of_nonneg_left hsq (by positivity)))

set_option maxHeartbeats 13000000 in
private theorem integral_square_envelope_le {A : ℝ} (hA : 0 < A) {f : ℝ → ℝ}
    (hf : Measurable f) (heven : Function.Even f) (h0 : ∀ t, 0 ≤ f t)
    (hnear : ∀ t, f t ≤ A^2*t^2) (hfar : ∀ t, f t ≤ (t^2)⁻¹) :
    (∫ t : ℝ, f t) ≤ 4*Real.sqrt A := by
  let δ := (Real.sqrt A)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (Real.sqrt_pos.mpr hA)
  have hrpow (x : ℝ) (hx : 0 < x) : x ^ (-2 : ℝ) = (x^2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) from rfl,Real.rpow_neg hx.le,Real.rpow_two]
  let μ₁ := volume.restrict (Set.Ioc (0 : ℝ) δ)
  let μ₂ := volume.restrict (Set.Ioi δ)
  have hintegrable₁ : Integrable f μ₁ := by
    refine (integrable_const (μ := μ₁) (A^2*δ^2)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (h0 t)]
    exact (hnear t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2) (sq_nonneg _))
  have hdom : Integrable (fun t : ℝ => t ^ (-2 : ℝ)) μ₂ :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hδ
  have hintegrable₂ : Integrable f μ₂ := by
    refine hdom.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (h0 t),hrpow t (hδ.trans ht)]
    exact hfar t
  have hmass₁ : (∫ t : ℝ, f t ∂μ₁) ≤ A^2*δ^2*δ := by
    calc
      _ ≤ ∫ _t : ℝ, A^2*δ^2 ∂μ₁ := by
        apply integral_mono_ae hintegrable₁ (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact (hnear t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2) (sq_nonneg _))
      _ = _ := by
        rw [integral_const,measureReal_def,show μ₁ Set.univ = volume (Set.Ioc 0 δ) from
          Measure.restrict_apply_univ _,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hδ.le,smul_eq_mul,mul_comm]
  have hmass₂ : (∫ t : ℝ, f t ∂μ₂) ≤ δ⁻¹ := by
    calc
      _ ≤ ∫ t : ℝ, t ^ (-2 : ℝ) ∂μ₂ := by
        apply integral_mono_ae hintegrable₂ hdom
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        rw [hrpow t (hδ.trans ht)]
        exact hfar t
      _ = _ := by
        change (∫ t : ℝ in Set.Ioi δ, t ^ (-2 : ℝ)) = _
        rw [integral_Ioi_rpow_of_lt (by norm_num) hδ]
        norm_num [Real.rpow_neg_one]
  have hsplit : Set.Ioc 0 δ ∪ Set.Ioi δ = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hδ.trans h
    · intro ht
      rcases le_or_gt t δ with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioi δ) := by
    rw [Set.disjoint_left]
    exact fun _ ht ht' => (not_lt_of_ge ht.2) ht'
  have hsym : ∀ t : ℝ, f |t| = f t := by
    intro t
    rcases le_or_gt 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,heven t]
  calc
    _ = 2*∫ t : ℝ in Set.Ioi 0, f t := by
      simpa only [hsym] using integral_comp_abs (f := f)
    _ = 2*((∫ t : ℝ, f t ∂μ₁)+(∫ t : ℝ, f t ∂μ₂)) := by
      rw [← hsplit,setIntegral_union hdisj measurableSet_Ioi hintegrable₁ hintegrable₂]
    _ ≤ 2*(A^2*δ^2*δ+δ⁻¹) := by linarith only [hmass₁,hmass₂]
    _ = _ := by
      dsimp only [δ]
      rw [inv_inv]
      have hs := Real.sq_sqrt hA.le
      have ht : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      field_simp [ht]
      nlinarith only [hs,congrArg (fun x : ℝ => x^2) hs]

set_option maxHeartbeats 13000000 in
theorem measurable_cutoffDifference (a T : ℝ) : Measurable (cutoffDifference a T) := by
  unfold cutoffDifference
  exact (measurable_const.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const).sub (by fun_prop)

set_option maxHeartbeats 13000000 in
theorem abs_cutoffDifference_ratio_le {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hwide : 1 ≤ Real.pi*a*T^2) (t : ℝ) :
    |cutoffDifference a T t/t| ≤ Real.pi*a*|t| := by
  by_cases ht : t = 0
  · subst t
    simp
  · have h := div_le_div_of_nonneg_right (abs_cutoffDifference_le_quadratic (t := t) ha hT hwide)
      (abs_nonneg t)
    have hcalc : (Real.pi*a*t^2)/|t| = Real.pi*a*|t| := by
      rw [← sq_abs t,pow_two]
      calc
        _ = ((Real.pi*a*|t|)*|t|)/|t| := by ring
        _ = _ := mul_div_cancel_right₀ _ (abs_pos.mpr ht).ne'
    simpa only [← abs_div,hcalc] using h

set_option maxHeartbeats 13000000 in
private theorem cutoffDifference_ratio_sq_far {a T : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (cutoffDifference a T t/t)^2 ≤ (t^2)⁻¹ := by
  have h := div_le_div_of_nonneg_right (abs_cutoffDifference_le_one ha T t) (abs_nonneg t)
  rw [← abs_div,one_div] at h
  have h' := pow_le_pow_left₀ (abs_nonneg (cutoffDifference a T t/t)) h 2
  simpa only [sq_abs,inv_pow] using h'

set_option maxHeartbeats 13000000 in
theorem integral_cutoffDifference_ratio_sq_le {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    (hwide : 1 ≤ Real.pi*a*T^2) :
    (∫ t : ℝ, (cutoffDifference a T t/t)^2) ≤ 4*Real.sqrt (Real.pi*a) := by
  apply integral_square_envelope_le (f := fun t => (cutoffDifference a T t/t)^2) (mul_pos Real.pi_pos ha)
    (((measurable_cutoffDifference a T).div measurable_id).pow_const _)
  · intro t
    simp [cutoffDifference,div_neg]
  · exact fun _ => sq_nonneg _
  · intro t
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀
      (abs_nonneg (cutoffDifference a T t/t)) (abs_cutoffDifference_ratio_le ha.le hT hwide t) 2
  · exact cutoffDifference_ratio_sq_far ha.le

set_option maxHeartbeats 13000000 in
theorem setIntegral_cutoffDifference_ratio_sq_le {a T R : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    (hwide : 1 ≤ Real.pi*a*T^2) :
    (∫ t : ℝ in Set.Icc (-R) R, (cutoffDifference a T t/t)^2) ≤ 4*Real.sqrt (Real.pi*a) := by
  let f (t : ℝ) := (cutoffDifference a T t/t)^2
  let S := Set.Icc (-R) R
  have hmeas : Measurable f := ((measurable_cutoffDifference a T).div measurable_id).pow_const _
  have hS : MeasurableSet S := measurableSet_Icc
  change (∫ t in S, f t) ≤ _
  rw [← integral_indicator hS]
  apply integral_square_envelope_le (mul_pos Real.pi_pos ha) (hmeas.indicator hS)
  · intro t
    have hs : -t ∈ S ↔ t ∈ S := by
      unfold S
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht,Set.indicator_of_mem (hs.mpr ht)]
      simp [f,cutoffDifference,div_neg]
    · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem (fun h => ht (hs.mp h))]
  · intro t
    by_cases ht : t ∈ S <;> simp [ht,f] <;> positivity
  · intro t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      simpa only [f,sq_abs,mul_pow] using pow_le_pow_left₀
        (abs_nonneg (cutoffDifference a T t/t)) (abs_cutoffDifference_ratio_le ha.le hT hwide t) 2
    · simp [ht] <;> positivity
  · intro t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      exact cutoffDifference_ratio_sq_far ha.le t
    · simp [ht] <;> positivity

end B13GaussianMajorKernel
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition DyadicMixedB4Geometric
open DyadicMixedB4ArcCenters

namespace B13MiddleMajorArcs

noncomputable section
open scoped Classical

def centers (B : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 B).sigma numSet

def arc (n H : ℕ) (i : Σ _ : ℕ, ℕ) : Set ℝ :=
  {t | |t - (i.2 : ℝ)/i.1| ≤ (H : ℝ)/((i.1 : ℝ)*n)}

set_option maxHeartbeats 13000000 in
theorem arc_measurable (n H : ℕ) (i : Σ _ : ℕ, ℕ) : MeasurableSet (arc n H i) := by
  exact measurableSet_le (by fun_prop) measurable_const

set_option maxHeartbeats 13000000 in
theorem wide_eq_arcs (n B H : ℕ) : wide n B H = ⋃ i ∈ centers B, arc n H i := by
  ext t
  delta wide
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, arc, centers, mem_sigma, mem_Icc,
    numSet, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨q,a,hq,hB,ha,hcp,ht⟩
    exact ⟨⟨q,a⟩,⟨⟨hq,hB⟩,ha,hcp⟩,ht⟩
  · rintro ⟨⟨q,a⟩,⟨⟨hq,hB⟩,ha,hcp⟩,ht⟩
    exact ⟨q,a,hq,hB,ha,hcp,ht⟩

 
set_option maxHeartbeats 13000000 in
theorem arcs_disjoint {n B H : ℕ} (hn : 0 < n) (hwidth : 2*H*B < n) :
    (centers B : Set (Σ _ : ℕ, ℕ)).Pairwise (fun i j => Disjoint (arc n H i) (arc n H j)) := by
  rintro ⟨q,a⟩ hi ⟨r,b⟩ hj hne
  change (⟨q,a⟩ : Σ _ : ℕ, ℕ) ∈ centers B at hi
  change (⟨r,b⟩ : Σ _ : ℕ, ℕ) ∈ centers B at hj
  obtain ⟨⟨hq0,hqB⟩,ha,hac⟩ := by simpa only [centers, mem_sigma, mem_Icc, numSet, mem_filter] using hi
  obtain ⟨⟨hr0,hrB⟩,hb,hbc⟩ := by simpa only [centers, mem_sigma, mem_Icc, numSet, mem_filter] using hj
  have hq : 0 < q := hq0
  have hr : 0 < r := hr0
  have hcross : a*r ≠ b*q := by
    intro h
    have ha' : q ∣ a*r := h ▸ Nat.dvd_mul_left q b
    have hb' : r ∣ b*q := h.symm ▸ Nat.dvd_mul_left r a
    have he := Nat.dvd_antisymm (hac.symm.dvd_of_dvd_mul_left ha') (hbc.symm.dvd_of_dvd_mul_left hb')
    subst r
    have hab := Nat.eq_of_mul_eq_mul_right hq h
    subst b
    exact hne rfl
  rw [Set.disjoint_left]
  intro t hti htj
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiff : 1 ≤ |(a : ℝ)*r-b*q| := by
    rcases lt_or_gt_of_ne hcross with h|h
    · have hh : (a : ℝ)*r+1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [hh, neg_le_abs ((a : ℝ)*r-b*q)]
    · have hh : (b : ℝ)*q+1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [hh, le_abs_self ((a : ℝ)*r-b*q)]
  have hsep : 1/((q : ℝ)*r) ≤ |(a : ℝ)/q-b/r| := by
    rw [show (a : ℝ)/q-b/r = (a*r-b*q)/(q*r) by field_simp,
      abs_div, abs_of_pos (mul_pos hqR hrR)]
    exact div_le_div_of_nonneg_right hdiff (by positivity)
  have hti' : |t-(a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n) := hti
  have htj' : |t-(b : ℝ)/r| ≤ (H : ℝ)/((r : ℝ)*n) := htj
  have htri := abs_sub_le ((a : ℝ)/q) t (b/r)
  rw [abs_sub_comm ((a : ℝ)/q) t] at htri
  have ht := htri.trans (add_le_add hti' htj')
  have hsum : (H : ℝ)/((q : ℝ)*n)+(H : ℝ)/((r : ℝ)*n) < 1/((q : ℝ)*r) := by
    have hqr : q+r ≤ 2*B := by omega
    have hn' : H*(q+r) < n := by
      calc
        _ ≤ H*(2*B) := Nat.mul_le_mul_left H hqr
        _ = 2*H*B := by ac_rfl
        _ < n := hwidth
    have hn'' : (H : ℝ)*(q+r) < n := by exact_mod_cast hn'
    have heq : (H : ℝ)/((q : ℝ)*n)+(H : ℝ)/((r : ℝ)*n) =
        (H*(q+r))/n * (1/((q : ℝ)*r)) := by field_simp; ring
    rw [heq]
    exact (mul_lt_mul_of_pos_right ((div_lt_one hnR).mpr hn'') (by positivity)).trans_eq (one_mul _)
  exact (not_lt_of_ge hsep) (ht.trans_lt hsum)

set_option maxHeartbeats 13000000 in
theorem integral_wide_eq_sum (n B H : ℕ) (hn : 0 < n) (hwidth : 2*H*B < n)
    (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t : ℝ in 0..1, (wide n B H).indicator f t) =
      ∑ i ∈ centers B, ∫ t : ℝ in 0..1, (arc n H i).indicator f t := by
  rw [← intervalIntegral.integral_finsetSum (fun i _ =>
    indicator_intervalIntegrable hf (arc_measurable n H i))]
  apply intervalIntegral.integral_congr
  intro t _
  change (wide n B H).indicator f t = ∑ i ∈ centers B, (arc n H i).indicator f t
  by_cases ht : t ∈ wide n B H
  · have h := ht
    rw [wide_eq_arcs] at h
    obtain ⟨i, hi, hit⟩ := by simpa only [Set.mem_iUnion] using h
    rw [Set.indicator_of_mem ht, sum_eq_single_of_mem i hi, Set.indicator_of_mem hit]
    intro j hj hne
    refine Set.indicator_of_notMem ?_ _
    intro hjt
    have hd := arcs_disjoint hn hwidth hj hi hne
    exact (Set.disjoint_left.mp hd hjt hit)
  · rw [Set.indicator_of_notMem ht]
    symm
    refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
    intro hit
    apply ht
    rw [wide_eq_arcs]
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hit⟩⟩

def arcWidth (n H q : ℕ) : ℝ := (H : ℝ)/((q : ℝ)*n)

set_option maxHeartbeats 13000000 in
theorem volume_arc (n H q a : ℕ) :
    volume (arc n H ⟨q,a⟩) = ENNReal.ofReal (2*arcWidth n H q) := by
  let c := (a : ℝ)/q
  let w := arcWidth n H q
  have hset : arc n H ⟨q,a⟩ = Set.Icc (c-w) (c+w) := by
    ext t
    change |t-c| ≤ w ↔ c-w ≤ t ∧ t ≤ c+w
    rw [abs_le]
    constructor <;> intro ht <;> constructor <;> linarith [ht.1,ht.2]
  rw [hset,Real.volume_Icc]
  congr 1
  ring

set_option maxHeartbeats 13000000 in
theorem volume_wide_le (n B H : ℕ) (hn : 0 < n) :
    volume (wide n B H) ≤ ENNReal.ofReal (4*(H : ℝ)*B/n) := by
  rw [wide_eq_arcs]
  refine (measure_biUnion_finset_le _ _).trans ?_
  unfold centers
  rw [sum_sigma]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrow (q : ℕ) (hq : q ∈ Icc 1 B) :
      (∑ a ∈ numSet q, volume (arc n H ⟨q,a⟩)) ≤ ENNReal.ofReal (4*(H : ℝ)/n) := by
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
    have hc : (numSet q).card ≤ q+1 := (card_filter_le ..).trans_eq (card_range _)
    simp only [volume_arc,sum_const,← ENNReal.ofReal_nsmul]
    apply ENNReal.ofReal_le_ofReal
    rw [nsmul_eq_mul]
    have hcR : ((numSet q).card : ℝ) ≤ 2*(q : ℝ) := by
      have hh : ((numSet q).card : ℝ) ≤ q+1 := by exact_mod_cast hc
      linarith only [hh,hqR]
    calc
      _ ≤ (2*(q : ℝ))*(2*arcWidth n H q) :=
        mul_le_mul_of_nonneg_right hcR (by unfold arcWidth; positivity)
      _ = _ := by
        unfold arcWidth
        field_simp [hnR.ne',show (q : ℝ) ≠ 0 by linarith only [hqR]]
        ring
  calc
    _ ≤ ∑ q ∈ Icc 1 B, ENNReal.ofReal (4*(H : ℝ)/n) := sum_le_sum hrow
    _ = _ := by
      rw [sum_const,← ENNReal.ofReal_nsmul]
      simp only [Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul]
      congr 1
      ring

set_option maxHeartbeats 13000000 in
theorem integral_norm_over_wide_le (n B H : ℕ) (hn : 0 < n) (f : ℝ → ℂ)
    (hf : Continuous f) :
    (∫ t in Set.Icc 0 1 ∩ wide n B H, ‖f t‖) ≤
      Real.sqrt (4*(H : ℝ)*B/n)*Real.sqrt (∫ t : ℝ in 0..1, ‖f t‖^2) := by
  let S := Set.Icc (0 : ℝ) 1 ∩ wide n B H
  let ν := volume.restrict S
  have hs : S ≤ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left
  have hn0 : 0 ≤ 4*(H : ℝ)*B/n := by positivity
  have hvol : volume S ≤ ENNReal.ofReal (4*(H : ℝ)*B/n) :=
    (measure_mono Set.inter_subset_right).trans (volume_wide_le n B H hn)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol)
  have hmono : ν ≤ volume.restrict (Set.Icc (0 : ℝ) 1) := Measure.restrict_mono hs le_rfl
  have hsq0 : IntegrableOn (fun t => ‖f t‖^2) (Set.Icc (0 : ℝ) 1) :=
    (hf.norm.pow 2).continuousOn.integrableOn_Icc
  have hsq' : Integrable (fun t => ‖f t‖^2) (volume.restrict (Set.Icc (0 : ℝ) 1)) := hsq0
  have hsq : Integrable (fun t => ‖f t‖^2) ν := hsq'.mono_measure hmono
  have hmem : MemLp (fun t => ‖f t‖) 2 ν :=
    (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).2 hsq
  have hconst : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ν := memLp_const 1
  have hLp := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
    (ae_of_all ν (fun _ => (zero_le_one : (0 : ℝ) ≤ 1))) (ae_of_all ν (fun t => norm_nonneg (f t)))
    (by simpa using hconst) (by simpa using hmem)
  have hc : (∫ t : ℝ, (1 : ℝ) ∂ν) = (volume S).toReal := by
    rw [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
  have hC : (volume S).toReal ≤ 4*(H : ℝ)*B/n := by
    rw [← ENNReal.toReal_ofReal hn0]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have henergy : (∫ t : ℝ, ‖f t‖^2 ∂ν) ≤ ∫ t : ℝ in 0..1, ‖f t‖^2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hsq0 (ae_of_all _ (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hs)
  change (∫ t : ℝ, ‖f t‖ ∂ν) ≤ _
  exact (by simpa only [one_mul,Real.rpow_two,one_pow,← Real.sqrt_eq_rpow,hc] using hLp :
    (∫ t : ℝ, ‖f t‖ ∂ν) ≤ Real.sqrt (volume S).toReal * Real.sqrt (∫ t : ℝ, ‖f t‖^2 ∂ν)).trans
      (mul_le_mul (Real.sqrt_le_sqrt hC) (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))

set_option maxHeartbeats 13000000 in
theorem intervalTranslate_arc {n H q a : ℕ} {f : ℝ → ℂ}
    (hn : 0 < n) (hH : H ≤ n) (hq : 1 < q) (ha : a ∈ numSet q) :
    (∫ t : ℝ in 0..1, (arc n H ⟨q,a⟩).indicator f t) =
      ∫ t : ℝ in -arcWidth n H q..arcWidth n H q, f (t+(a : ℝ)/q) := by
  let c := (a : ℝ)/q
  let w := arcWidth n H q
  have hw0 : 0 ≤ w := by dsimp only [w,arcWidth]; positivity
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from by omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨har,hac⟩ := mem_filter.mp ha
  have ha1 : 1 ≤ a := by
    by_contra h
    have he : a = 0 := by omega
    subst a
    simp only [Nat.coprime_zero_left] at hac
    omega
  have ha₂ : a+1 ≤ q := by
    have har' := mem_range.mp har
    by_contra h
    have he : a = q := by omega
    subst a
    simp only [Nat.coprime_self] at hac
    omega
  have hH' : w ≤ 1/(q : ℝ) := by
    dsimp only [w,arcWidth]
    rw [mul_comm (q : ℝ), div_mul_eq_div_div, div_le_div_iff_of_pos_right hq0]
    exact (div_le_one hn0).mpr (by exact_mod_cast hH)
  have hlow : 0 ≤ -w+c := by
    have hh : (1 : ℝ)/q ≤ c := div_le_div_of_nonneg_right (by exact_mod_cast ha1) hq0.le
    linarith only [hH',hh]
  have hhigh : w+c ≤ 1 := by
    have x : ((a : ℝ)+1)/q ≤ 1 := (div_le_one hq0).mpr (by exact_mod_cast ha₂)
    rw [add_div] at x
    change c+1/(q : ℝ) ≤ 1 at x
    linarith only [hH',x]
  have hset : arc n H ⟨q,a⟩ = Set.Icc (-w+c) (w+c) := by
    ext t
    change |t-c| ≤ w ↔ -w+c ≤ t ∧ t ≤ w+c
    rw [abs_le]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1,hh.2]
  have hsubset : arc n H ⟨q,a⟩ ⊆ Set.Icc 0 1 := by
    rw [hset]
    exact Set.Icc_subset_Icc hlow hhigh
  change _ = ∫ t : ℝ in -w..w, f (t+c)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator (arc_measurable ..), Set.inter_eq_right.mpr hsubset, hset,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

set_option maxHeartbeats 13000000 in
theorem integral_resonant_arc {n H q a g : ℕ} (hn : 0 < n) (hH : H ≤ n)
    (hq : 1 < q) (ha : a ∈ numSet q) (hdiv : q ∣ g) (l r : ℕ) (k : ℤ) :
    (∫ t : ℝ in 0..1, (arc n H ⟨q,a⟩).indicator (fun x =>
      phase ((k : ℝ)*x)*wave g l r x) t) =
      phase ((k : ℝ)*((a : ℝ)/q))*∫ t : ℝ in -arcWidth n H q..arcWidth n H q,
        phase ((k : ℝ)*t)*wave g l r t := by
  rw [intervalTranslate_arc hn hH hq ha, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change phase ((k : ℝ)*(t+(a : ℝ)/q))*wave g l r (t+(a : ℝ)/q) = _
  rw [wave_at_cell_center (by omega : 0 < q) hdiv, mul_add, phase_add]
  ring

set_option maxHeartbeats 13000000 in
theorem integral_wraparound_arcs {n H : ℕ} (hn : 0 < n) (hH : H ≤ n)
    (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t : ℝ in 0..1, (arc n H ⟨1,0⟩).indicator f t) +
      (∫ t : ℝ in 0..1, (arc n H ⟨1,1⟩).indicator f t) =
      ∫ t : ℝ in -arcWidth n H 1..arcWidth n H 1, f t := by
  let w := arcWidth n H 1
  have hw0 : 0 ≤ w := by dsimp only [w,arcWidth]; positivity
  have hw1 : w ≤ 1 := by
    simpa only [w,arcWidth,Nat.cast_one,one_mul] using
      (div_le_one (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by exact_mod_cast hH : (H : ℝ) ≤ n)
  have h0 : Set.Icc 0 1 ∩ arc n H ⟨1,0⟩ = Set.Icc 0 w := by
    ext t
    change (0 ≤ t ∧ t ≤ 1) ∧ |t - (0 : ℝ)/1| ≤ w ↔ 0 ≤ t ∧ t ≤ w
    rw [zero_div,sub_zero,abs_le]
    constructor
    · exact fun h => ⟨h.1.1,h.2.2⟩
    · exact fun h => ⟨⟨h.1,h.2.trans hw1⟩,by linarith only [h.1,hw0],h.2⟩
  have h1 : Set.Icc 0 1 ∩ arc n H ⟨1,1⟩ = Set.Icc (1-w) 1 := by
    ext t
    change (0 ≤ t ∧ t ≤ 1) ∧ |t - (1 : ℝ)/1| ≤ w ↔ 1-w ≤ t ∧ t ≤ 1
    rw [div_one,abs_le]
    constructor
    · exact fun h => ⟨by linarith only [h.2.1],h.1.2⟩
    · refine fun h => ⟨⟨by linarith only [h.1,hw1],h.2⟩,?_,?_⟩ <;>
        linarith only [h.1,h.2,hw0]
  have hi0 : (∫ t : ℝ in 0..1, (arc n H ⟨1,0⟩).indicator f t) = ∫ t : ℝ in 0..w, f t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator (arc_measurable ..), h0, intervalIntegral.integral_of_le hw0,
      integral_Icc_eq_integral_Ioc]
  have hi1 : (∫ t : ℝ in 0..1, (arc n H ⟨1,1⟩).indicator f t) = ∫ t : ℝ in -w..0, f t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator (arc_measurable ..), h1]
    have hshift := intervalIntegral.integral_comp_add_right (a := -w) (b := 0) f 1
    have hf' : (fun t : ℝ => f (t+1)) = f := funext hp
    rw [hf',zero_add,show -w+1 = 1-w by ring] at hshift
    rw [hshift, intervalIntegral.integral_of_le (by linarith only [hw0]), integral_Icc_eq_integral_Ioc]
  rw [hi0,hi1,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

def circleCoefficient (q : ℕ) (k : ℤ) : ℂ := if q = 1 then 1 else ramanujan q k

set_option maxHeartbeats 13000000 in
theorem sum_resonant_arc_integrals {n H q g : ℕ} (hn : 0 < n) (hH : H ≤ n)
    (hq : 1 ≤ q) (hdiv : q ∣ g) (l r : ℕ) (k : ℤ) :
    (∑ a ∈ numSet q, ∫ t : ℝ in 0..1, (arc n H ⟨q,a⟩).indicator (fun x =>
      phase ((k : ℝ)*x)*wave g l r x) t) =
      circleCoefficient q k * ∫ t : ℝ in -arcWidth n H q..arcWidth n H q,
        phase ((k : ℝ)*t)*wave g l r t := by
  by_cases he : q = 1
  · subst q
    let f (x : ℝ) := phase ((k : ℝ)*x)*wave g l r x
    have hf : Continuous f := by unfold f wave phase; fun_prop
    have hphase : phase (k : ℝ) = 1 := by
      unfold phase
      have harg : (((2*Real.pi*(k : ℝ) : ℝ) : ℂ)*Complex.I) =
          (k : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hp : Function.Periodic f 1 := by
      intro x
      have hw := wave_at_cell_center (by norm_num : 0 < (1 : ℕ)) hdiv l r 1 x
      simp only [Nat.cast_one,div_one] at hw
      dsimp only [f]
      rw [mul_add,mul_one,phase_add,hphase,mul_one,hw]
    have hnums : numSet 1 = {0,1} := by decide
    rw [hnums,sum_insert (by simp : 0 ∉ ({1} : Finset ℕ)),sum_singleton,
      circleCoefficient,ite_eq_left rfl,one_mul]
    exact integral_wraparound_arcs hn hH f hf hp
  · have hq' : 1 < q := by omega
    calc
      _ = ∑ a ∈ numSet q, phase ((k : ℝ)*((a : ℝ)/q))*
          ∫ t : ℝ in -arcWidth n H q..arcWidth n H q, phase ((k : ℝ)*t)*wave g l r t :=
        sum_congr rfl fun a ha => integral_resonant_arc hn hH hq' ha hdiv l r k
      _ = _ := by rw [← sum_mul, circleCoefficient, ite_eq_right he, ramanujan]

set_option maxHeartbeats 13000000 in
theorem major_wave_split (n B H g l r : ℕ) (k : ℤ) (hn : 0 < n) (hH : H ≤ n)
    (hwidth : 2*H*B < n) :
    (∫ t : ℝ in 0..1, (wide n B H).indicator (fun x => phase ((k : ℝ)*x)*wave g l r x) t) =
      (∑ q ∈ (Icc 1 B).filter (fun q => q ∣ g), circleCoefficient q k *
        ∫ t : ℝ in -arcWidth n H q..arcWidth n H q, phase ((k : ℝ)*t)*wave g l r t) +
      ∑ q ∈ (Icc 1 B).filter (fun q => ¬q ∣ g), ∑ a ∈ numSet q,
        ∫ t : ℝ in 0..1, (arc n H ⟨q,a⟩).indicator (fun x =>
          phase ((k : ℝ)*x)*wave g l r x) t := by
  let f (x : ℝ) := phase ((k : ℝ)*x)*wave g l r x
  let row (q : ℕ) : ℂ := ∑ a ∈ numSet q, ∫ t : ℝ in 0..1, (arc n H ⟨q,a⟩).indicator f t
  have hf : Continuous f := by unfold f wave phase; fun_prop
  change (∫ t : ℝ in 0..1, (wide n B H).indicator f t) = _
  rw [integral_wide_eq_sum n B H hn hwidth f hf, centers, sum_sigma]
  change (∑ q ∈ Icc 1 B, row q) = _
  rw [← sum_filter_add_sum_filter_not (Icc 1 B) (fun q => q ∣ g) row]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hm,hd⟩ := mem_filter.mp hq
  exact sum_resonant_arc_integrals hn hH (mem_Icc.mp hm).1 hd l r k

end

end B13MiddleMajorArcs
end

section
open Finset

namespace B13WaveIntegral

set_option maxHeartbeats 13000000 in
theorem norm_sum_exp_sub_integral_le (c : ℂ) (hc : c.re = 0) (hsmall : ‖c‖ ≤ 1 / 2)
    (N : ℕ) :
    ‖(∑ j ∈ range N, Complex.exp (c * (j : ℂ))) -
      (∫ x : ℝ in 0..(N : ℝ), Complex.exp (c * (x : ℂ)))‖ ≤ 4 := by
  by_cases hz : c = 0
  · subst c
    simp
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hz
  have ht := Complex.norm_exp_sub_one_sub_id_le (hsmall.trans (by norm_num))
  have hlower : ‖c‖/2 ≤ ‖Complex.exp c - 1‖ := by
    have htri : ‖c‖ - ‖Complex.exp c - 1‖ ≤ ‖Complex.exp c - 1 - c‖ := by
      calc
        _ ≤ ‖c - (Complex.exp c - 1)‖ := norm_sub_norm_le _ _
        _ = _ := norm_sub_rev _ _
    nlinarith only [htri, ht, mul_le_mul_of_nonneg_left hsmall hpos.le]
  have hden : Complex.exp c - 1 ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < ‖c‖/2).trans_le hlower)
  have he : Complex.exp c ≠ 1 := sub_ne_zero.mp hden
  have hcast (j : ℕ) : Complex.exp (c * (j : ℂ)) = (Complex.exp c)^j := by
    rw [mul_comm, Complex.exp_nat_mul]
  simp_rw [hcast, geom_sum_eq he]
  rw [integral_exp_mul_complex hz]
  push_cast
  rw [mul_zero, Complex.exp_zero]
  have hpow : Complex.exp (c * (N : ℂ)) = (Complex.exp c)^N := hcast N
  rw [hpow]
  have hb : ‖(Complex.exp c)^N - 1‖ ≤ 2 := by
    have h := norm_sub_le ((Complex.exp c)^N) (1 : ℂ)
    norm_num [norm_pow, Complex.norm_exp, hc] at h
    exact h
  have heq : ((Complex.exp c)^N - 1) / (Complex.exp c - 1) -
      ((Complex.exp c)^N - 1) / c =
      -(((Complex.exp c)^N - 1) * (Complex.exp c - 1 - c) /
        ((Complex.exp c - 1) * c)) := by
    field_simp [hden, hz]
    ring
  rw [heq, norm_neg, norm_div, norm_mul, norm_mul]
  have hmid : 2 * ‖c‖ ^ 2 ≤ 4 * (‖Complex.exp c - 1‖ * ‖c‖) := by
    nlinarith only [mul_le_mul_of_nonneg_right hlower hpos.le]
  refine (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hden) hpos)).mpr ?_
  exact (mul_le_mul hb ht (norm_nonneg _) (by norm_num)).trans hmid

set_option maxHeartbeats 13000000 in
theorem norm_interval_sum_exp_sub_integral_le (c : ℂ) (hc : c.re = 0)
    (hsmall : ‖c‖ ≤ 1 / 2) (L : ℝ) (N : ℕ) :
    ‖(∑ j ∈ range N, Complex.exp (c * (L + (j : ℝ) : ℝ))) -
      (∫ x : ℝ in L..L+(N : ℝ), Complex.exp (c * (x : ℂ)))‖ ≤ 4 := by
  have hshift : (∫ x : ℝ in L..L+(N : ℝ), Complex.exp (c * (x : ℂ))) =
      ∫ x : ℝ in 0..(N : ℝ), Complex.exp (c * (L + x : ℝ)) := by
    symm
    simpa only [zero_add, add_zero] using intervalIntegral.integral_comp_add_left
      (f := fun x : ℝ => Complex.exp (c*(x : ℂ))) (a := 0) (b := (N : ℝ)) L
  rw [hshift]
  simp_rw [Complex.ofReal_add, Complex.ofReal_natCast, mul_add, Complex.exp_add]
  rw [← mul_sum, intervalIntegral.integral_const_mul, ← mul_sub, norm_mul, Complex.norm_exp]
  have hre : (c * (L : ℂ)).re = 0 := by simp [Complex.mul_re, hc]
  rw [hre, Real.exp_zero, one_mul]
  exact norm_sum_exp_sub_integral_le c hc hsmall N

set_option maxHeartbeats 13000000 in
theorem norm_suffix_sum_sub_integral_le (c : ℂ) (hc : c.re = 0) (v : ℝ) (hv : v ≠ 0)
    (hsmall : ‖c * (v : ℂ)‖ ≤ 1 / 2) (B M : ℕ) (hBM : B ≤ M) :
    ‖(∑ j ∈ Ioc B M, Complex.exp (c * (v * (j : ℝ) : ℝ))) -
      v⁻¹ • (∫ x : ℝ in v*((B : ℝ)+1)..v*((M : ℝ)+1), Complex.exp (c * (x : ℂ)))‖ ≤ 4 := by
  have hre : (c * (v : ℂ)).re = 0 := by simp [Complex.mul_re, hc]
  have h := norm_interval_sum_exp_sub_integral_le (c * (v : ℂ)) hre hsmall
    ((B : ℝ)+1) (M-B)
  have hIoc : Ioc B M = Ico (B+1) (M+1) := by
    ext j
    simp only [mem_Ioc, mem_Ico]
    omega
  have hlength : (B : ℝ)+1+((M-B : ℕ) : ℝ) = (M : ℝ)+1 := by
    rw [Nat.cast_sub hBM]
    ring
  rw [hIoc, sum_Ico_eq_sum_range, Nat.add_sub_add_right]
  rw [hlength] at h
  have hleft : (∑ j ∈ range (M-B), Complex.exp (c * (v * ((B+1+j : ℕ) : ℝ) : ℝ))) =
      ∑ j ∈ range (M-B), Complex.exp (c * (v : ℂ) * (((B : ℝ)+1+(j : ℝ)) : ℝ)) := by
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring_nf
  rw [hleft, ← intervalIntegral.integral_comp_mul_left (fun x : ℝ => Complex.exp (c*(x : ℂ))) hv]
  simpa only [Complex.ofReal_mul, mul_assoc] using h

set_option maxHeartbeats 13000000 in
theorem norm_interval_exp_le {c : ℂ} (hc : c.re = 0) (hne : c ≠ 0) (l u : ℝ) :
    ‖∫ x : ℝ in l..u, Complex.exp (c * (x : ℂ))‖ ≤ 2/‖c‖ := by
  rw [integral_exp_mul_complex hne,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have h (x : ℝ) : ‖Complex.exp (c*(x : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,hc]
  exact (norm_sub_le _ _).trans_eq (by rw [h,h]; norm_num)

end B13WaveIntegral
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
open DyadicMixedB4ArcCenters
open B13MiddleMajorArcs

namespace B13MiddleResonantRiemann

noncomputable section
open scoped Classical

def continuum (v lo hi : ℕ) (t : ℝ) : ℂ :=
  (v : ℝ)⁻¹ • (∫ x : ℝ in (v : ℝ)*(lo+1)..(v : ℝ)*(hi+1), phase (x*t))

set_option maxHeartbeats 13000000 in
theorem continuous_continuum (v lo hi : ℕ) : Continuous (continuum v lo hi) := by
  unfold continuum
  have h : Continuous (fun t : ℝ => ∫ x : ℝ in (v : ℝ)*(lo+1)..(v : ℝ)*(hi+1), phase (x*t)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t x : ℝ => phase (x*t))
    unfold Function.uncurry phase
    fun_prop
  exact h.const_smul ((v : ℝ)⁻¹)

set_option maxHeartbeats 13000000 in
theorem norm_wave_sub_continuum_le {v lo hi : ℕ} {t : ℝ} (hv : 0 < v) (hlo : lo ≤ hi)
    (ht : 4*Real.pi*(v : ℝ)*|t| ≤ 1) : ‖wave v lo hi t-continuum v lo hi t‖ ≤ 4 := by
  let c : ℂ := ((2*Real.pi*t : ℝ) : ℂ)*Complex.I
  have hc : c.re = 0 := by simp [c,Complex.mul_re]
  have hsmall : ‖c*(v : ℂ)‖ ≤ 1/2 := by
    dsimp only [c]
    simp only [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
      Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
    norm_num
    nlinarith only [ht]
  have h := B13WaveIntegral.norm_suffix_sum_sub_integral_le c hc (v : ℝ)
    (by exact_mod_cast hv.ne') hsmall lo hi hlo
  unfold wave continuum
  have hs (j : ℕ) : phase (((v*j : ℕ) : ℝ)*t) = Complex.exp (c*(v*(j : ℝ) : ℝ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hint (x : ℝ) : phase (x*t) = Complex.exp (c*(x : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  simpa only [hs,hint] using h

set_option maxHeartbeats 13000000 in
theorem norm_arc_resonant_quadrature_le {n H q a v lo hi : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hv : 0 < v) (hlo : lo ≤ hi) (hdiv : q ∣ v) (hwidth : 4*Real.pi*H*v ≤ n)
    (A : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖A t‖ ≤ C) :
    ‖∫ t : ℝ in 0..1, (arc n H ⟨q,a⟩).indicator (fun x =>
      A x*(wave v lo hi x-continuum v lo hi (x-(a : ℝ)/q))) t‖ ≤
      (4*C)*(2*arcWidth n H q) := by
  let Ω := Set.Icc (0 : ℝ) 1 ∩ arc n H (⟨q,a⟩ : Sigma (fun _ : ℕ => ℕ))
  let ν := volume.restrict Ω
  let f (t : ℝ) := A t*(wave v lo hi t-continuum v lo hi (t-(a : ℝ)/q))
  have hvol : volume Ω ≤ ENNReal.ofReal (2*arcWidth n H q) :=
    (measure_mono Set.inter_subset_right).trans_eq (volume_arc n H q a)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol)
  have hFw (t : ℝ) (ht : t ∈ Ω) : ‖f t‖ ≤ 4*C := by
    let u := t-(a : ℝ)/q
    have hu : |u| ≤ (H : ℝ)/((q : ℝ)*n) := ht.2
    have hw : 4*Real.pi*(v : ℝ)*|u| ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*Real.pi*(v : ℝ))
      refine hm.trans ?_
      rw [← mul_div_assoc]
      apply (div_le_one (by positivity : 0 < (q : ℝ)*n)).mpr
      have hnn : (n : ℝ) ≤ (q : ℝ)*n := by
        have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg n)
      exact (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hwidth :
        4*Real.pi*(v : ℝ)*H ≤ n).trans hnn
    have he : t = u+(a : ℝ)/q := by dsimp only [u]; ring
    have hres : wave v lo hi t = wave v lo hi u := by
      rw [he,wave_at_cell_center hq hdiv]
    change ‖A t*(wave v lo hi t-continuum v lo hi u)‖ ≤ _
    rw [hres,norm_mul]
    exact (mul_le_mul (hA t ht.1) (norm_wave_sub_continuum_le hv hlo hw)
      (norm_nonneg _) hC).trans_eq (mul_comm _ _)
  have hvol' : ν.real Set.univ ≤ 2*arcWidth n H q := by
    rw [measureReal_def,show ν Set.univ = volume Ω from Measure.restrict_apply_univ _,
      ← ENNReal.toReal_ofReal (show 0 ≤ 2*arcWidth n H q by unfold arcWidth; positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  change ‖∫ t : ℝ in 0..1, (arc n H ⟨q,a⟩).indicator f t‖ ≤ _
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator (arc_measurable n H ⟨q,a⟩)]
  have hf' : ∀ᵐ t ∂ν, ‖f t‖ ≤ 4*C := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc.inter (arc_measurable n H ⟨q,a⟩))] with t ht
    exact hFw t ht
  exact (norm_integral_le_of_norm_le_const hf').trans (mul_le_mul_of_nonneg_left hvol' (by positivity))

end

end B13MiddleResonantRiemann
end

section
open MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
open B13GaussianMajorKernel B13MiddleResonantRiemann

namespace B13GaussianContinuumError

set_option maxHeartbeats 13000000 in
theorem norm_phase_interval_le {t : ℝ} (ht : t ≠ 0) (l u : ℝ) :
    ‖∫ x : ℝ in l..u, phase (x*t)‖ ≤ 1/(Real.pi*|t|) := by
  let c : ℂ := ((2*Real.pi*t : ℝ) : ℂ)*Complex.I
  have hcre : c.re = 0 := by simp [c, Complex.mul_re]
  have hc : ‖c‖ = 2*Real.pi*|t| := by
    simp only [c,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
      Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hc0 : c ≠ 0 := by
    intro he
    have hn : 0 < 2*Real.pi*|t| := by positivity
    rw [he,norm_zero] at hc
    linarith
  have heq (x : ℝ) : phase (x*t) = Complex.exp (c*(x : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  simp_rw [heq]
  refine (B13WaveIntegral.norm_interval_exp_le hcre hc0 l u).trans_eq ?_
  rw [hc]
  rw [show 2*Real.pi*|t| = 2*(Real.pi*|t|) by ring,div_mul_eq_div_div]
  norm_num

set_option maxHeartbeats 13000000 in
theorem norm_cutoff_continuum_le {a T t : ℝ} (hT : 0 ≤ T) {v l r : ℕ} (hv : 0 < v) :
    ‖(cutoffDifference a T t : ℂ)*continuum v l r t‖ ≤
      (1/(Real.pi*v))*|cutoffDifference a T t/t| := by
  by_cases ht : t = 0
  · subst t
    simp [cutoffDifference,hT]
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold continuum
    simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    have hd (x y : ℝ) := norm_phase_interval_le ht x y
    calc
      _ ≤ |cutoffDifference a T t| * ((v : ℝ)⁻¹*(1/(Real.pi*|t|))) := by
        gcongr
        apply hd
      _ = _ := by
        rw [abs_div]
        field_simp [Real.pi_pos.ne',(by exact_mod_cast hv.ne' : (v : ℝ) ≠ 0),
          (abs_pos.mpr ht).ne']

set_option maxHeartbeats 13000000 in
theorem norm_cutoff_continuum_sq_le {a T t : ℝ} (hT : 0 ≤ T) {v l r : ℕ} (hv : 0 < v) :
    ‖(cutoffDifference a T t : ℂ)*continuum v l r t‖^2 ≤
      (1/(Real.pi*v))^2*(cutoffDifference a T t/t)^2 := by
  simpa only [mul_pow,sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_cutoff_continuum_le hT (l := l) (r := r) hv) 2

set_option maxHeartbeats 13000000 in
theorem norm_local_cutoff_integral_le {a T R : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    (hwide : 1 ≤ Real.pi*a*T^2) {v l r : ℕ} (hv : 0 < v)
    (A : ℝ → ℂ) (hA : Continuous A) :
    ‖∫ t : ℝ in Set.Icc (-R) R, A t*(cutoffDifference a T t : ℂ)*continuum v l r t‖ ≤
      Real.sqrt (∫ t : ℝ in Set.Icc (-R) R, ‖A t‖^2) *
        (1/(Real.pi*v))*Real.sqrt (4*Real.sqrt (Real.pi*a)) := by
  let S := Set.Icc (-R) R
  let ν := volume.restrict S
  let E (t : ℝ) := (cutoffDifference a T t : ℂ)*continuum v l r t
  let F (t : ℝ) := (cutoffDifference a T t/t)^2
  let D : ℝ := 1/(Real.pi*v)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC := continuous_continuum v l r
  have hE : Measurable E := by
    apply Measurable.mul
    exact Complex.continuous_ofReal.measurable.comp (measurable_cutoffDifference a T)
    exact hC.measurable
  have hFsq : Integrable F ν := by
    have hbound (t : ℝ) : F t ≤ (Real.pi*a)^2*t^2 := by
      simpa only [F,sq_abs,mul_pow] using pow_le_pow_left₀
        (abs_nonneg (cutoffDifference a T t/t)) (abs_cutoffDifference_ratio_le ha.le hT hwide t) 2
    have hm : Integrable (fun t : ℝ => (Real.pi*a)^2*t^2) ν :=
      (show Continuous (fun t : ℝ => (Real.pi*a)^2*t^2) by fun_prop).continuousOn.integrableOn_Icc
    refine hm.mono' (((measurable_cutoffDifference a T).div measurable_id).pow_const 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun t => (Real.norm_of_nonneg (sq_nonneg (cutoffDifference a T t/t))).symm ▸ hbound t
  have hAsq : Integrable (fun t => ‖A t‖^2) ν :=
    (hA.norm.pow 2).continuousOn.integrableOn_Icc
  have hEsq : Integrable (fun t => ‖E t‖^2) ν := by
    refine (hFsq.const_mul (D^2)).mono' (hE.norm.pow_const 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun t => (Real.norm_of_nonneg (sq_nonneg ‖E t‖)).symm ▸
      norm_cutoff_continuum_sq_le hT hv
  have hAlp : MemLp (fun t => ‖A t‖) 2 ν :=
    (memLp_two_iff_integrable_sq hA.norm.aestronglyMeasurable).2 hAsq
  have hElp : MemLp (fun t => ‖E t‖) 2 ν :=
    (memLp_two_iff_integrable_sq hE.norm.aestronglyMeasurable).2 hEsq
  have hLp := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν)
    (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ (fun t => norm_nonneg (A t))) (ae_of_all _ (fun t => norm_nonneg (E t)))
    (by simpa using hAlp) (by simpa using hElp)
  have hEbound : (∫ t : ℝ, ‖E t‖^2 ∂ν) ≤ D^2*(4*Real.sqrt (Real.pi*a)) := by
    calc
      _ ≤ ∫ t : ℝ, D^2*F t ∂ν := integral_mono hEsq (hFsq.const_mul _) fun t =>
        norm_cutoff_continuum_sq_le hT hv
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_cutoffDifference_ratio_sq_le (R := R) ha hT hwide) (sq_nonneg _)
  have hmult : (fun t => A t*(cutoffDifference a T t : ℂ)*continuum v l r t) =
      fun t => A t*E t := by
    funext t
    rw [mul_assoc]
  rw [hmult]
  change ‖∫ t : ℝ, A t*E t ∂ν‖ ≤ _
  calc
    _ ≤ ∫ t : ℝ, ‖A t‖*‖E t‖ ∂ν := by
      simpa only [norm_mul] using norm_integral_le_integral_norm (fun t => A t*E t)
    _ ≤ Real.sqrt (∫ t : ℝ, ‖A t‖^2 ∂ν)*Real.sqrt (∫ t : ℝ, ‖E t‖^2 ∂ν) := by
      simpa only [Real.rpow_two,← Real.sqrt_eq_rpow] using hLp
    _ ≤ _ := by
      have hs := Real.sqrt_le_sqrt hEbound
      rw [Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD] at hs
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs
        (Real.sqrt_nonneg (∫ t : ℝ, ‖A t‖^2 ∂ν))

set_option maxHeartbeats 13000000 in
theorem norm_global_cutoff_integral_le {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hwide : 1 ≤ Real.pi*a*T^2) {v l r : ℕ} (hv : 0 < v)
    (A : ℝ → ℂ) (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ t, ‖A t‖ ≤ M) :
    ‖∫ t : ℝ, A t*(cutoffDifference a T t : ℂ)*continuum v l r t‖ ≤
      Real.sqrt (∫ t : ℝ in Set.Icc (-1) 1, ‖A t‖^2) *
        (1/(Real.pi*v))*Real.sqrt (4*Real.sqrt (Real.pi*a)) +
      (M/(Real.pi*v))*Real.sqrt (Real.pi/(Real.pi*a)) := by
  let S := Set.Icc (-1 : ℝ) 1
  let P (t : ℝ) := A t*(cutoffDifference a T t : ℂ)*continuum v l r t
  let G (t : ℝ) := Real.exp (-(Real.pi*a)*t^2)
  let D : ℝ := 1/(Real.pi*v)
  have hG : Integrable G := integrable_exp_neg_mul_sq (mul_pos Real.pi_pos ha)
  have hG0 (t : ℝ) : 0 ≤ G t := Real.exp_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : Measurable P := (hA.measurable.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_cutoffDifference a T))).mul
      (continuous_continuum v l r).measurable
  have hlocal : IntegrableOn P S := by
    have hdom : IntegrableOn (fun t => ‖A t‖*‖continuum v l r t‖) S :=
      (hA.norm.mul (continuous_continuum v l r).norm).continuousOn.integrableOn_Icc
    refine hdom.mono' hP.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    simp only [P,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    gcongr
    exact (mul_le_mul_of_nonneg_left (abs_cutoffDifference_le_one ha.le T t) (norm_nonneg _)).trans_eq
      (mul_one _)
  have htailPoint (t : ℝ) (ht : t ∈ Sᶜ) : ‖P t‖ ≤ (M*D)*G t := by
    have ht' : 1 < |t| := by
      apply lt_of_not_ge
      intro h
      exact ht (abs_le.mp h)
    have htT : ¬ |t| ≤ T := not_le_of_gt (hT1.trans_lt ht')
    have hratio : |cutoffDifference a T t/t| ≤ G t := by
      rw [cutoffDifference,ite_eq_right htT,zero_sub,abs_div,abs_neg,abs_of_nonneg (Real.exp_nonneg _)]
      exact div_le_self (Real.exp_nonneg _) ht'.le
    unfold P
    rw [mul_assoc,norm_mul]
    calc
      _ ≤ M*(D*|cutoffDifference a T t/t|) :=
        mul_le_mul (hAM t) (norm_cutoff_continuum_le hT hv) (norm_nonneg _) hM
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have htail : IntegrableOn P Sᶜ := by
    refine (hG.const_mul (M*D)).integrableOn.mono' hP.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc.compl] with t ht
    exact htailPoint t ht
  have hPInt : Integrable P := by
    rw [← integrableOn_univ, ← Set.union_compl_self S]
    exact hlocal.union htail
  have hTail : ‖∫ t in Sᶜ, P t‖ ≤ (M*D)*Real.sqrt (Real.pi/(Real.pi*a)) := by
    calc
      _ ≤ ∫ t in Sᶜ, ‖P t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Sᶜ, (M*D)*G t := by
        apply integral_mono_ae htail.norm (hG.const_mul _).integrableOn
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc.compl] with t ht
        exact htailPoint t ht
      _ ≤ ∫ t : ℝ, (M*D)*G t :=
        setIntegral_le_integral ((hG.const_mul _)) (ae_of_all _ fun t => mul_nonneg (mul_nonneg hM hD) (hG0 t))
      _ = _ := by rw [integral_const_mul]; unfold G; rw [integral_gaussian]
  change ‖∫ t : ℝ, P t‖ ≤ _
  rw [← integral_add_compl measurableSet_Icc hPInt]
  refine (norm_add_le _ _).trans (add_le_add (norm_local_cutoff_integral_le ha hT hwide hv A hA) ?_)
  simpa only [D,mul_one_div] using hTail

end B13GaussianContinuumError
end

section
open Finset ArithmeticFunction MeasureTheory Filter Asymptotics Topology
open scoped ArithmeticFunction.Moebius
open B13BilateralVaughanReductionProof DyadicMixedB4Scale
open DyadicMixedB4Geometric DyadicMixedB4Fourier DyadicMixedB4ArcDecomposition

namespace B13MiddleCentralSupport

noncomputable section
open scoped Classical

def trim (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (63 / 64 : ℝ)⌋₊

def rootCut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊

def middleStepBound (n : ℕ) : ℕ := cutoffU n*rootCut n

set_option maxHeartbeats 13000000 in
theorem middleStepBound_le_power (n : ℕ) (hn : 0 < n) :
    (middleStepBound n : ℝ) ≤ (n : ℝ)^(9 / 16 : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold middleStepBound rootCut
  delta cutoffU
  push_cast
  calc
    _ ≤ (n : ℝ)^(1/16 : ℝ)*(n : ℝ)^(1/2 : ℝ) :=
      mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn']; norm_num

 
set_option maxHeartbeats 13000000 in
theorem eventually_middle_width : ∀ᶠ n : ℕ in atTop, 16*cutoffH n*middleStepBound n ≤ n := by
  have limit : Tendsto (fun n : ℕ => (Real.log n)^2/(n : ℝ)^(5/48 : ℝ)) atTop (𝓝 0) := by
    have asymptotic := (isLittleO_log_rpow_rpow_atTop (2 : ℕ) (show (0 : ℝ) < 5/48 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast, Function.comp_def] using asymptotic.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, limit.eventually_lt_const (show (0 : ℝ) < 1/65536 by norm_num)] with n hn small
  have hn' : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hb : (cutoffB n : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
  have hs := middleStepBound_le_power n hn'
  have hlog := log2_le_four_log n hn
  have h : (16 : ℝ)*(cutoffH n : ℝ)*middleStepBound n ≤ n := by
    calc
      _ = 4096*(cutoffB n : ℝ)*(Nat.log 2 (n+2) : ℝ)^2*middleStepBound n := by
        delta cutoffH
        push_cast
        ring
      _ ≤ 4096*((n : ℝ)^(1/3 : ℝ))*(4*Real.log n)^2*((n : ℝ)^(9/16 : ℝ)) := by gcongr
      _ = (n : ℝ)^(43/48 : ℝ)*(65536*(Real.log n)^2) := by
        have heq : (n : ℝ)^(43/48 : ℝ) = (n : ℝ)^(1/3 : ℝ)*(n : ℝ)^(9/16 : ℝ) := by
          rw [← Real.rpow_add hnR]
          norm_num
        rw [heq]
        ring
      _ ≤ (n : ℝ)^(43/48 : ℝ)*(n : ℝ)^(5/48 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have absorbed := (div_lt_iff₀ (show 0 < (n : ℝ)^(5/48 : ℝ) by positivity)).mp small
        linarith only [absorbed]
      _ = _ := by rw [← Real.rpow_add hnR]; norm_num
  exact_mod_cast h

set_option maxHeartbeats 13000000 in
theorem central_cofactor {n k b : ℕ} (hn : 0 < n) (hk : trim n < k) (hkn : k ≤ n)
    (hb : cofactorCap n < b) (hbr : b ≤ rootCut n) (hdiv : b ∣ k) :
    cutoffB n < k/b ∧ k/b ≤ upperCut n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsmall : cutoffB n * b ≤ trim n := by
    have hlo := Nat.floor_le (Real.rpow_nonneg hn0 (1 / 3 : ℝ))
    have hbrR : (b : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      (by exact_mod_cast hbr : (b : ℝ) ≤ (rootCut n : ℝ)).trans (Nat.floor_le (by positivity))
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ)*(n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul hlo hbrR (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (1 / 3 + 1 / 2 : ℝ) := (Real.rpow_add hnpos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hlarge : n < (upperCut n+1)*b := by
    have h1 : (n : ℝ) ^ (2 / 3 : ℝ) < (upperCut n : ℝ)+1 := Nat.lt_floor_add_one _
    have h2 : (n : ℝ) ^ (111 / 256 : ℝ) < (b : ℝ) :=
      Nat.lt_of_floor_lt hb
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_le _).trans_lt hb
    have h : (n : ℝ) < ((upperCut n : ℝ)+1)*b := by
      calc
        _ ≤ (n : ℝ) ^ (2 / 3 + 111 / 256 : ℝ) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1
            (by norm_num : (1 : ℝ) ≤ 2 / 3 + 111 / 256)
        _ = (n : ℝ) ^ (2 / 3 : ℝ)*(n : ℝ) ^ (111 / 256 : ℝ) :=
          Real.rpow_add (by positivity) _ _
        _ < _ := mul_lt_mul h1 h2.le (by positivity) (by positivity)
    exact_mod_cast h
  have he := Nat.div_mul_cancel hdiv
  constructor
  · by_contra hh
    have hle := Nat.mul_le_mul_right b (le_of_not_gt hh)
    rw [he] at hle
    exact (not_le_of_gt hk) (hle.trans hsmall)
  · by_contra hh
    have hge := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (lt_of_not_ge hh))
    rw [he] at hge
    exact (not_le_of_gt hlarge) (hge.trans hkn)

def frozenRight (n : ℕ) (gate : ℕ → Prop) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors with cutoffB n < a ∧ a ≤ upperCut n ∧ cutoffU n < k/a ∧
      k/a ≤ ⌊(n : ℝ) ^ (33 / 64 : ℝ)⌋₊ ∧ (k/a).Prime ∧ ¬k/a ∣ n ∧
      cofactorCap n < k/a ∧ k/a ≤ rootCut n,
    (-(∑ d ∈ a.divisors with d ≤ cutoffU n ∧ gate (d*(k/a)), (μ d : ℝ)))*vonMangoldt (k/a)

set_option maxHeartbeats 13000000 in
theorem frozenRight_eq_prime_rows (n k : ℕ) (gate : ℕ → Prop) (hn : 0 < n)
    (hk : trim n < k) (hkn : k ≤ n) :
    frozenRight n gate k =
      ∑ b ∈ k.divisors with b.Prime ∧ ¬b ∣ n ∧ cofactorCap n < b ∧ b ≤ rootCut n,
        (-(∑ d ∈ (k/b).divisors with d ≤ cutoffU n ∧ gate (d*b), (μ d : ℝ)))*vonMangoldt b := by
  let bound := (⌊(n : ℝ) ^ (33 / 64 : ℝ)⌋₊ : ℕ)
  let valid (b : ℕ) : Prop := b.Prime ∧ ¬b ∣ n ∧ cofactorCap n < b ∧ b ≤ rootCut n
  let w (a b : ℕ) : ℝ :=
    (-(∑ d ∈ a.divisors, if d ≤ cutoffU n ∧ gate (d*b) then (μ d : ℝ) else 0))*vonMangoldt b
  let band (a b : ℕ) : Prop := cutoffB n < a ∧ a ≤ upperCut n ∧ cutoffU n < b ∧ b ≤ bound
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb1 : cutoffU n ≤ cofactorCap n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hb2 : rootCut n ≤ bound :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  unfold frozenRight
  simp only [sum_filter]
  change (∑ a ∈ k.divisors, if cutoffB n < a ∧ a ≤ upperCut n ∧ cutoffU n < k/a ∧
      k/a ≤ bound ∧ valid (k/a) then w a (k/a) else 0) = _
  calc
    _ = ∑ x ∈ k.divisorsAntidiagonal, if band x.1 x.2 ∧ valid x.2 then w x.1 x.2 else 0 := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b => if band a b ∧ valid b then w a b else 0)]
      exact sum_congr rfl fun a _ => by simp only [band, and_assoc]
    _ = ∑ x ∈ k.divisorsAntidiagonal, if valid x.2 then w x.1 x.2 else 0 := by
      apply sum_congr rfl
      intro x hx
      by_cases h : valid x.2
      · have hdiv := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
        have hq : k/x.2 = x.1 := by
          rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1,
            Nat.mul_div_cancel _ (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx).bot_lt]
        have hcentral := central_cofactor hn hk hkn h.2.2.1 h.2.2.2 hdiv
        rw [hq] at hcentral
        have hw : band x.1 x.2 := ⟨hcentral.1,hcentral.2,hb1.trans_lt h.2.2.1,
          h.2.2.2.trans hb2⟩
        simp [h,hw]
      · simp [h]
    _ = _ := Nat.sum_divisorsAntidiagonal' (fun a b => if valid b then w a b else 0)

def selectedPrimes (n : ℕ) : Finset ℕ :=
  (Ioc (cofactorCap n) (rootCut n)).filter (fun b => b.Prime ∧ ¬b ∣ n)

set_option maxHeartbeats 13000000 in
theorem selected_step_injective (n : ℕ) (hn : 0 < n) {b₁ b₂ d₁ d₂ : ℕ}
    (hb₁ : b₁ ∈ selectedPrimes n) (hb₂ : b₂ ∈ selectedPrimes n)
    (_hd₁ : d₁ ∈ Icc 1 (cutoffU n)) (hd₂ : d₂ ∈ Icc 1 (cutoffU n))
    (he : d₁*b₁ = d₂*b₂) : b₁ = b₂ ∧ d₁ = d₂ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : cutoffU n ≤ cofactorCap n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hb₁' := mem_filter.mp hb₁
  have hb₂' := mem_filter.mp hb₂
  have hb₁d₂ : ¬b₁ ∣ d₂ := by
    intro h
    have ht : d₂ < b₁ := (mem_Icc.mp hd₂).2.trans_lt (hU.trans_lt (mem_Ioc.mp hb₁'.1).1)
    exact (not_le_of_gt ht) (Nat.le_of_dvd (mem_Icc.mp hd₂).1 h)
  have hbb : b₁ ∣ d₂*b₂ := he ▸ dvd_mul_left b₁ d₁
  have hdiv := (hb₁'.2.1.dvd_mul.mp hbb).resolve_left hb₁d₂
  have hbe := (Nat.prime_dvd_prime_iff_eq hb₁'.2.1 hb₂'.2.1).mp hdiv
  exact ⟨hbe,Nat.eq_of_mul_eq_mul_right hb₂'.2.1.pos (by simpa only [hbe] using he)⟩

set_option maxHeartbeats 13000000 in
theorem frozenRight_eq_step_rows (n k : ℕ) (gate : ℕ → Prop) (hn : 0 < n)
    (hk : trim n < k) (hkn : k ≤ n) :
    frozenRight n gate k = ∑ b ∈ selectedPrimes n,
      ∑ d ∈ (Icc 1 (cutoffU n)).filter (fun d => gate (d*b) ∧ d*b ∣ k),
        -(μ d : ℝ)*vonMangoldt b := by
  rw [frozenRight_eq_prime_rows n k gate hn hk hkn]
  have hk0 : 0 < k := (Nat.zero_le _).trans_lt hk
  let part := (selectedPrimes n).filter (fun b => b ∣ k)
  have hbset : k.divisors.filter (fun b =>
      b.Prime ∧ ¬b ∣ n ∧ cofactorCap n < b ∧ b ≤ rootCut n) = part := by
    ext b
    simp only [part, selectedPrimes, mem_filter, mem_Ioc, Nat.mem_divisors]
    have hkne := hk0.ne'
    tauto
  rw [hbset]
  let row (b : ℕ) : ℝ := ∑ d ∈ (Icc 1 (cutoffU n)).filter (fun d => gate (d*b) ∧ d*b ∣ k),
    -(μ d : ℝ)*vonMangoldt b
  change _ = ∑ b ∈ selectedPrimes n, row b
  calc
    _ = ∑ b ∈ part, row b := by
      refine sum_congr rfl fun b hb => ?_
      have hkdiv := (mem_filter.mp (show b ∈ part from hb)).2
      have hkb : 0 < k/b := by
        exact Nat.div_pos (Nat.le_of_dvd hk0 hkdiv)
          ((mem_filter.mp (mem_filter.mp (show b ∈ part from hb)).1).2.1.pos)
      have hset : (k/b).divisors.filter (fun d => d ≤ cutoffU n ∧ gate (d*b)) =
          (Icc 1 (cutoffU n)).filter (fun d => gate (d*b) ∧ d*b ∣ k) := by
        ext d
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd,_⟩,hU,hg⟩
          exact ⟨⟨Nat.one_le_of_lt (Nat.pos_of_dvd_of_pos hd hkb),hU⟩,hg,
            by simpa only [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hkdiv).mp hd⟩
        · rintro ⟨⟨_,hU⟩,hg,hd⟩
          exact ⟨⟨(Nat.dvd_div_iff_mul_dvd hkdiv).mpr (by simpa only [Nat.mul_comm] using hd),
            hkb.ne'⟩,hU,hg⟩
      rw [hset, ← sum_neg_distrib, sum_mul]
    _ = _ := by
      refine sum_subset (filter_subset _ _) fun b _ hb => ?_
      apply sum_eq_zero
      intro d hd
      exfalso
      have hkdiv := (dvd_mul_left b d).trans (mem_filter.mp hd).2.2
      exact hb (mem_filter.mpr ⟨by assumption,hkdiv⟩)

set_option maxHeartbeats 13000000 in
theorem middle_resonant_denominators {n b d : ℕ} (hn : 0 < n)
    (hb : cofactorCap n < b) (hp : b.Prime) (hd : 0 < d) (hdU : d ≤ cutoffU n) :
    (Icc 1 (cutoffB n)).filter (fun q => q ∣ d*b) = d.divisors := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hUB : cutoffU n ≤ cutoffB n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hBC : cutoffB n ≤ cofactorCap n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  ext q
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hq0,hqB⟩,hq⟩
    have hlt := hqB.trans_lt (hBC.trans_lt hb)
    have hcp : q.Coprime b := (hp.coprime_iff_not_dvd.mpr fun h =>
      (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h)).symm
    exact ⟨hcp.dvd_of_dvd_mul_right hq, hd.ne'⟩
  · rintro ⟨hq,_⟩
    have hbound := Nat.le_of_dvd hd hq
    exact ⟨⟨Nat.one_le_of_lt (Nat.pos_of_dvd_of_pos hq hd),
      hbound.trans (hdU.trans hUB)⟩, hq.trans (dvd_mul_right d b)⟩

set_option maxHeartbeats 13000000 in
theorem full_circle_convolution (n : ℕ) (S : Finset ℕ) (A B : ℕ → ℂ)
    (hS : ∀ m ∈ S, m ≤ n) :
    (∫ t : ℝ in 0..1,
      (∑ m ∈ S, A m*phase ((m : ℝ)*t)) *
      (∑ k ∈ S, B k*phase ((k : ℝ)*t)) * phase (-(n : ℝ)*t)) =
      ∑ m ∈ S, if n-m ∈ S then A m*B (n-m) else 0 := by
  let term (m k : ℕ) (t : ℝ) := A m*B k*mode ((m : ℤ)+k-n) t
  have hcont (m k : ℕ) : Continuous (term m k) :=
    continuous_const.mul (continuous_mode ((m : ℤ)+k-n))
  calc
    _ = ∫ t : ℝ in 0..1, ∑ m ∈ S, ∑ k ∈ S, term m k t := by
      apply intervalIntegral.integral_congr
      intro t _
      change ((∑ m ∈ S, A m*phase ((m : ℝ)*t)) *
        (∑ k ∈ S, B k*phase ((k : ℝ)*t))) * phase (-(n : ℝ)*t) =
        ∑ m ∈ S, ∑ k ∈ S, term m k t
      rw [sum_mul_sum, sum_mul]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      unfold term
      have hp : phase ((m : ℝ)*t)*phase ((k : ℝ)*t)*phase (-(n : ℝ)*t) =
          mode ((m : ℤ)+k-n) t := by
        simp only [phase, ← Complex.exp_add, mode, frequency]
        congr 1
        push_cast
        ring
      rw [← hp]
      ring
    _ = ∑ m ∈ S, ∑ k ∈ S, ∫ t : ℝ in 0..1, term m k t := by
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        exact fun k _ => (hcont m k).intervalIntegrable _ _
      · exact fun m _ => (continuous_finsetSum _ fun k _ => hcont m k).intervalIntegrable _ _
    _ = _ := by
      refine sum_congr rfl fun m hm => ?_
      simp only [term, intervalIntegral.integral_const_mul, mode_integral]
      have hzero (k : ℕ) : (m : ℤ)+k-n = 0 ↔ k = n-m := by
        have hm' := hS m hm
        omega
      simp only [hzero, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq']

def centralIndices (n : ℕ) : Finset ℕ := Ioo (trim n) (n-trim n)

def rightItems (n : ℕ) (gate : ℕ → Prop) : Finset (Σ _ : ℕ, ℕ) :=
  (selectedPrimes n).sigma fun b => (Icc 1 (cutoffU n)).filter (fun d => gate (d*b))

def itemStep (i : Σ _ : ℕ, ℕ) : ℕ := i.2*i.1

def itemWeight (i : Σ _ : ℕ, ℕ) : ℂ := -(μ i.2 : ℂ)*(vonMangoldt i.1 : ℂ)

set_option maxHeartbeats 13000000 in
theorem itemStep_bounds {n : ℕ} {gate : ℕ → Prop} {i : Σ _ : ℕ, ℕ} (h : i ∈ rightItems n gate) :
    0 < itemStep i ∧ itemStep i ≤ middleStepBound n := by
  obtain ⟨hb,hd⟩ := mem_sigma.mp h
  have hb' := mem_Ioc.mp (mem_filter.mp hb).1
  have hd' := mem_Icc.mp (mem_filter.mp hd).1
  exact ⟨Nat.mul_pos hd'.1 (Nat.zero_lt_of_lt hb'.1),Nat.mul_le_mul hd'.2 hb'.2⟩

set_option maxHeartbeats 13000000 in
private theorem sum_central_multiples (n v : ℕ) (hv : 0 < v) (F : ℕ → ℂ) :
    (∑ k ∈ (centralIndices n).filter (fun k => v ∣ k), F k) =
      ∑ j ∈ Ioc (trim n/v) ((n-trim n-1)/v), F (v*j) := by
  symm
  refine sum_bij (fun j _ => v*j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    have hl' := (Nat.div_lt_iff_lt_mul hv).mp hl
    have hu' := (Nat.le_div_iff_mul_le hv).mp hu
    rw [Nat.mul_comm j v] at hl' hu'
    exact mem_filter.mpr ⟨mem_Ioo.mpr (by omega),dvd_mul_right v j⟩
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hv he
  · intro k hk
    obtain ⟨hk',hdiv⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hk'
    have he := Nat.div_mul_cancel hdiv
    have hupper : k ≤ n-trim n-1 := by omega
    refine ⟨k/v,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hv).mpr ?_,
      (Nat.le_div_iff_mul_le hv).mpr ?_⟩,Nat.mul_div_cancel' hdiv⟩
    · rwa [he]
    · rwa [he]
  · intro j _
    rfl

set_option maxHeartbeats 13000000 in
theorem central_right_polynomial_eq_waves (n : ℕ) (gate : ℕ → Prop) (hn : 0 < n) (t : ℝ) :
    (∑ k ∈ centralIndices n, (frozenRight n gate k : ℂ)*phase ((k : ℝ)*t)) =
      ∑ i ∈ rightItems n gate, itemWeight i *
        wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i) t := by
  let F (k : ℕ) := phase ((k : ℝ)*t)
  calc
    _ = ∑ k ∈ centralIndices n, ∑ i ∈ (rightItems n gate).filter (fun i => itemStep i ∣ k),
        itemWeight i*F k := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁,hk₂⟩ := mem_Ioo.mp hk
      rw [frozenRight_eq_step_rows n k gate hn hk₁ (by omega)]
      push_cast
      unfold rightItems
      rw [Finset.filter_sigma, Finset.sum_sigma]
      simp only [Finset.sum_mul, itemStep, itemWeight, F]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      apply Finset.sum_congr
      · ext d
        constructor
        · intro hd
          have h := Finset.mem_filter.mp hd
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h.1, h.2.1⟩, h.2.2⟩
        · intro hd
          have h := Finset.mem_filter.mp hd
          have hg := Finset.mem_filter.mp h.1
          exact Finset.mem_filter.mpr ⟨hg.1, hg.2, h.2⟩
      · intro d _
        rfl
    _ = ∑ i ∈ rightItems n gate, ∑ k ∈ (centralIndices n).filter (fun k => itemStep i ∣ k),
        itemWeight i*F k := by simp only [sum_filter]; rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_central_multiples n (itemStep i) (itemStep_bounds hi).1]
      rw [wave,mul_sum]

set_option maxHeartbeats 13000000 in
theorem full_circle_frozen_step (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n) :
    (∫ t : ℝ in 0..1,
      (∑ m ∈ centralIndices n, A m*phase ((m : ℝ)*t)) *
      (∑ k ∈ centralIndices n, (frozenRight n gate k : ℂ)*phase ((k : ℝ)*t)) *
      phase (-(n : ℝ)*t)) =
      ∑ m ∈ centralIndices n, A m*∑ b ∈ selectedPrimes n,
        ∑ d ∈ (Icc 1 (cutoffU n)).filter (fun d => gate (d*b) ∧ d*b ∣ n-m),
          -(μ d : ℂ)*(vonMangoldt b : ℂ) := by
  have hs (m : ℕ) (hm : m ∈ centralIndices n) : m ≤ n := by
    have hh := (mem_Ioo.mp hm).2
    omega
  rw [full_circle_convolution n (centralIndices n) A
    (fun k => (frozenRight n gate k : ℂ)) hs]
  refine sum_congr rfl fun m hm => ?_
  have hh := mem_Ioo.mp hm
  have hkn : n-m ∈ centralIndices n := mem_Ioo.mpr (by omega)
  rw [ite_eq_left hkn]
  have hk := frozenRight_eq_step_rows n (n-m) gate hn (mem_Ioo.mp hkn).1 (Nat.sub_le ..)
  rw [hk]
  push_cast
  rfl

set_option maxHeartbeats 13000000 in
theorem minorIntegral_eq_full_sub_major (f : ℝ → ℂ) {major : Set ℝ}
    (hf : Continuous f) (hm : MeasurableSet major) :
    (∫ t : ℝ in 0..1, majorᶜ.indicator f t) =
      (∫ t : ℝ in 0..1, f t) - (∫ t : ℝ in 0..1, major.indicator f t) := by
  have hsum : (∫ t : ℝ in 0..1, f t) = (∫ t : ℝ in 0..1, major.indicator f t) +
      (∫ t : ℝ in 0..1, majorᶜ.indicator f t) := by
    rw [← intervalIntegral.integral_add (indicator_intervalIntegrable hf hm)
      (indicator_intervalIntegrable hf hm.compl)]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ major <;> simp [ht]
  rw [hsum]
  ring

end

end B13MiddleCentralSupport
end

section
open Finset B13BilateralVaughanReductionProof
open B13GaussianMajorKernel B13MiddleCentralSupport

namespace B13GaussianEndpoints

noncomputable def lower (n v : ℕ) : ℝ := (v : ℝ)*(((trim n/v : ℕ) : ℝ)+1)

noncomputable def upper (n v : ℕ) : ℝ := (v : ℝ)*((((n-trim n-1)/v : ℕ) : ℝ)+1)

set_option maxHeartbeats 13000000 in
theorem rounded_endpoint_bounds (n v : ℕ) (hv : 0 < v) (ht : 2*trim n+1 ≤ n) :
    lower n v ≤ upper n v ∧ lower n v ≤ (trim n : ℝ)+v ∧ (n-trim n : ℕ) ≤ upper n v := by
  have hfloor : trim n/v ≤ (n-trim n-1)/v := Nat.div_le_div_right (by omega)
  have hlow : v*(trim n/v) ≤ trim n := by
    rw [Nat.mul_comm v]
    exact Nat.div_mul_le_self _ _
  have hu : n-trim n ≤ v*((n-trim n-1)/v+1) := by
    have hrem : (n-trim n-1)%v < v := Nat.mod_lt _ hv
    have he := Nat.mod_add_div (n-trim n-1) v
    rw [Nat.mul_add,Nat.mul_one]
    omega
  unfold lower upper
  constructor
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hfloor 1) (by positivity)
  · constructor
    · have hx : (v : ℝ)*((trim n/v : ℕ) : ℝ) ≤ trim n := by exact_mod_cast hlow
      linarith only [hx, mul_add (v : ℝ) ((trim n/v : ℕ) : ℝ) 1]
    · exact_mod_cast hu

set_option maxHeartbeats 13000000 in
theorem norm_smoothed_endpoint_le {n v k L : ℕ} {T : ℝ}
    (hv : 0 < v) (hord : 2*trim n+1 ≤ n) (hT : 0 < T)
    (hL : 0 < L) (hLv : 2*v ≤ L) (hkL : trim n+L ≤ k) (hkU : k+L ≤ n-trim n) :
    ‖smoothedInterval ((T⁻¹)^2) (lower n v) (upper n v) k - 1‖ ≤
      4*T⁻¹/(L : ℝ) := by
  obtain ⟨hord',hl,hu⟩ := rounded_endpoint_bounds n v hv hord
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hLv' : 2*(v : ℝ) ≤ L := by exact_mod_cast hLv
  have hkL' : (trim n : ℝ)+L ≤ k := by exact_mod_cast hkL
  have hkU' : (k : ℝ)+L ≤ (n-trim n : ℕ) := by exact_mod_cast hkU
  have hlk : lower n v < k := by linarith only [hl,hLv',hkL',hLr]
  have hku : (k : ℝ) ≤ upper n v := by linarith only [hu,hkU',hLr]
  have hdl : (L : ℝ)/2 ≤ |lower n v-k| := by
    rw [abs_of_neg (sub_neg.mpr hlk)]
    linarith only [hl,hLv',hkL',hLr]
  have hdu : (L : ℝ)/2 ≤ |upper n v-k| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hku)]
    linarith only [hu,hkU',hLr]
  have ha : 0 < (T⁻¹)^2 := pow_pos (inv_pos.mpr hT) 2
  have h := smoothedInterval_approx ha (half_pos hLr) hord' hdl hdu
  rw [ite_eq_left ⟨hlk,hku⟩, Real.sqrt_sq (inv_nonneg.mpr hT.le)] at h
  refine h.trans ?_
  have hπ : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  calc
    _ ≤ 2*(T⁻¹/((L : ℝ)/2)) := by
      gcongr
      exact (by nlinarith only [mul_le_mul_of_nonneg_right hπ (half_pos hLr).le] :
        (L : ℝ)/2 ≤ Real.pi*((L : ℝ)/2))
    _ = _ := by ring

noncomputable def nearIndices (n L : ℕ) : Finset ℕ :=
  (centralIndices n).filter (fun m => m < trim n+L ∨ n-trim n < m+L)

set_option maxHeartbeats 13000000 in
theorem card_nearIndices_le (n L : ℕ) : (nearIndices n L).card ≤ 2*L := by
  let lo := Ico (trim n) (trim n+L)
  let hi := Ico (n-trim n-L) (n-trim n)
  have hsub : nearIndices n L ⊆ lo ∪ hi := by
    intro m hm
    obtain ⟨hc,he⟩ := mem_filter.mp hm
    obtain ⟨hml,hmu⟩ := mem_Ioo.mp hc
    rcases he with h|h
    · exact mem_union.mpr (Or.inl (mem_Ico.mpr ⟨hml.le,h⟩))
    · exact mem_union.mpr (Or.inr (mem_Ico.mpr ⟨by omega,hmu⟩))
  refine ((card_le_card hsub).trans (card_union_le ..)).trans ?_
  unfold lo hi
  simp only [Nat.card_Ico]
  omega

set_option maxHeartbeats 13000000 in
theorem farIndices_symm {n L m : ℕ} (hm : m ∈ centralIndices n) (hfar : m ∉ nearIndices n L) :
    trim n+L ≤ n-m ∧ n-m+L ≤ n-trim n := by
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hm
  have hl' : ¬m < trim n+L := fun h => hfar (mem_filter.mpr ⟨hm,Or.inl h⟩)
  have hu' : ¬n-trim n < m+L := fun h => hfar (mem_filter.mpr ⟨hm,Or.inr h⟩)
  omega

end B13GaussianEndpoints
end

section
open MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4ArcCenters
open B13GaussianMajorKernel B13MiddleResonantRiemann B13MiddleCentralSupport B13GaussianEndpoints

namespace B13GaussianMode

set_option maxHeartbeats 13000000 in
private theorem gaussian_doubleIntegral_eq (a l u x : ℝ) :
    (∫ t : ℝ, ∫ s : ℝ in Set.Ioc l u,
      phase (-(x*t))*frequencyWeight a t*phase (s*t)) = smoothedInterval a l u x := by
  let g (t : ℝ) := ∫ s : ℝ in Set.Ioc l u,
    Real.fourierChar (-(t*(s-x))) • frequencyWeight a t
  have he (t : ℝ) : (∫ s : ℝ in Set.Ioc l u,
      phase (-(x*t))*frequencyWeight a t*phase (s*t)) = g (-t) := by
    unfold g
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    have hp : ((Real.fourierChar (-(-t*(s-x))) : Circle) : ℂ) = phase ((s-x)*t) := by
      rw [show -(-t*(s-x)) = (s-x)*t by ring]
      rfl
    have hf : frequencyWeight a (-t) = frequencyWeight a t := by simp [frequencyWeight]
    change phase (-(x*t))*frequencyWeight a t*phase (s*t) =
      ((Real.fourierChar (-(-t*(s-x))) : Circle) : ℂ)*frequencyWeight a (-t)
    rw [hp,hf]
    rw [show (s-x)*t = -(x*t)+s*t by ring,phase_add]
    ring
  calc
    _ = ∫ t : ℝ, g (-t) := integral_congr_ae (ae_of_all _ he)
    _ = _ := integral_neg_eq_self g volume

set_option maxHeartbeats 13000000 in
theorem gaussian_continuum_eq {a x : ℝ} (n v : ℕ) (hv : 0 < v) (htrim : 2*trim n+1 ≤ n) :
    (∫ t : ℝ, phase (-(x*t))*frequencyWeight a t*
      continuum v (trim n/v) ((n-trim n-1)/v) t) =
    (v : ℝ)⁻¹ • smoothedInterval a (lower n v) (upper n v) x := by
  have horder := (rounded_endpoint_bounds n v hv htrim).1
  have hcont (t : ℝ) : continuum v (trim n/v) ((n-trim n-1)/v) t =
      (v : ℝ)⁻¹ • (∫ s : ℝ in Set.Ioc (lower n v) (upper n v), phase (s*t)) := by
    unfold continuum
    change (v : ℝ)⁻¹ • (∫ s : ℝ in lower n v..upper n v, phase (s*t)) = _
    rw [intervalIntegral.integral_of_le horder]
  have he (t : ℝ) :
      phase (-(x*t))*frequencyWeight a t*continuum v (trim n/v) ((n-trim n-1)/v) t =
      (v : ℝ)⁻¹ • (∫ s : ℝ in Set.Ioc (lower n v) (upper n v),
        phase (-(x*t))*frequencyWeight a t*phase (s*t)) := by
    rw [hcont,integral_const_mul]
    simp only [Algebra.smul_def]
    ring
  let f (t : ℝ) := ∫ s : ℝ in Set.Ioc (lower n v) (upper n v),
    phase (-(x*t))*frequencyWeight a t*phase (s*t)
  calc
    _ = ∫ t : ℝ, (v : ℝ)⁻¹ • f t := integral_congr_ae (ae_of_all _ he)
    _ = (v : ℝ)⁻¹ • (∫ t : ℝ, f t) := integral_smul _ _
    _ = _ := congrArg ((v : ℝ)⁻¹ • ·) (gaussian_doubleIntegral_eq a (lower n v) (upper n v) x)

set_option maxHeartbeats 13000000 in
theorem continuum_bounded (v l r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖continuum v l r t‖ ≤ C := by
  refine ⟨(v : ℝ)⁻¹*|(v : ℝ)*(r+1)-(v : ℝ)*(l+1)|,by positivity,fun t => ?_⟩
  unfold continuum
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg v))]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (v : ℝ)*(l+1)) (b := (v : ℝ)*(r+1)) (C := 1)
    (f := fun x : ℝ => phase (x*t)) (fun x _ => (norm_phase' (x*t)).le)
  exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using h) (by positivity)

set_option maxHeartbeats 13000000 in
theorem gaussian_mul_integrable {a C : ℝ} (ha : 0 < a) (_hC : 0 ≤ C)
    (F : ℝ → ℂ) (hF : Continuous F) (hbound : ∀ t, ‖F t‖ ≤ C) :
    Integrable (fun t => frequencyWeight a t*F t) := by
  have hG := integrable_exp_neg_mul_sq (mul_pos Real.pi_pos ha)
  refine (hG.const_mul C).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((frequencyWeight_integrable ha).aestronglyMeasurable.mul hF.aestronglyMeasurable)
  · rw [norm_mul,frequencyWeight,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _),mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound t) (Real.exp_nonneg _)

set_option maxHeartbeats 13000000 in
theorem cutoff_mul_eq_truncated_sub_gaussian {a T C : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (F : ℝ → ℂ) (hF : Continuous F) (hbound : ∀ t, ‖F t‖ ≤ C) :
    (∫ t : ℝ, (cutoffDifference a T t : ℂ)*F t) =
      (∫ t : ℝ in -T..T, F t) - ∫ t : ℝ, frequencyWeight a t*F t := by
  let S := Set.Icc (-T) T
  have hi : Integrable (S.indicator F) := hF.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hg := gaussian_mul_integrable ha hC F hF hbound
  have hp : (fun t => (cutoffDifference a T t : ℂ)*F t) =
      fun t => S.indicator F t-frequencyWeight a t*F t := by
    funext t
    have he : |t| ≤ T ↔ t ∈ S := abs_le
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      simp [cutoffDifference,he.mpr ht,frequencyWeight,sub_mul]
    · rw [Set.indicator_of_notMem ht]
      have hnot : ¬ |t| ≤ T := fun h => ht (he.mp h)
      rw [cutoffDifference,ite_eq_right hnot,zero_sub,Complex.ofReal_neg,neg_mul,zero_sub]
      rfl
  rw [hp,integral_sub hi hg,integral_indicator measurableSet_Icc,intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

end B13GaussianMode
end

section
open Finset ArithmeticFunction
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4ArcDecomposition DyadicMixedB4Geometric
open DyadicMixedB4MoebiusGauss DyadicMixedB4Ramanujan
open scoped ArithmeticFunction.Moebius

namespace B13RamanujanCentering

noncomputable def reducedRamanujan (q : ℕ) (k : ℤ) : ℂ :=
  if q = 1 then 1 else ramanujan q k

set_option maxHeartbeats 13000000 in
theorem reducedRamanujan_eq_unit_sum (q : ℕ) (k : ℤ) (hq : 0 < q) :
    reducedRamanujan q k =
      ∑ a ∈ range q with a.Coprime q, phase ((k : ℝ)*((a : ℝ)/q)) := by
  by_cases h : q = 1
  · subst q
    simp [reducedRamanujan,phase]
  · rw [reducedRamanujan,ite_eq_right h,ramanujan,numSet_eq_coprime_filter (by omega)]

set_option maxHeartbeats 13000000 in
theorem norm_reducedRamanujan_le (q : ℕ) (k : ℤ) (hq : 0 < q) :
    ‖reducedRamanujan q k‖ ≤ (q : ℝ) := by
  rw [reducedRamanujan_eq_unit_sum q k hq]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_phase',sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le ..).trans_eq (card_range q)

set_option maxHeartbeats 13000000 in
theorem ramanujan_divisors_total (d k : ℕ) (hd : 0 < d) :
    ∑ q ∈ d.divisors, reducedRamanujan q (k : ℤ) = if d ∣ k then (d : ℂ) else 0 := by
  classical
  let F (q : ℕ) := reducedRamanujan q (k : ℤ)
  let G (q : ℕ) : ℂ := if q ∣ k then (q : ℂ) else 0
  change (∑ q ∈ d.divisors, F q) = G d
  refine (sum_eq_iff_sum_mul_moebius_eq (f := F) (g := G)).mpr ?_ d hd
  intro q hq
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (μ a : ℂ)*G b)]
  by_cases hq1 : q = 1
  · subst q
    simp [F,G,reducedRamanujan]
  · let : NeZero q := ⟨hq.ne'⟩
    simpa only [F,G,reducedRamanujan,ite_eq_right hq1,moebiusComplex] using
      (ramanujan_moebius (q := q) (by omega) k).symm

set_option maxHeartbeats 13000000 in
theorem ramanujan_divisors_total_neg (d k : ℕ) (hd : 0 < d) :
    ∑ q ∈ d.divisors, reducedRamanujan q (-(k : ℤ)) = if d ∣ k then (d : ℂ) else 0 := by
  have hq (q : ℕ) : reducedRamanujan q (-(k : ℤ)) = (starRingEnd ℂ) (reducedRamanujan q (k : ℤ)) := by
    by_cases h : q = 1
    · simp [reducedRamanujan,h]
    · simp only [reducedRamanujan,ite_eq_right h,ramanujan,Int.cast_neg,neg_mul,phase_neg,map_sum]
  simp_rw [hq]
  rw [← map_sum (starRingEnd ℂ), ramanujan_divisors_total d k hd]
  by_cases h : d ∣ k <;> simp [h]

set_option maxHeartbeats 13000000 in
theorem ramanujan_centered_congruence (b d k : ℕ) (hd : 0 < d) :
    (if d*b ∣ k then (1 : ℂ) else 0) -
      (∑ q ∈ d.divisors, reducedRamanujan q (-(k : ℤ))) / (d*b : ℕ) =
      if d ∣ k then (if b ∣ k/d then (1 : ℂ) else 0) - 1/(b : ℂ) else 0 := by
  rw [ramanujan_divisors_total_neg d k hd]
  by_cases h : d ∣ k
  · have h' : d*b ∣ k ↔ b ∣ k/d := by
      obtain ⟨c,rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ hd, Nat.mul_dvd_mul_iff_left hd]
    simp only [ite_eq_left h, h', Nat.cast_mul, div_mul_eq_div_div,
      div_self (by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0)]
  · have h' : ¬d*b ∣ k := fun hh => h ((dvd_mul_right d b).trans hh)
    simp [h,h']

end B13RamanujanCentering
end

section
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4GcdHarmonic Finset

namespace B13MiddleNonresonance

set_option maxHeartbeats 13000000 in
private theorem sin_lower_of_band {x δ : ℝ} (hδ : 0 ≤ δ) (hl : δ ≤ x) (hu : x ≤ 1-δ) :
    2*δ ≤ |Real.sin (Real.pi*x)| := by
  by_cases hx : x ≤ 1/2
  · have h := Real.mul_le_sin (x := Real.pi*x) (mul_nonneg Real.pi_pos.le (hδ.trans hl))
        (by nlinarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
    have heq : 2/Real.pi*(Real.pi*x) = 2*x := by field_simp
    rw [heq] at h
    exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans (h.trans (le_abs_self _))
  · have hx0 : 0 ≤ 1-x := by linarith only [hδ,hu]
    have hx1 : 1-x ≤ 1/2 := by linarith only [le_of_not_ge hx]
    have h := Real.mul_le_sin (x := Real.pi*(1-x)) (by positivity)
        (by nlinarith only [mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le])
    have heq : 2/Real.pi*(Real.pi*(1-x)) = 2*(1-x) := by field_simp
    rw [heq, show Real.pi*(1-x) = Real.pi-Real.pi*x by ring, Real.sin_pi_sub] at h
    exact (by linarith only [hu] : 2*δ ≤ 2*(1-x)).trans (h.trans (le_abs_self _))

set_option maxHeartbeats 13000000 in
theorem nonresonant_wave_le {q a v : ℕ} {β : ℝ} (hq : 0 < q) (hc : a.Coprime q)
    (hn : ¬q ∣ v) (hβ : |(v : ℝ)*β| ≤ 1/(2*(q : ℝ))) (l r : ℕ) :
    ‖wave v l r ((a : ℝ)/q+β)‖ ≤
      (q : ℝ)/min (Nat.mod (v*a) q) (q-Nat.mod (v*a) q) := by
  let j := (v*a)/q
  let s := Nat.mod (v*a) q
  let m := min s (q-s)
  let w : ℝ := (s : ℝ)/q+(v : ℝ)*β
  have hs₁ : 1 ≤ s := by
    by_contra h
    have he : s = 0 := by omega
    have hdiv := Nat.dvd_of_mod_eq_zero he
    exact hn (hc.symm.dvd_of_dvd_mul_right hdiv)
  have hsq : s < q := Nat.mod_lt _ hq
  have hm : 0 < m := Nat.lt_min.mpr ⟨by omega,by omega⟩
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hms : (m : ℝ) ≤ s := by exact_mod_cast min_le_left s (q-s)
  have hmqs : (m : ℝ) ≤ (q : ℝ)-s := by
    rw [← Nat.cast_sub hsq.le]
    exact_mod_cast (show m ≤ q-s from min_le_right ..)
  have hs₂ : (1 : ℝ) ≤ s := by exact_mod_cast hs₁
  have hsq' : (s : ℝ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hsq
  have hβ' := abs_le.mp hβ
  have hlow : (m : ℝ)/(2*q) ≤ w := by
    have hcalc : (m : ℝ)/(2*q) ≤ (s : ℝ)/q-1/(2*q) := by
      have hu : (s : ℝ)/q-1/(2*q) = (2*(s : ℝ)-1)/(2*q) := by
        field_simp [hq'.ne']
      rw [hu]
      exact div_le_div_of_nonneg_right (by linarith only [hms,hs₂]) (by positivity)
    exact hcalc.trans (by dsimp only [w]; linarith only [hβ'.1])
  have hhigh : w ≤ 1-(m : ℝ)/(2*q) := by
    have hcalc : (s : ℝ)/q+1/(2*q) ≤ 1-(m : ℝ)/(2*q) := by
      have he : (s : ℝ)/q+1/(2*q)+(m : ℝ)/(2*q) = (2*(s : ℝ)+1+m)/(2*q) := by
        field_simp [hq'.ne']
      have hh := (div_le_one (by positivity : 0 < (2 : ℝ)*q)).mpr
        (by linarith only [hmqs,hsq'] : 2*(s : ℝ)+1+m ≤ 2*q)
      rw [← he] at hh
      linarith only [hh]
    exact (by dsimp only [w]; linarith only [hβ'.2] : w ≤ (s : ℝ)/q+1/(2*q)).trans hcalc
  have hsine := sin_lower_of_band (by positivity : 0 ≤ (m : ℝ)/(2*q)) hlow hhigh
  have hshift : (v : ℝ)*((a : ℝ)/q+β) = w+(j : ℝ) := by
    have he : (s : ℝ)+(q : ℝ)*j = (v : ℝ)*a := by exact_mod_cast Nat.mod_add_div (v*a) q
    dsimp only [w]
    rw [mul_add]
    have hqeq : (v : ℝ)*((a : ℝ)/q) = (s : ℝ)/q+j := by
      field_simp [hq'.ne']
      linarith only [he]
    rw [hqeq]
    ring
  have he : |Real.sin (Real.pi*((v : ℝ)*((a : ℝ)/q+β)))| = |Real.sin (Real.pi*w)| := by
    rw [hshift, mul_add, mul_comm Real.pi (j : ℝ), Real.sin_add_nat_mul_pi, abs_mul, abs_pow]
    norm_num
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hh : (m : ℝ)/q ≤ |Real.sin (Real.pi*((v : ℝ)*((a : ℝ)/q+β)))| := by
    rw [he]
    convert hsine using 1
    field_simp [hq'.ne']
  have hsin : Real.sin (Real.pi*((v : ℝ)*((a : ℝ)/q+β))) ≠ 0 :=
    abs_pos.mp ((div_pos hmR hq').trans_le hh)
  have hbound := wave_sin v l r ((a : ℝ)/q+β) hsin
  have hm0 : 0 < (m : ℝ)/q := div_pos hmR hq'
  exact hbound.trans ((one_div_le_one_div_of_le hm0 hh).trans_eq (by
    change 1/((m : ℝ)/q) = (q : ℝ)/m
    field_simp [hq'.ne',hmR.ne']))

set_option maxHeartbeats 13000000 in
private theorem sum_inverse_residue_le (q : ℕ) :
    (∑ s ∈ Ioo 0 q, ((min s (q-s) : ℕ) : ℝ)⁻¹) ≤ 2*(1+Real.log q) := by
  have hsub : Ioo 0 q ⊆ Icc 1 q := by
    intro s hs
    have hh := mem_Ioo.mp hs
    exact mem_Icc.mpr (by omega)
  have hsum : (∑ s ∈ Ioo 0 q, (s : ℝ)⁻¹) ≤ 1+Real.log q :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inverse_Icc_le q)
  have hflip : (∑ s ∈ Ioo 0 q, ((q-s : ℕ) : ℝ)⁻¹) = ∑ s ∈ Ioo 0 q, (s : ℝ)⁻¹ := by
    refine sum_bij (fun s _ => q-s) ?_ ?_ ?_ ?_
    · intro s hs
      have h := mem_Ioo.mp hs
      exact mem_Ioo.mpr (by omega)
    · intro s hs t ht h
      have h₁ := mem_Ioo.mp hs
      have h₂ := mem_Ioo.mp ht
      omega
    · intro t ht
      have h := mem_Ioo.mp ht
      exact ⟨q-t,mem_Ioo.mpr (by omega),by omega⟩
    · intro s hs
      rfl
  calc
    _ ≤ ∑ s ∈ Ioo 0 q, ((s : ℝ)⁻¹+((q-s : ℕ) : ℝ)⁻¹) := by
      refine sum_le_sum fun s hs => ?_
      rcases le_total s (q-s) with h|h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by rw [sum_add_distrib,hflip]; linarith only [hsum]

set_option maxHeartbeats 13000000 in
theorem sum_residue_kernel_le (q a V : ℕ) (hq : 0 < q) (hc : a.Coprime q) :
    (∑ v ∈ (Icc 1 V).filter (fun v => ¬q ∣ v),
        ((min (Nat.mod (v*a) q) (q-Nat.mod (v*a) q) : ℕ) : ℝ)⁻¹) ≤
      2*((V : ℝ)/q+1)*(1+Real.log q) := by
  let S := (Icc 1 V).filter (fun v => ¬q ∣ v)
  let T := Ioo 0 q
  let residue (v : ℕ) := Nat.mod (v*a) q
  let H (s : ℕ) : ℝ := ((min s (q-s) : ℕ) : ℝ)⁻¹
  have hmaps : (S : Set ℕ).MapsTo residue T := by
    intro v hv
    have hb := (mem_filter.mp (show v ∈ S from hv)).2
    refine mem_Ioo.mpr ⟨?_,Nat.mod_lt _ hq⟩
    refine Nat.zero_lt_of_ne_zero fun he => ?_
    exact hb (hc.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero he))
  have hcard (s : ℕ) : (S.filter (fun v => residue v = s)).card ≤ V/q+1 := by
    rw [← card_range (V/q+1)]
    refine card_le_card_of_injOn (fun v => v/q) ?_ ?_
    · intro v hv
      have hV := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (show v ∈ _ from hv)).1).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hV))
    · intro v hv w hw he
      have hv' := (mem_filter.mp (show v ∈ _ from hv)).2
      have hw' := (mem_filter.mp (show w ∈ _ from hw)).2
      have hmod : v ≡ w [MOD q] :=
        Nat.ModEq.cancel_right_of_coprime hc.symm.gcd_eq_one (hv'.trans hw'.symm)
      change Nat.mod v q = Nat.mod w q at hmod
      change v/q = w/q at he
      calc
        v = Nat.mod v q+q*(v/q) := (Nat.mod_add_div _ _).symm
        _ = Nat.mod w q+q*(w/q) := by rw [hmod,he]
        _ = w := Nat.mod_add_div _ _
  have hquot : (((V/q : ℕ) : ℝ)+1) ≤ (V : ℝ)/q+1 := by
    have h := (le_div_iff₀ (by exact_mod_cast hq : 0 < (q : ℝ))).mpr
      (by exact_mod_cast Nat.div_mul_le_self V q : ((V/q : ℕ) : ℝ)*q ≤ V)
    linarith only [h]
  change (∑ v ∈ S, H (residue v)) ≤ _
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ = ∑ s ∈ T, ((S.filter (fun v => residue v = s)).card : ℝ)*H s := by
      refine sum_congr rfl fun s hs => ?_
      calc
        _ = ∑ _v ∈ S.filter (fun v => residue v = s), H s := by
          refine sum_congr rfl fun v hv => ?_
          rw [(mem_filter.mp hv).2]
        _ = _ := by simp [nsmul_eq_mul]
    _ ≤ ∑ s ∈ T, ((V : ℝ)/q+1)*H s := by
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (by exact_mod_cast hcard s : ((S.filter (fun v => residue v = s)).card : ℝ) ≤
        (((V/q : ℕ) : ℝ)+1)).trans hquot
    _ ≤ _ := by
      rw [← mul_sum]
      have h := mul_le_mul_of_nonneg_left (sum_inverse_residue_le q)
        (by positivity : 0 ≤ (V : ℝ)/q+1)
      convert h using 1
      ring

set_option maxHeartbeats 13000000 in
theorem norm_weighted_nonresonant_le {ι : Type*} (S : Finset ι) (step lo hi : ι → ℕ)
    (weight : ι → ℂ) {q a V : ℕ} {β W : ℝ} (hq : 0 < q) (hc : a.Coprime q)
    (hW : 0 ≤ W) (hβ : |(V : ℝ)*β| ≤ 1/(2*(q : ℝ)))
    (hstep : ∀ i ∈ S, 0 < step i ∧ step i ≤ V)
    (hw : ∀ v ∈ Icc 1 V, ∑ i ∈ S.filter (fun i => step i = v), ‖weight i‖ ≤ W) :
    ‖∑ i ∈ S.filter (fun i => ¬q ∣ step i),
        weight i*wave (step i) (lo i) (hi i) ((a : ℝ)/q+β)‖ ≤
      2*W*((V : ℝ)+q)*(1+Real.log q) := by
  classical
  let S' := S.filter (fun i => ¬q ∣ step i)
  let T := (Icc 1 V).filter (fun v => ¬q ∣ v)
  let term (i : ι) := weight i*wave (step i) (lo i) (hi i) ((a : ℝ)/q+β)
  let K (v : ℕ) : ℝ := (q : ℝ)/min (Nat.mod (v*a) q) (q-Nat.mod (v*a) q)
  have hmaps : (S' : Set ι).MapsTo step T := by
    intro i hi'
    obtain ⟨hi,hn⟩ := mem_filter.mp (show i ∈ S' from hi')
    exact mem_filter.mpr ⟨mem_Icc.mpr (hstep i hi),hn⟩
  have hβ' (v : ℕ) (hv : v ≤ V) : |(v : ℝ)*β| ≤ 1/(2*(q : ℝ)) := by
    refine (show |(v : ℝ)*β| ≤ |(V : ℝ)*β| from ?_).trans hβ
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) V)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (abs_nonneg _)
  have hvbound (v : ℕ) (hv : v ∈ T) : ∑ i ∈ S'.filter (fun i => step i=v), ‖term i‖ ≤ W*K v := by
    have hv' := mem_filter.mp hv
    calc
      _ ≤ ∑ i ∈ S'.filter (fun i => step i=v), ‖weight i‖*K v := by
        refine sum_le_sum fun i hmem => ?_
        have hstep' := (mem_filter.mp hmem).2
        change ‖weight i*wave (step i) (lo i) (hi i) _‖ ≤ _
        rw [norm_mul,hstep']
        exact mul_le_mul_of_nonneg_left (nonresonant_wave_le hq hc hv'.2
          (hβ' v (mem_Icc.mp hv'.1).2) (lo i) (hi i)) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [K]; positivity)
        refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => norm_nonneg _)).trans (hw v hv'.1)
        exact filter_subset_filter _ (filter_subset _ _)
  change ‖∑ i ∈ S', term i‖ ≤ _
  calc
    _ ≤ ∑ i ∈ S', ‖term i‖ := norm_sum_le _ _
    _ = ∑ v ∈ T, ∑ i ∈ S'.filter (fun i => step i=v), ‖term i‖ :=
      (sum_fiberwise_of_maps_to hmaps (fun i => ‖term i‖)).symm
    _ ≤ ∑ v ∈ T, W*K v := sum_le_sum hvbound
    _ ≤ _ := by
      have he : (∑ v ∈ T, W*K v) = W*q*∑ v ∈ T, ((min (Nat.mod (v*a) q) (q-Nat.mod (v*a) q) : ℕ) : ℝ)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        simp only [K,div_eq_mul_inv,mul_assoc]
      rw [he]
      have h := mul_le_mul_of_nonneg_left (sum_residue_kernel_le q a V hq hc)
        (mul_nonneg hW (Nat.cast_nonneg q))
      refine h.trans_eq ?_
      field_simp [show (q : ℝ) ≠ 0 from by exact_mod_cast hq.ne']

set_option maxHeartbeats 13000000 in
theorem norm_weighted_nonresonant_on_arc_le {ι : Type*} (S : Finset ι) (step lo hi : ι → ℕ)
    (weight : ι → ℂ) {n H q a V : ℕ} {t W : ℝ} (hn : 0 < n) (hq : 0 < q) (hc : a.Coprime q)
    (hW : 0 ≤ W) (hwidth : 2*H*V ≤ n) (ht : |t-(a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n))
    (hstep : ∀ i ∈ S, 0 < step i ∧ step i ≤ V)
    (hw : ∀ v ∈ Icc 1 V, ∑ i ∈ S.filter (fun i => step i = v), ‖weight i‖ ≤ W) :
    ‖∑ i ∈ S.filter (fun i => ¬q ∣ step i), weight i*wave (step i) (lo i) (hi i) t‖ ≤
      2*W*((V : ℝ)+q)*(1+Real.log q) := by
  let β := t-(a : ℝ)/q
  have hβ : |(V : ℝ)*β| ≤ 1/(2*(q : ℝ)) := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    have hh : (2 : ℝ)*H*V ≤ n := by exact_mod_cast hwidth
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) V)]
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hh hqR.le]
  have h := norm_weighted_nonresonant_le S step lo hi weight hq hc hW hβ hstep hw
  have he : (a : ℝ)/q+β = t := by dsimp [β]; ring
  simpa only [he] using h

end B13MiddleNonresonance
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
open DyadicMixedB4ArcDecomposition
open B13MiddleMajorArcs B13MiddleNonresonance

namespace B13MiddleNonresonantIntegral

noncomputable section
open scoped Classical

def polynomial {ι : Type*} (S : Finset ι) (step lo hi : ι → ℕ) (weight : ι → ℂ)
    (n B H : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ B13MiddleMajorArcs.centers B, (arc n H i).indicator (fun x =>
    ∑ j ∈ S.filter (fun j => ¬i.1 ∣ step j), weight j*wave (step j) (lo j) (hi j) x) t

set_option maxHeartbeats 13000000 in
theorem norm_nonresonant_integral_le {ι : Type*} (S : Finset ι) (step lo hi : ι → ℕ)
    (weight : ι → ℂ) {n B H V : ℕ} {W : ℝ} (hn : 0 < n) (hB : 0 < B) (hW : 0 ≤ W)
    (hwidth : 2*H*B < n) (hstepWidth : 2*H*V ≤ n)
    (hstep : ∀ i ∈ S, 0 < step i ∧ step i ≤ V)
    (hw : ∀ v ∈ Icc 1 V, ∑ i ∈ S.filter (fun i => step i = v), ‖weight i‖ ≤ W)
    (A : ℝ → ℂ) (hA : Continuous A) :
    ‖∫ t : ℝ in 0..1, A t*polynomial S step lo hi weight n B H t‖ ≤
      2*W*((V : ℝ)+B)*(1+Real.log B)*Real.sqrt (4*(H : ℝ)*B/n)*
        Real.sqrt (∫ t : ℝ in 0..1, ‖A t‖^2) := by
  let P := polynomial S step lo hi weight n B H
  let C := 2*W*((V : ℝ)+B)*(1+Real.log B)
  let Ω := Set.Icc (0 : ℝ) 1 ∩ wide n B H
  have hlnB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hP0 (t : ℝ) (ht : t ∉ wide n B H) : P t = 0 := by
    unfold P polynomial
    refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
    intro h
    apply ht
    rw [wide_eq_arcs]
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,h⟩⟩
  have hP (t : ℝ) : ‖P t‖ ≤ C := by
    by_cases ht : t ∈ wide n B H
    · have hh := ht
      rw [wide_eq_arcs] at hh
      obtain ⟨⟨q,a⟩,hidx,ha⟩ := by simpa only [Set.mem_iUnion] using hh
      let i : Sigma (fun _ : ℕ => ℕ) := ⟨q,a⟩
      have hpar : (1 ≤ q ∧ q ≤ B) ∧ (a ∈ range (q+1) ∧ a.Coprime q) := by
        simpa only [B13MiddleMajorArcs.centers,mem_sigma,mem_Icc,numSet,mem_filter] using hidx
      have heq : P t = ∑ j ∈ S.filter (fun j => ¬q ∣ step j),
          weight j*wave (step j) (lo j) (hi j) t := by
        unfold P polynomial
        rw [sum_eq_single_of_mem i hidx]
        · exact Set.indicator_of_mem ha _
        · intro k hk hne
          refine Set.indicator_of_notMem ?_ _
          intro hkt
          exact Set.disjoint_left.mp (arcs_disjoint hn hwidth hk hidx hne) hkt ha
      rw [heq]
      refine (norm_weighted_nonresonant_on_arc_le S step lo hi weight hn
        hpar.1.1 hpar.2.2 hW hstepWidth ha hstep hw).trans ?_
      have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hpar.1.1)
      have hlog : Real.log (q : ℝ) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpar.1.1 : (0 : ℝ) < q) (by exact_mod_cast hpar.1.2)
      dsimp only [C]
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hh : (q : ℝ) ≤ B := by exact_mod_cast hpar.1.2
        linarith only [hh]
      · linarith only [hlog]
      · positivity
      · positivity
    · rw [hP0 t ht,norm_zero]
      exact hC
  have hmeas : Measurable P := by
    unfold P polynomial
    refine Finset.measurable_fun_sum _ fun i _ => Measurable.indicator ?_ (arc_measurable n H i)
    exact (show Continuous (fun x => ∑ j ∈ S.filter (fun j => ¬i.1 ∣ step j),
        weight j*wave (step j) (lo j) (hi j) x) from by unfold wave phase; fun_prop).measurable
  have heq : (fun t => A t*P t) = (wide n B H).indicator (fun t => A t*P t) := by
    funext t
    by_cases ht : t ∈ wide n B H
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht,hP0 t ht,mul_zero]
  have hprod : (∫ t : ℝ in 0..1, A t*P t) = ∫ t in Ω, A t*P t := by
    calc
      _ = ∫ t : ℝ in 0..1, (wide n B H).indicator (fun x => A x*P x) t :=
        congrArg (fun F : ℝ → ℂ => ∫ t : ℝ in 0..1, F t) heq
      _ = _ := by
        rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
          setIntegral_indicator (wide_measurable n B H)]
  have hdom : IntegrableOn (fun t => C*‖A t‖) Ω :=
    ((continuous_const.mul hA.norm).continuousOn.integrableOn_Icc).mono_set Set.inter_subset_left
  have hpoint (t : ℝ) : ‖A t*P t‖ ≤ C*‖A t‖ := by
    rw [norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hP t) (norm_nonneg _)
  have hInt : IntegrableOn (fun t => A t*P t) Ω :=
    (show Integrable (fun t => C*‖A t‖) (volume.restrict Ω) from hdom).mono'
      (hA.measurable.mul hmeas).aestronglyMeasurable (ae_of_all _ hpoint)
  rw [hprod]
  calc
    _ ≤ ∫ t in Ω, ‖A t*P t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ω, C*‖A t‖ := integral_mono hInt.norm hdom hpoint
    _ ≤ _ := by
      rw [integral_const_mul]
      have h := mul_le_mul_of_nonneg_left (integral_norm_over_wide_le n B H hn A hA) hC
      simpa only [C,mul_assoc] using h

end

end B13MiddleNonresonantIntegral
end

section
open Finset MeasureTheory ArithmeticFunction Filter Asymptotics Topology
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale B13MiddleMajorArcs B13MiddleCentralSupport
open DyadicMixedB4MoebiusGauss DyadicMixedB4TailScale DyadicMixedB4EnergyTail
open DyadicMixedB4PairIntegral DyadicMixedB4LowBand DyadicMixedB4FinalGrowth
open scoped ArithmeticFunction.Moebius

namespace B13MiddleLongExactSplit

noncomputable section
open scoped Classical

def centralShift (n : ℕ) (A : ℕ → ℂ) (t : ℝ) : ℂ :=
  (∑ m ∈ centralIndices n, A m*phase ((m : ℝ)*t))*phase (-(n : ℝ)*t)

def frozenMinor (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, (wide n (cutoffB n) (cutoffH n))ᶜ.indicator (fun x =>
    (∑ m ∈ centralIndices n, A m*phase ((m : ℝ)*x)) *
    (∑ k ∈ centralIndices n, (frozenRight n gate k : ℂ)*phase ((k : ℝ)*x)) *
    phase (-(n : ℝ)*x)) t

def continuumInput (n : ℕ) (gate : ℕ → Prop) (t : ℝ) : ℂ :=
  ∑ i ∈ rightItems n gate, itemWeight i *
    wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i) t

def resonantPolynomial (n : ℕ) (gate : ℕ → Prop) (t : ℝ) : ℂ :=
  ∑ c ∈ B13MiddleMajorArcs.centers (cutoffB n), (arc n (cutoffH n) c).indicator (fun x =>
    ∑ i ∈ (rightItems n gate).filter (fun i => c.1 ∣ itemStep i), itemWeight i *
      wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i) x) t

def nonresonantPolynomial (n : ℕ) (gate : ℕ → Prop) (t : ℝ) : ℂ :=
  B13MiddleNonresonantIntegral.polynomial (rightItems n gate) itemStep
    (fun i => trim n/itemStep i) (fun i => (n-trim n-1)/itemStep i) itemWeight
    n (cutoffB n) (cutoffH n) t

def integerContribution (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∑ m ∈ centralIndices n, A m*∑ b ∈ selectedPrimes n,
    ∑ d ∈ (Icc 1 (cutoffU n)).filter (fun d => gate (d*b) ∧ d*b ∣ n-m),
      -(μ d : ℂ)*(ArithmeticFunction.vonMangoldt b : ℂ)

set_option maxHeartbeats 13000000 in
theorem wide_polynomial_split (n B H : ℕ) (hn : 0 < n) (hwidth : 2*H*B < n)
    (F G : (Σ _ : ℕ, ℕ) → ℝ → ℂ) (P : ℝ → ℂ)
    (hF : ∀ i ∈ B13MiddleMajorArcs.centers B, ∀ x, F i x+G i x = P x) :
    (wide n B H).indicator P = fun t =>
      (∑ i ∈ B13MiddleMajorArcs.centers B, (arc n H i).indicator (F i) t) +
      ∑ i ∈ B13MiddleMajorArcs.centers B, (arc n H i).indicator (G i) t := by
  funext t
  by_cases ht : t ∈ wide n B H
  · have hh := ht
    rw [wide_eq_arcs] at hh
    obtain ⟨i,hi,hit⟩ := by simpa only [Set.mem_iUnion] using hh
    have single (W : (Σ _ : ℕ, ℕ) → ℝ → ℂ) :
        (∑ j ∈ B13MiddleMajorArcs.centers B, (arc n H j).indicator (W j) t) = W i t := by
      rw [sum_eq_single_of_mem i hi,Set.indicator_of_mem hit]
      intro j hj hne
      refine Set.indicator_of_notMem ?_ _
      intro hjt
      exact Set.disjoint_left.mp (arcs_disjoint hn hwidth hj hi hne) hjt hit
    simp only [Set.indicator_of_mem ht,single]
    exact (hF i hi t).symm
  · have hz (W : (Σ _ : ℕ, ℕ) → ℝ → ℂ) :
        (∑ i ∈ B13MiddleMajorArcs.centers B, (arc n H i).indicator (W i) t) = 0 := by
      refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
      intro hit
      apply ht
      rw [wide_eq_arcs]
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hit⟩⟩
    rw [Set.indicator_of_notMem ht,hz F,hz G,add_zero]

set_option maxHeartbeats 13000000 in
theorem frozen_minor_exact_split (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n)
    (hwidth : 2*cutoffH n*cutoffB n < n) : frozenMinor n gate A = integerContribution n gate A -
      (∫ t : ℝ in 0..1, centralShift n A t*resonantPolynomial n gate t) -
      (∫ t : ℝ in 0..1, centralShift n A t*nonresonantPolynomial n gate t) := by
  let B := cutoffB n
  let H := cutoffH n
  let P := centralShift n A
  let S := rightItems n gate
  let wt (i : Σ _ : ℕ, ℕ) (x : ℝ) := itemWeight i *
    wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i) x
  let F (c : Σ _ : ℕ, ℕ) (x : ℝ) := P x * ∑ i ∈ S.filter (fun i => c.1 ∣ itemStep i), wt i x
  let G (c : Σ _ : ℕ, ℕ) (x : ℝ) := P x * ∑ i ∈ S.filter (fun i => ¬c.1 ∣ itemStep i), wt i x
  have hpoly : (fun x =>
      (∑ m ∈ centralIndices n, A m*phase ((m : ℝ)*x)) *
      (∑ k ∈ centralIndices n, (frozenRight n gate k : ℂ)*phase ((k : ℝ)*x)) *
      phase (-(n : ℝ)*x)) = fun x => P x*continuumInput n gate x := by
    funext x
    rw [central_right_polynomial_eq_waves n gate hn]
    unfold P centralShift continuumInput
    ring
  have hcont : Continuous (fun x => P x*continuumInput n gate x) := by
    unfold P centralShift continuumInput wave phase
    fun_prop
  have hF (c : Σ _ : ℕ, ℕ) : Continuous (F c) := by
    unfold F P centralShift wt wave phase
    fun_prop
  have hG (c : Σ _ : ℕ, ℕ) : Continuous (G c) := by
    unfold G P centralShift wt wave phase
    fun_prop
  have hsum (c : Σ _ : ℕ, ℕ) (x : ℝ) : F c x+G c x = P x*continuumInput n gate x := by
    unfold F G continuumInput
    rw [← mul_add, sum_filter_add_sum_filter_not S (fun i => c.1 ∣ itemStep i) (fun i => wt i x)]
  have hres : (fun t => ∑ c ∈ B13MiddleMajorArcs.centers B, (arc n H c).indicator (F c) t) =
      fun t => P t*resonantPolynomial n gate t := by
    funext t
    simp only [resonantPolynomial, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases ht : t ∈ arc n H c <;> simp [ht,F,S,wt,H]
  have hnr : (fun t => ∑ c ∈ B13MiddleMajorArcs.centers B, (arc n H c).indicator (G c) t) =
      fun t => P t*nonresonantPolynomial n gate t := by
    funext t
    simp only [nonresonantPolynomial,B13MiddleNonresonantIntegral.polynomial,mul_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases ht : t ∈ arc n H c <;> simp [ht,G,S,wt,H]
  have hFint : IntervalIntegrable (fun t => P t*resonantPolynomial n gate t) volume 0 1 := by
    rw [← hres]
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum (B13MiddleMajorArcs.centers B)
      (fun c _ => indicator_intervalIntegrable (hF c) (arc_measurable n H c))
  have hGint : IntervalIntegrable (fun t => P t*nonresonantPolynomial n gate t) volume 0 1 := by
    rw [← hnr]
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum (B13MiddleMajorArcs.centers B)
      (fun c _ => indicator_intervalIntegrable (hG c) (arc_measurable n H c))
  have hsplit := wide_polynomial_split n B H hn hwidth F G (fun x => P x*continuumInput n gate x)
    (fun c _ => hsum c)
  have hwide : (∫ t : ℝ in 0..1, (wide n B H).indicator (fun x => P x*continuumInput n gate x) t) =
      (∫ t : ℝ in 0..1, P t*resonantPolynomial n gate t) +
      (∫ t : ℝ in 0..1, P t*nonresonantPolynomial n gate t) := by
    rw [hsplit, ← hres, ← hnr]
    rw [← hres] at hFint
    rw [← hnr] at hGint
    exact intervalIntegral.integral_add hFint hGint
  unfold frozenMinor
  rw [hpoly, minorIntegral_eq_full_sub_major _ hcont (wide_measurable n B H), hwide, ← hpoly]
  rw [full_circle_frozen_step n gate A hn]
  unfold integerContribution P
  ring

set_option maxHeartbeats 13000000 in
theorem centralShift_parseval (n : ℕ) (A : ℕ → ℂ) :
    (∫ t : ℝ in 0..1, ‖centralShift n A t‖^2) = ∑ m ∈ centralIndices n, ‖A m‖^2 := by
  let At (m : ℕ) := if m ∈ centralIndices n then A m else 0
  have hI : centralIndices n ⊆ range (n+1) := by
    intro m hm
    have hh := (mem_Ioo.mp hm).2
    exact mem_range.mpr (by omega)
  have hfil : (range (n+1)).filter (fun m => m ∈ centralIndices n) = centralIndices n := by
    ext m
    exact ⟨fun hm => (mem_filter.mp hm).2, fun hm => mem_filter.mpr ⟨hI hm,hm⟩⟩
  have hs : centralShift n A = shiftedPolynomial n At := by
    funext t
    rw [shiftedPolynomial_eq]
    unfold centralShift plainPolynomial
    congr 1
    rw [← hfil,sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m ∈ centralIndices n <;> simp [At,hm]
  rw [hs, shiftedPolynomial_parseval, ← hfil, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ centralIndices n <;> simp [At,hm]

set_option maxHeartbeats 13000000 in
theorem bound_weight_by_step (n : ℕ) (gate : ℕ → Prop) (hn : 0 < n) (v : ℕ) :
    ∑ i ∈ (rightItems n gate).filter (fun i => itemStep i = v), ‖itemWeight i‖ ≤ logBudget n := by
  let S := (rightItems n gate).filter (fun i => itemStep i = v)
  have hS : S.card ≤ 1 := card_le_one_iff.mpr (by
    rintro ⟨b₁,d₁⟩ ⟨b₂,d₂⟩ hi hj
    obtain ⟨h₁,he₁⟩ := mem_filter.mp hi
    obtain ⟨h₂,he₂⟩ := mem_filter.mp hj
    obtain ⟨hb₁,hd₁⟩ := mem_sigma.mp h₁
    obtain ⟨hb₂,hd₂⟩ := mem_sigma.mp h₂
    obtain ⟨hbe,hde⟩ := selected_step_injective n hn hb₁ hb₂
      (mem_filter.mp hd₁).1 (mem_filter.mp hd₂).1 (he₁.trans he₂.symm)
    change b₁ = b₂ at hbe
    change d₁ = d₂ at hde
    subst b₂
    subst d₂
    rfl)
  have hroot : rootCut n ≤ n := by
    apply Nat.floor_le_of_le
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
  have hbound (i : Σ _ : ℕ, ℕ) (hi : i ∈ S) : ‖itemWeight i‖ ≤ logBudget n := by
    obtain ⟨hb,hd⟩ := mem_sigma.mp (mem_filter.mp hi).1
    have hr := mem_Ioc.mp (mem_filter.mp hb).1
    have hpos := (mem_filter.mp hb).2.1.pos
    have hvM : ‖(vonMangoldt i.1 : ℂ)‖ ≤ logBudget n := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans (log_le_logBudget hpos (hr.2.trans hroot))
    unfold itemWeight
    rw [norm_mul,norm_neg]
    exact (mul_le_mul_of_nonneg_right (norm_moebiusComplex_le_one i.2) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hvM)
  change ∑ i ∈ S, ‖itemWeight i‖ ≤ _
  calc
    _ ≤ ∑ _i ∈ S, logBudget n := sum_le_sum hbound
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (zero_le_one.trans (one_le_logBudget n))).trans_eq (one_mul _)

set_option maxHeartbeats 13000000 in
theorem frozen_nonresonant_bound (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n)
    (hwidth : 2*cutoffH n*cutoffB n < n) (hstepWidth : 2*cutoffH n*middleStepBound n ≤ n) :
    ‖∫ t : ℝ in 0..1, centralShift n A t*nonresonantPolynomial n gate t‖ ≤
      2*logBudget n*((middleStepBound n : ℝ)+cutoffB n)*(1+Real.log (cutoffB n))*
        Real.sqrt (4*(cutoffH n : ℝ)*cutoffB n/n)*Real.sqrt (∑ m ∈ centralIndices n, ‖A m‖^2) := by
  rw [← centralShift_parseval n A]
  exact B13MiddleNonresonantIntegral.norm_nonresonant_integral_le (rightItems n gate) itemStep
    (fun i => trim n/itemStep i) (fun i => (n-trim n-1)/itemStep i) itemWeight hn
    (cuts_ordered n hn).1 (zero_le_one.trans (one_le_logBudget n)) hwidth hstepWidth
    (fun _ hi => itemStep_bounds hi) (fun v _ => bound_weight_by_step n gate hn v)
    (centralShift n A) (by unfold centralShift phase; fun_prop)

set_option maxHeartbeats 13000000 in
private theorem root_scale_le (n : ℕ) (hn : 2 ≤ n)
    (hlog : logBudget n ≤ (n : ℝ)^(1/1024 : ℝ)) :
    Real.sqrt (4*(cutoffH n : ℝ)*cutoffB n/n) ≤
      128*(n : ℝ)^(-(1/6) : ℝ)*(n : ℝ)^(1/1024 : ℝ) := by
  let X := (n : ℝ)^(1/1024 : ℝ)
  let U := (n : ℝ)^(1/3 : ℝ)
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hB : (cutoffB n : ℝ) ≤ U := Nat.floor_le (by positivity)
  have hz : (Nat.log 2 (n+2) : ℝ) ≤ 4*X := (log2_le_four_log n hn).trans
    (mul_le_mul_of_nonneg_left ((log_le_logBudget hn0 le_rfl).trans hlog) (by norm_num))
  have hH : (cutoffH n : ℝ) ≤ 4096*U*X^2 := by
    delta cutoffH
    push_cast
    calc
      _ ≤ 256*U*(4*X)^2 := by gcongr
      _ = _ := by ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4*(4096*U*X^2)*U/n := by gcongr
    _ = 16384*((n : ℝ)^(-(1/3) : ℝ))*X^2 := by
      have hr : U*U/n = (n : ℝ)^(-(1/3) : ℝ) := by
        unfold U
        calc
          _ = (n : ℝ)^(1/3+1/3 : ℝ)/(n : ℝ)^(1 : ℝ) :=
            by rw [Real.rpow_one,Real.rpow_add hnR]
          _ = _ := by rw [← Real.rpow_sub hnR]; norm_num
      calc
        _ = 16384*(U*U/n)*X^2 := by ring
        _ = _ := by rw [hr]
    _ = _ := by
      change 16384*((n : ℝ)^(-(1/3) : ℝ))*X^2 = (128*(n : ℝ)^(-(1/6) : ℝ)*X)^2
      have hr : ((n : ℝ)^(-(1/6) : ℝ))^2 = (n : ℝ)^(-(1/3) : ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
        norm_num
      rw [mul_pow,mul_pow,hr]
      ring

set_option maxHeartbeats 13000000 in
theorem root_energy_le (n : ℕ) (D : ℝ) (hn : 0 < n) (_hD : 0 ≤ D)
    (hlog : logBudget n ≤ (n : ℝ)^(1/1024 : ℝ))
    (hdiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ D*(n : ℝ)^(1/1024 : ℝ)) :
    Real.sqrt (∑ m ∈ centralIndices n, ‖lowCoefficients n m‖^2) ≤
      2*(n : ℝ)^(1/2 : ℝ)*D^2*((n : ℝ)^(1/1024 : ℝ))^3 := by
  let X := (n : ℝ)^(1/1024 : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hI : centralIndices n ⊆ range (n+1) := by
    intro m hm
    have hh := (mem_Ioo.mp hm).2
    exact mem_range.mpr (by omega)
  have hbound (m : ℕ) (hm : m ∈ centralIndices n) : ‖lowCoefficients n m‖ ≤ D^2*X^3 := by
    have hm' : m ≤ n := by
      have hh := mem_range.mp (hI hm)
      omega
    unfold lowCoefficients
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine (abs_lowBandCoefficient_le (cutoffU n) (lowCut n) m n hm' hn).trans ?_
    calc
      _ ≤ (D*X)^2*X :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv m hm') 2)
          ((log_le_logBudget hn le_rfl).trans hlog) (Real.log_nonneg (by exact_mod_cast hn)) (sq_nonneg _)
      _ = _ := by ring
  have hcard : ((centralIndices n).card : ℝ) ≤ 4*(n : ℝ) := by
    have hh : (centralIndices n).card ≤ n+1 := (card_le_card hI).trans_eq (card_range _)
    have hR : ((centralIndices n).card : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hh
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hR,hn']
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _m ∈ centralIndices n, (D^2*X^3)^2 := by
      exact sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hbound m hm) 2
    _ ≤ (4*(n : ℝ))*(D^2*X^3)^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = _ := by
      change 4*(n : ℝ)*(D^2*X^3)^2 = (2*(n : ℝ)^(1/2 : ℝ)*D^2*X^3)^2
      have hr : ((n : ℝ)^(1/2 : ℝ))^2 = (n : ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
        norm_num
      simp only [mul_pow,hr]
      ring

def FrozenNonresBound : Prop := ∀ (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ),
    0 < n → 2*cutoffH n*cutoffB n < n → 2*cutoffH n*middleStepBound n ≤ n →
    ‖∫ t : ℝ in 0..1, centralShift n A t*nonresonantPolynomial n gate t‖ ≤
      2*logBudget n*((middleStepBound n : ℝ)+cutoffB n)*(1+Real.log (cutoffB n))*
        Real.sqrt (4*(cutoffH n : ℝ)*cutoffB n/n)*Real.sqrt (∑ m ∈ centralIndices n, ‖A m‖^2)

set_option maxHeartbeats 13000000 in
theorem frozen_nonresonant_o_linear_using (estimate : FrozenNonresBound)
    (gate : ℕ → ℕ → Prop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*nonresonantPolynomial n (gate n) t‖ ≤ ε*n := by
  obtain ⟨D,hD,hdiv⟩ := divisor_envelope
  have hD0 := (show (0 : ℝ) ≤ 1 by norm_num).trans hD
  let C := 1024*D^2
  have hlimit : Tendsto (fun n : ℕ => C*(n : ℝ)^(-(1/16) : ℝ)) atTop (𝓝 0) := by
    have hbase := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/16 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,mul_zero] using tendsto_const_nhds.mul hbase
  filter_upwards [eventually_ge_atTop 2, eventually_middle_width, eventually_log_budget_le,
    hlimit.eventually_lt_const hε] with n hn hwidth hlog hεn
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hBV : cutoffB n ≤ middleStepBound n := by
    have hBR : cutoffB n ≤ rootCut n :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    have hU1 : 1 ≤ cutoffU n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
    unfold middleStepBound
    exact hBR.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (rootCut n) hU1)
  have hw0 : 2*cutoffH n*cutoffB n < n := by
    have hh := Nat.mul_le_mul_left (16*cutoffH n) hBV
    have hl := hh.trans hwidth
    have he : 16*cutoffH n*cutoffB n = 8*(2*cutoffH n*cutoffB n) := by ring
    rw [he] at hl
    omega
  have hw1 : 2*cutoffH n*middleStepBound n ≤ n := by
    have he : 16*cutoffH n*middleStepBound n = 8*(2*cutoffH n*middleStepBound n) := by ring
    rw [he] at hwidth
    omega
  have hBV' : (middleStepBound n : ℝ)+cutoffB n ≤ 2*(n : ℝ)^(9/16 : ℝ) := by
    have hb : (cutoffB n : ℝ) ≤ middleStepBound n := by exact_mod_cast hBV
    linarith only [hb,middleStepBound_le_power n hn0]
  have hB0 : 0 < cutoffB n := (cuts_ordered n hn0).1
  have hblog : 1+Real.log (cutoffB n) ≤ (n : ℝ)^(1/1024 : ℝ) := by
    have hBN : (cutoffB n : ℝ) ≤ n :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hn1 (by norm_num))
    have hBbig : (cutoffB n : ℝ) ≤ (n : ℝ)+2 := by linarith only [hBN]
    have hlogBn := Real.log_le_log (by exact_mod_cast hB0) hBbig
    exact (show 1+Real.log (cutoffB n) ≤ logBudget n from by unfold logBudget; linarith only [hlogBn]).trans hlog
  let X := (n : ℝ)^(1/1024 : ℝ)
  have hbnd := estimate n (gate n) (lowCoefficients n) hn0 hw0 hw1
  refine hbnd.trans ?_
  calc
    _ ≤ 2*X*(2*(n : ℝ)^(9/16 : ℝ))*X*(128*(n : ℝ)^(-(1/6) : ℝ)*X)*
        (2*(n : ℝ)^(1/2 : ℝ)*D^2*X^3) := by
      gcongr
      · exact root_scale_le n hn hlog
      · exact root_energy_le n D hn0 hD0 hlog (hdiv n)
    _ = C*(n : ℝ)^(43/48+6/1024 : ℝ) := by
      have hpow (p q : ℝ) : (n : ℝ)^p*(n : ℝ)^q = (n : ℝ)^(p+q) := (Real.rpow_add hnR p q).symm
      have hx : X^6 = (n : ℝ)^(6/1024 : ℝ) := by
        unfold X
        rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
        norm_num
      calc
        _ = C*((n : ℝ)^(9/16 : ℝ)*((n : ℝ)^(-(1/6) : ℝ)*(n : ℝ)^(1/2 : ℝ)))*X^6 := by unfold C; ring
        _ = _ := by rw [hpow,hpow,hx,mul_assoc,hpow]; norm_num
    _ ≤ C*(n : ℝ)^(15/16 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by unfold C; positivity)
    _ = (C*(n : ℝ)^(-(1/16) : ℝ))*n := by
      rw [show (n : ℝ)^(15/16 : ℝ) = (n : ℝ)^(-(1/16) : ℝ)*n by
        calc
          _ = (n : ℝ)^(-(1/16) : ℝ)*(n : ℝ)^(1 : ℝ) := by rw [← Real.rpow_add hnR]; norm_num
          _ = _ := by rw [Real.rpow_one]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hεn.le hnR.le

set_option maxHeartbeats 13000000 in
theorem frozen_nonresonant_o_linear (gate : ℕ → ℕ → Prop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*nonresonantPolynomial n (gate n) t‖ ≤ ε*n :=
  frozen_nonresonant_o_linear_using frozen_nonresonant_bound gate hε

end

end B13MiddleLongExactSplit
end

section
open Finset
open B13BilateralVaughanReductionProof DyadicMixedB4Scale
open DyadicMixedB4GcdHarmonic DyadicMixedB4EnergyTail
open B13MiddleCentralSupport B13MiddleLongExactSplit
open scoped Classical

namespace B13ResonantHarmonic

set_option maxHeartbeats 13000000 in
theorem norm_weight_over_step_le (n q : ℕ) (gate : ℕ → Prop) (hn : 0 < n) (hq : 0 < q)
    (hqV : q ≤ middleStepBound n) :
    (∑ i ∈ rightItems n gate with q ∣ itemStep i, ‖itemWeight i‖/(itemStep i : ℝ)) ≤
      logBudget n*(1+Real.log (middleStepBound n))/(q : ℝ) := by
  let S := (rightItems n gate).filter (fun i => q ∣ itemStep i)
  let T := (Icc 1 (middleStepBound n)).filter (fun v => q ∣ v)
  have hs (i : Σ _ : ℕ, ℕ) (hi : i ∈ S) : itemStep i ∈ T := by
    obtain ⟨hi',hq'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr (itemStep_bounds hi'),hq'⟩
  change (∑ i ∈ S, ‖itemWeight i‖/(itemStep i : ℝ)) ≤ _
  rw [← sum_fiberwise_of_maps_to hs]
  calc
    _ ≤ ∑ v ∈ T, logBudget n*(v : ℝ)⁻¹ := by
      refine sum_le_sum fun v hv => ?_
      have hv0 : 0 ≤ (v : ℝ)⁻¹ := by positivity
      have hf : (S.filter (fun i => itemStep i = v)) ⊆
          (rightItems n gate).filter (fun i => itemStep i = v) := by
        intro i hi
        obtain ⟨hiS,hiV⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_filter.mp hiS).1,hiV⟩
      have ht := (sum_le_sum_of_subset_of_nonneg hf (fun i _ _ => norm_nonneg (itemWeight i))).trans
        (bound_weight_by_step n gate hn v)
      calc
        _ = (∑ i ∈ S with itemStep i = v, ‖itemWeight i‖)*(v : ℝ)⁻¹ := by
          rw [sum_mul]
          refine sum_congr rfl fun i hi => ?_
          rw [(mem_filter.mp hi).2,div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right ht hv0
    _ = logBudget n*((q : ℝ)⁻¹*∑ v ∈ Icc 1 (middleStepBound n/q), (v : ℝ)⁻¹) := by
      rw [← mul_sum]
      unfold T
      rw [sum_inverse_multiples q (middleStepBound n) hq]
    _ ≤ _ := by
      have hq0 : 1 ≤ middleStepBound n/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hqV)
      have hv1 : (0 : ℝ) < (middleStepBound n/q : ℕ) := by exact_mod_cast hq0
      have hv2 : ((middleStepBound n/q : ℕ) : ℝ) ≤ middleStepBound n := by
        exact_mod_cast Nat.div_le_self (middleStepBound n) q
      have hlog := (sum_inverse_Icc_le (middleStepBound n/q)).trans
        (add_le_add_right (Real.log_le_log hv1 hv2) 1)
      have hb0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
      have this := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (q : ℝ)⁻¹)) hb0
      convert this using 1
      rw [div_eq_mul_inv]
      ring

end B13ResonantHarmonic
end

section
open Finset
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4EnergyTail
open B13MiddleCentralSupport B13MiddleLongExactSplit B13MiddleMajorArcs
open B13GaussianMajorKernel B13GaussianEndpoints B13RamanujanCentering B13ResonantHarmonic
open scoped Classical

namespace B13GaussianResponseAggregate

noncomputable def endpointResponse (n q v k : ℕ) : ℂ :=
  let T := arcWidth n (cutoffH n) q
  smoothedInterval ((T⁻¹)^2) (lower n v) (upper n v) k

noncomputable def totalEndpointError (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 (cutoffU n),
    ∑ i ∈ rightItems n gate with q ∣ itemStep i,
      (itemWeight i/(itemStep i : ℂ)) *
        ∑ m ∈ centralIndices n, A m*circleCoefficient q ((m : ℤ)-(n : ℤ))*
          (endpointResponse n q (itemStep i) (n-m)-1)

set_option maxHeartbeats 13000000 in
theorem norm_totalEndpointError_le (n L : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n)
    (hH : 0 < cutoffH n) (hord : 2*trim n+1 ≤ n) (hL : 0 < L)
    (hLV : 2*middleStepBound n ≤ L) {W R : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hA : ∀ m ∈ centralIndices n, ‖A m‖ ≤ W)
    (hRadius : ∀ q ∈ Icc 1 (cutoffU n), (arcWidth n (cutoffH n) q)⁻¹ ≤ R) :
    ‖totalEndpointError n gate A‖ ≤ (cutoffU n : ℝ)*
      (logBudget n*(1+Real.log (middleStepBound n))) *
      (W*(2*L+((n : ℝ)+1)*(4*R/L))) := by
  let V := middleStepBound n
  let B := cutoffU n
  let C := logBudget n*(1+Real.log V)
  let D := W*(2*(L : ℝ)+((n : ℝ)+1)*(4*R/L))
  have hD : 0 ≤ D := by unfold D; positivity
  have hV : B ≤ V := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hroot : 1 ≤ rootCut n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
    unfold V B middleStepBound
    simpa only [mul_one] using Nat.mul_le_mul_left (cutoffU n) hroot
  have hcard : ((centralIndices n).card : ℝ) ≤ (n : ℝ)+1 := by
    have hs : centralIndices n ⊆ range (n+1) := by
      intro m hm
      have h := (mem_Ioo.mp hm).2
      exact mem_range.mpr (by omega)
    exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  have hcn : ((nearIndices n L).card : ℝ) ≤ 2*(L : ℝ) := by
    exact_mod_cast card_nearIndices_le n L
  have hcoef (q : ℕ) (hq : 0 < q) (k : ℤ) : ‖circleCoefficient q k‖ ≤ (q : ℝ) :=
    norm_reducedRamanujan_le q k hq
  have hpoint (q : ℕ) (hq : q ∈ Icc 1 B) (i : Σ _ : ℕ, ℕ) (hi : i ∈ rightItems n gate)
      (m : ℕ) (hm : m ∈ centralIndices n) :
      ‖endpointResponse n q (itemStep i) (n-m)-1‖ ≤
        if m ∈ nearIndices n L then 1 else 4*R/L := by
    have hq1 : 0 < q := (mem_Icc.mp hq).1
    let T := arcWidth n (cutoffH n) q
    have hT : 0 < T := by unfold T arcWidth; positivity
    have ⟨hi₀,hiV⟩ := itemStep_bounds hi
    by_cases h : m ∈ nearIndices n L
    · rw [ite_eq_left h]
      exact norm_smoothedInterval_sub_one_le (pow_pos (inv_pos.mpr hT) 2)
    · rw [ite_eq_right h]
      have ⟨hLk,hKu⟩ := farIndices_symm hm h
      exact (norm_smoothed_endpoint_le hi₀ hord hT hL
        ((Nat.mul_le_mul_left 2 hiV).trans hLV) hLk hKu).trans (by gcongr; exact hRadius q hq)
  have hmass : (∑ m ∈ centralIndices n, if m ∈ nearIndices n L then (1 : ℝ) else 4*R/L) ≤
      2*(L : ℝ)+((n : ℝ)+1)*(4*R/L) := by
    calc
      _ ≤ ∑ m ∈ centralIndices n, ((if m ∈ nearIndices n L then (1 : ℝ) else 0)+4*R/L) := by
        refine sum_le_sum fun m _ => ?_
        by_cases hm : m ∈ nearIndices n L <;> simp [hm] <;> positivity
      _ = ((nearIndices n L).card : ℝ) + ((centralIndices n).card : ℝ)*(4*R/L) := by
        rw [sum_add_distrib,← sum_filter]
        have he : (centralIndices n).filter (fun m => m ∈ nearIndices n L) = nearIndices n L := by
          ext m
          have h := fun hm : m ∈ nearIndices n L => (mem_filter.mp hm).1
          simp only [mem_filter]
          exact ⟨fun hm => hm.2,fun hm => ⟨h hm,hm⟩⟩
        rw [he]
        simp [sum_const,nsmul_eq_mul]
      _ ≤ _ := add_le_add hcn (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hrow (q : ℕ) (hq : q ∈ Icc 1 B) (i : Σ _ : ℕ, ℕ) (hi : i ∈ rightItems n gate) :
      ‖∑ m ∈ centralIndices n, A m*circleCoefficient q ((m : ℤ)-(n : ℤ))*
          (endpointResponse n q (itemStep i) (n-m)-1)‖ ≤ (q : ℝ)*D := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ m ∈ centralIndices n, ((q : ℝ)*W) *
          (if m ∈ nearIndices n L then (1 : ℝ) else 4*R/L) := by
        refine sum_le_sum fun m hm => ?_
        simp only [norm_mul]
        have hn1 := mul_le_mul (hA m hm) (hcoef q (mem_Icc.mp hq).1 ((m : ℤ)-(n : ℤ)))
          (norm_nonneg _) hW
        calc
          _ ≤ (W*(q : ℝ)) * (if m ∈ nearIndices n L then (1 : ℝ) else 4*R/L) :=
            mul_le_mul hn1 (hpoint q hq i hi m hm) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← mul_sum]
        unfold D
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hmass (by positivity)
  change ‖totalEndpointError n gate A‖ ≤ (B : ℝ)*C*D
  unfold totalEndpointError
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Icc 1 B, C*D := by
      refine sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ rightItems n gate with q ∣ itemStep i, ((q : ℝ)*D)*
            (‖itemWeight i‖/(itemStep i : ℝ)) := by
          refine sum_le_sum fun i hi => ?_
          rw [norm_mul,norm_div,Complex.norm_natCast,mul_comm ((q : ℝ)*D)]
          exact mul_le_mul_of_nonneg_left (hrow q hq i (mem_filter.mp hi).1) (by positivity)
        _ ≤ ((q : ℝ)*D)*(C/q) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (norm_weight_over_step_le n q gate hn (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans hV))
            (by positivity)
        _ = _ := by
          have hq0 : 0 < q := (mem_Icc.mp hq).1
          field_simp [(by exact_mod_cast hq0.ne' : (q : ℝ) ≠ 0)]
    _ = _ := by simp [sum_const,Nat.card_Icc,nsmul_eq_mul]; ring

end B13GaussianResponseAggregate
end

section
open Finset MeasureTheory ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open B13MiddleCentralSupport B13MiddleMajorArcs B13RamanujanCentering
open scoped Classical ArithmeticFunction.Moebius

namespace B13MiddleRamanujanBridge

noncomputable def continuousCenter (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∑ m ∈ centralIndices n, A m * ∑ b ∈ selectedPrimes n,
    ∑ d ∈ Icc 1 (cutoffU n) with gate (d*b),
      (-(μ d : ℂ)*(vonMangoldt b : ℂ)) *
        ((∑ q ∈ d.divisors, circleCoefficient q (-(↑(n-m) : ℤ))) / (d*b : ℕ))

set_option maxHeartbeats 13000000 in
theorem full_circle_sub_continuousCenter (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ)
    (hn : 0 < n) :
    (∫ t : ℝ in 0..1,
      (∑ m ∈ centralIndices n, A m*phase ((m : ℝ)*t)) *
      (∑ k ∈ centralIndices n, (frozenRight n gate k : ℂ)*phase ((k : ℝ)*t)) *
      phase (-(n : ℝ)*t)) - continuousCenter n gate A =
    ∑ m ∈ centralIndices n, A m * ∑ b ∈ selectedPrimes n,
      ∑ d ∈ Icc 1 (cutoffU n) with gate (d*b) ∧ d ∣ n-m,
        (-(μ d : ℂ)*(vonMangoldt b : ℂ)) *
          ((if b ∣ (n-m)/d then (1 : ℂ) else 0) - 1/(b : ℂ)) := by
  rw [full_circle_frozen_step n gate A hn]
  unfold continuousCenter
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  simp only [sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hpos : 0 < d := (mem_Icc.mp hd).1
  by_cases hg : gate (d*b)
  · simp only [hg,true_and,ite_true]
    rw [show (∑ q ∈ d.divisors, circleCoefficient q (-(↑(n-m) : ℤ))) =
        ∑ q ∈ d.divisors, reducedRamanujan q (-(↑(n-m) : ℤ)) from rfl]
    have hm := ramanujan_centered_congruence b d (n-m) hpos
    by_cases h : d ∣ n-m
    · simp only [ite_eq_left h] at hm ⊢
      rw [← hm,mul_sub]
      by_cases h' : d*b ∣ n-m <;> simp [h']
    · have h' : ¬d*b ∣ n-m := fun hh => h ((dvd_mul_right d b).trans hh)
      rw [ramanujan_divisors_total_neg d (n-m) hpos]
      simp [h,h']
  · simp [hg]

end B13MiddleRamanujanBridge
end

section
open Finset
open B13BilateralVaughanReductionProof DyadicMixedB4Scale
open B13MiddleCentralSupport
open scoped Classical

namespace B13ResonantRows

set_option maxHeartbeats 13000000 in
theorem resonant_denominators_eq {n : ℕ} {gate : ℕ → Prop} (hn : 0 < n)
    {i : Σ _ : ℕ, ℕ} (hi : i ∈ rightItems n gate) {B : ℕ}
    (hU : cutoffU n ≤ B) (hB : B ≤ cutoffB n) :
    (Icc 1 B).filter (fun q => q ∣ itemStep i) = i.2.divisors := by
  obtain ⟨hb,hd⟩ := mem_sigma.mp hi
  have hd' := mem_Icc.mp (mem_filter.mp hd).1
  have hbp := (mem_filter.mp hb).2.1
  have hb' := mem_Ioc.mp (mem_filter.mp hb).1
  have hdenom := middle_resonant_denominators hn hb'.1 hbp hd'.1 hd'.2
  ext q
  constructor
  · intro hq
    obtain ⟨hm,hh⟩ := mem_filter.mp hq
    have hiq := mem_Icc.mp hm
    rw [← hdenom]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hiq.1,hiq.2.trans hB⟩,hh⟩
  · intro hq
    have hdiv := Nat.dvd_of_mem_divisors hq
    have hqU := (Nat.le_of_dvd hd'.1 hdiv).trans (hd'.2.trans hU)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq,hqU⟩,
      hdiv.trans (dvd_mul_right _ _)⟩

set_option maxHeartbeats 13000000 in
theorem cutoffU_le_cutoffB {n : ℕ} (hn : 0 < n) : cutoffU n ≤ cutoffB n :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))

set_option maxHeartbeats 13000000 in
theorem sum_resonant_denominators {M : Type*} [AddCommMonoid M] (n : ℕ) (gate : ℕ → Prop) (hn : 0 < n)
    (F : (Σ _ : ℕ, ℕ) → ℕ → M) :
    (∑ i ∈ rightItems n gate, ∑ q ∈ i.2.divisors, F i q) =
      ∑ q ∈ Icc 1 (cutoffU n), ∑ i ∈ rightItems n gate with q ∣ itemStep i, F i q := by
  calc
    _ = ∑ i ∈ rightItems n gate, ∑ q ∈ Icc 1 (cutoffU n) with q ∣ itemStep i, F i q := by
      refine sum_congr rfl fun i hi => ?_
      rw [resonant_denominators_eq hn hi le_rfl (cutoffU_le_cutoffB hn)]
    _ = _ := by
      simp only [sum_filter]
      exact sum_comm

end B13ResonantRows
end

section
open Finset
open B13BilateralVaughanReductionProof DyadicMixedB4Scale
open B13MiddleCentralSupport B13MiddleMajorArcs B13MiddleRamanujanBridge
open B13GaussianResponseAggregate B13ResonantRows
open scoped Classical

namespace B13GaussianReference

noncomputable def gaussianReference (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 (cutoffU n),
    ∑ i ∈ rightItems n gate with q ∣ itemStep i,
      (itemWeight i/(itemStep i : ℂ)) *
        ∑ m ∈ centralIndices n, A m*circleCoefficient q ((m : ℤ)-(n : ℤ))*
          endpointResponse n q (itemStep i) (n-m)

set_option maxHeartbeats 13000000 in
theorem continuousCenter_eq_rows (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n) :
    continuousCenter n gate A = ∑ q ∈ Icc 1 (cutoffU n),
      ∑ i ∈ rightItems n gate with q ∣ itemStep i,
        (itemWeight i/(itemStep i : ℂ)) *
          ∑ m ∈ centralIndices n, A m*circleCoefficient q ((m : ℤ)-(n : ℤ)) := by
  let S := rightItems n gate
  let B := cutoffU n
  let M := centralIndices n
  let w (i : Σ _ : ℕ, ℕ) := itemWeight i/(itemStep i : ℂ)
  let c (m q : ℕ) := circleCoefficient q ((m : ℤ)-(n : ℤ))
  have hc (m q : ℕ) (hm : m ∈ M) : circleCoefficient q (-(↑(n-m) : ℤ)) = c m q := by
    have h := (mem_Ioo.mp hm).2
    have hm' : m ≤ n := by omega
    unfold c
    rw [Nat.cast_sub hm']
    congr 1
    ring
  calc
    _ = ∑ m ∈ M, ∑ i ∈ S, ∑ q ∈ i.2.divisors, (w i)*(A m*c m q) := by
      unfold continuousCenter
      refine sum_congr rfl fun m hm => ?_
      unfold S rightItems
      rw [sum_sigma,mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp only [w,itemStep,itemWeight,hc m _ hm,div_eq_mul_inv,mul_sum,sum_mul]
      refine sum_congr rfl fun q _ => ?_
      ring
    _ = ∑ m ∈ M, ∑ q ∈ Icc 1 B, ∑ i ∈ S with q ∣ itemStep i, (w i)*(A m*c m q) := by
      refine sum_congr rfl fun m _ => ?_
      exact sum_resonant_denominators n gate hn (fun i q => (w i)*(A m*c m q))
    _ = ∑ q ∈ Icc 1 B, ∑ i ∈ S with q ∣ itemStep i, ∑ m ∈ M, (w i)*(A m*c m q) := by
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_comm
    _ = _ := by simp only [← mul_sum,w,c,S,B,M]

set_option maxHeartbeats 13000000 in
theorem gaussianReference_sub_center (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n) :
    gaussianReference n gate A - continuousCenter n gate A = totalEndpointError n gate A := by
  rw [continuousCenter_eq_rows n gate A hn]
  unfold gaussianReference totalEndpointError
  simp only [← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
  congr 1
  refine sum_congr rfl fun m _ => ?_
  ring

end B13GaussianReference
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4ArcCenters
open DyadicMixedB4Ramanujan
open B13MiddleCentralSupport B13MiddleLongExactSplit
open scoped Classical

namespace B13CentralPeriod

set_option maxHeartbeats 13000000 in
theorem periodic_centralShift (n : ℕ) (A : ℕ → ℂ) :
    Function.Periodic (centralShift n A) 1 := by
  intro t
  have htarget : phase (-(n : ℝ)*(t+1)) = phase (-(n : ℝ)*t) := by
    rw [mul_add,mul_one,phase_add,phase_neg,phase_nat,map_one,mul_one]
  have hphase (m : ℕ) : phase ((m : ℝ)*(t+1)) = phase ((m : ℝ)*t) := by
    rw [mul_add,mul_one,phase_add,phase_nat,mul_one]
  unfold centralShift
  simp only [htarget,hphase]

set_option maxHeartbeats 13000000 in
theorem norm_centralShift_le (n : ℕ) (A : ℕ → ℂ) (t : ℝ) :
    ‖centralShift n A t‖ ≤ ∑ m ∈ centralIndices n, ‖A m‖ := by
  unfold centralShift
  rw [norm_mul,norm_phase',mul_one]
  refine (norm_sum_le _ _).trans_eq ?_
  simp

set_option maxHeartbeats 13000000 in
theorem centralShift_energy_two_periods (n : ℕ) (A : ℕ → ℂ) (a : ℝ) :
    (∫ t : ℝ in Set.Icc (-1) 1, ‖centralShift n A (a+t)‖^2) =
      2*∑ m ∈ centralIndices n, ‖A m‖^2 := by
  let F (t : ℝ) := ‖centralShift n A t‖^2
  have hcont : Continuous F := by unfold F centralShift phase; fun_prop
  have hper : Function.Periodic F 1 := by
    intro t
    unfold F
    rw [periodic_centralShift n A t]
  have h1 (s : ℝ) : (∫ t : ℝ in s..s+1, F t) = ∑ m ∈ centralIndices n, ‖A m‖^2 := by
    rw [hper.intervalIntegral_add_eq s 0,zero_add]
    exact centralShift_parseval n A
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  change (∫ t : ℝ in -1..1, F (a+t)) = _
  simp_rw [add_comm a]
  rw [intervalIntegral.integral_comp_add_right]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1+a) a) (hcont.intervalIntegrable a (1+a))
  rw [← hadd]
  have hleft : (∫ t : ℝ in -1+a..a, F t) = ∑ m ∈ centralIndices n, ‖A m‖^2 := by
    simpa only [show -1+a+1 = a by ring] using h1 (-1+a)
  rw [hleft,add_comm 1 a,h1]
  ring

end B13CentralPeriod
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4EnergyTail
open B13MiddleCentralSupport B13MiddleLongExactSplit B13MiddleMajorArcs
open B13MiddleResonantRiemann B13GaussianMajorKernel B13GaussianContinuumError
open B13CentralPeriod B13ResonantHarmonic
open scoped Classical

namespace B13ResonantGaussianAggregate

noncomputable def cutoffIntegral (n q a : ℕ) (A : ℕ → ℂ) (i : Σ _ : ℕ, ℕ) : ℂ :=
  let T := arcWidth n (cutoffH n) q
  ∫ t : ℝ, centralShift n A ((a : ℝ)/q+t)*(cutoffDifference ((T⁻¹)^2) T t : ℂ) *
    continuum (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i) t

noncomputable def totalCutoffError (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 (cutoffU n), ∑ a ∈ range q with a.Coprime q,
    ∑ i ∈ rightItems n gate with q ∣ itemStep i, itemWeight i*cutoffIntegral n q a A i

noncomputable def perDenominator (n q : ℕ) (A : ℕ → ℂ) : ℝ :=
  let T := arcWidth n (cutoffH n) q
  Real.sqrt (2*∑ m ∈ centralIndices n, ‖A m‖^2) / Real.pi *
      Real.sqrt (4*Real.sqrt (Real.pi*(T⁻¹)^2)) +
    (∑ m ∈ centralIndices n, ‖A m‖) / Real.pi * Real.sqrt (Real.pi/(Real.pi*(T⁻¹)^2))

set_option maxHeartbeats 13000000 in
theorem norm_cutoffIntegral_le (n q a : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ)
    (i : Σ _ : ℕ, ℕ) (hi : i ∈ rightItems n gate) (hn : 0 < n) (hq : 0 < q)
    (hH : 0 < cutoffH n) (hHn : cutoffH n ≤ n) :
    ‖cutoffIntegral n q a A i‖ ≤ perDenominator n q A / (itemStep i : ℝ) := by
  let T := arcWidth n (cutoffH n) q
  let f (t : ℝ) := centralShift n A ((a : ℝ)/q+t)
  have hT : 0 < T := by
    unfold T arcWidth
    positivity
  have hT1 : T ≤ 1 := by
    unfold T arcWidth
    apply (div_le_one (by positivity)).mpr
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact (by exact_mod_cast hHn : (cutoffH n : ℝ) ≤ n).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) n))
  have hwide : 1 ≤ Real.pi*(T⁻¹)^2*T^2 := by
    have he : Real.pi*(T⁻¹)^2*T^2 = Real.pi := by field_simp [hT.ne']
    rw [he]
    linarith only [Real.pi_gt_three]
  have hf : Continuous f := by unfold f centralShift phase; fun_prop
  have hs : 0 < itemStep i := (itemStep_bounds hi).1
  have hM : 0 ≤ ∑ m ∈ centralIndices n, ‖A m‖ := by positivity
  have h := norm_global_cutoff_integral_le (l := trim n/itemStep i) (r := (n-trim n-1)/itemStep i)
    (pow_pos (inv_pos.mpr hT) 2) hT.le hT1 hwide hs f hf hM
    (fun t => norm_centralShift_le n A ((a : ℝ)/q+t))
  have he := centralShift_energy_two_periods n A ((a : ℝ)/q)
  change (∫ t : ℝ in Set.Icc (-1) 1, ‖f t‖^2) = _ at he
  rw [he] at h
  refine h.trans_eq ?_
  unfold perDenominator
  dsimp only
  field_simp [Real.pi_pos.ne',(by exact_mod_cast hs.ne' : (itemStep i : ℝ) ≠ 0)] <;> ring

set_option maxHeartbeats 13000000 in
theorem norm_totalCutoffError_le (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ)
    (hn : 0 < n) (hH : 0 < cutoffH n) (hHn : cutoffH n ≤ n) :
    ‖totalCutoffError n gate A‖ ≤ logBudget n*(1+Real.log (middleStepBound n))*
      ∑ q ∈ Icc 1 (cutoffU n), perDenominator n q A := by
  let B := cutoffU n
  let V := middleStepBound n
  let W := logBudget n*(1+Real.log V)
  have hV : B ≤ V := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hr : 1 ≤ rootCut n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
    unfold B V middleStepBound
    simpa only [mul_one] using Nat.mul_le_mul_left (cutoffU n) hr
  have hBp : 1 ≤ B := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) (by norm_num))
  have hW : 0 ≤ W := by
    unfold W
    exact mul_nonneg (zero_le_one.trans (one_le_logBudget n))
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hBp.trans hV : (1 : ℝ) ≤ V)))
  change ‖totalCutoffError n gate A‖ ≤ W*_
  unfold totalCutoffError
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  have hqpos : 0 < q := (mem_Icc.mp hq).1
  let D := perDenominator n q A
  have hD : 0 ≤ D := by unfold D perDenominator; positivity
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ range q with a.Coprime q, D*(W/(q : ℝ)) := by
      refine sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ rightItems n gate with q ∣ itemStep i,
            D*(‖itemWeight i‖/(itemStep i : ℝ)) := by
          refine sum_le_sum fun i hi => ?_
          rw [norm_mul]
          have h := mul_le_mul_of_nonneg_left
            (norm_cutoffIntegral_le n q a gate A i (mem_filter.mp hi).1 hn hqpos hH hHn)
            (norm_nonneg (itemWeight i))
          exact h.trans_eq (by unfold D; ring)
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (norm_weight_over_step_le n q gate hn hqpos ((mem_Icc.mp hq).2.trans hV)) hD
    _ ≤ (q : ℝ)*(D*(W/(q : ℝ))) := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (card_filter_le ..).trans_eq (card_range q)
    _ = _ := by
      field_simp [(by exact_mod_cast hqpos.ne' : (q : ℝ) ≠ 0)]
      ring

end B13ResonantGaussianAggregate
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4ArcCenters
open B13MiddleCentralSupport B13MiddleLongExactSplit B13MiddleMajorArcs B13CentralPeriod
open B13MiddleResonantRiemann B13GaussianMajorKernel B13GaussianMode B13GaussianReference
open B13GaussianResponseAggregate B13ResonantGaussianAggregate B13RamanujanCentering
open scoped Classical

namespace B13GaussianArcSum

noncomputable def localContinuum (n : ℕ) (i : Σ _ : ℕ, ℕ) : ℝ → ℂ :=
  continuum (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i)

noncomputable def shiftedProduct (n q a : ℕ) (A : ℕ → ℂ) (i : Σ _ : ℕ, ℕ) (t : ℝ) : ℂ :=
  centralShift n A ((a : ℝ)/q+t)*localContinuum n i t

noncomputable def sharpArc (n q a : ℕ) (A : ℕ → ℂ) (i : Σ _ : ℕ, ℕ) : ℂ :=
  let T := arcWidth n (cutoffH n) q
  ∫ t : ℝ in -T..T, shiftedProduct n q a A i t

noncomputable def gaussianArc (n q a : ℕ) (A : ℕ → ℂ) (i : Σ _ : ℕ, ℕ) : ℂ :=
  let T := arcWidth n (cutoffH n) q
  ∫ t : ℝ, frequencyWeight ((T⁻¹)^2) t*shiftedProduct n q a A i t

noncomputable def sharpSum (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 (cutoffU n), ∑ a ∈ range q with a.Coprime q,
    ∑ i ∈ rightItems n gate with q ∣ itemStep i, itemWeight i*sharpArc n q a A i

set_option maxHeartbeats 13000000 in
theorem cutoffIntegral_eq_sub (n q a : ℕ) (A : ℕ → ℂ) (i : Σ _ : ℕ, ℕ)
    (hn : 0 < n) (hq : 0 < q) (hH : 0 < cutoffH n) :
    cutoffIntegral n q a A i = sharpArc n q a A i-gaussianArc n q a A i := by
  let T := arcWidth n (cutoffH n) q
  have hT : 0 < T := by unfold T arcWidth; positivity
  obtain ⟨C,hC,hCont⟩ := continuum_bounded (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i)
  have hS : Continuous (fun t => centralShift n A ((a : ℝ)/q+t)) := by
    unfold centralShift phase
    fun_prop
  have hP : Continuous (shiftedProduct n q a A i) := hS.mul (continuous_continuum ..)
  have hM : 0 ≤ ∑ m ∈ centralIndices n, ‖A m‖ := by positivity
  have hbound (t : ℝ) : ‖shiftedProduct n q a A i t‖ ≤ (∑ m ∈ centralIndices n, ‖A m‖)*C := by
    unfold shiftedProduct localContinuum
    rw [norm_mul]
    exact mul_le_mul (norm_centralShift_le n A _) (hCont t) (norm_nonneg _) hM
  calc
    _ = ∫ t : ℝ, (cutoffDifference ((T⁻¹)^2) T t : ℂ)*shiftedProduct n q a A i t := by
      unfold cutoffIntegral
      apply integral_congr_ae
      exact ae_of_all _ fun t => by unfold T shiftedProduct localContinuum; ring
    _ = _ := cutoff_mul_eq_truncated_sub_gaussian (pow_pos (inv_pos.mpr hT) 2) hT.le
      (mul_nonneg hM hC) (shiftedProduct n q a A i) hP hbound

set_option maxHeartbeats 13000000 in
theorem centralShift_eq_modes (n : ℕ) (A : ℕ → ℂ) (t : ℝ) :
    centralShift n A t =
      ∑ m ∈ centralIndices n, A m*phase ((((m : ℤ)-(n : ℤ) : ℤ) : ℝ)*t) := by
  unfold centralShift
  rw [sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_assoc,← phase_add]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 13000000 in
theorem gaussianArc_eq_modes (n q a : ℕ) (A : ℕ → ℂ) (i : Σ _ : ℕ, ℕ)
    (hn : 0 < n) (hq : 0 < q) (hH : 0 < cutoffH n) (hv : 0 < itemStep i)
    (htrim : 2*trim n+1 ≤ n) :
    gaussianArc n q a A i =
      (itemStep i : ℝ)⁻¹ • ∑ m ∈ centralIndices n,
        A m*phase ((((m : ℤ)-(n : ℤ) : ℤ) : ℝ)*((a : ℝ)/q))*
          endpointResponse n q (itemStep i) (n-m) := by
  let T := arcWidth n (cutoffH n) q
  let p (m : ℕ) (t : ℝ) := phase ((((m : ℤ)-(n : ℤ) : ℤ) : ℝ)*t)
  let G := frequencyWeight ((T⁻¹)^2)
  let F (m : ℕ) (t : ℝ) := G t*(p m t*localContinuum n i t)
  have hT : 0 < T := by unfold T arcWidth; positivity
  have ha : 0 < (T⁻¹)^2 := pow_pos (inv_pos.mpr hT) 2
  have hsplit (m : ℕ) (t : ℝ) : p m ((a : ℝ)/q+t) = p m ((a : ℝ)/q)*p m t := by
    unfold p
    rw [mul_add,phase_add]
  obtain ⟨C,hC,hCont⟩ := continuum_bounded (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i)
  have hFi (m : ℕ) : Integrable (F m) := by
    apply gaussian_mul_integrable ha hC
    · have hc : Continuous (localContinuum n i) := continuous_continuum ..
      exact (show Continuous (p m) by unfold p phase; fun_prop).mul hc
    · intro t
      unfold p
      rw [norm_mul,norm_phase',one_mul]
      exact hCont t
  have heq : (fun t => G t*shiftedProduct n q a A i t) =
      fun t => ∑ m ∈ centralIndices n, (A m*p m ((a : ℝ)/q))*F m t := by
    funext t
    unfold shiftedProduct
    rw [centralShift_eq_modes]
    change G t*((∑ m ∈ centralIndices n, A m*p m ((a : ℝ)/q+t))*localContinuum n i t) = _
    simp only [hsplit,sum_mul,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    unfold F
    ring
  unfold gaussianArc
  change (∫ t : ℝ, G t*shiftedProduct n q a A i t) = _
  rw [heq,integral_finsetSum _ (fun m _ => (hFi m).const_mul _),Finset.smul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_const_mul]
  have hm' : m ≤ n := by have hh := (mem_Ioo.mp hm).2; omega
  have hp (t : ℝ) : p m t = phase (-((n-m : ℕ):ℝ)*t) := by
    unfold p
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Nat.cast_sub hm']
    congr 1
    ring
  have hG : (∫ t : ℝ, F m t) = (itemStep i : ℝ)⁻¹ • endpointResponse n q (itemStep i) (n-m) := by
    calc
      _ = ∫ t : ℝ, phase (-((n-m : ℕ):ℝ)*t)*G t*localContinuum n i t := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        unfold F
        rw [hp]
        ring
      _ = _ := by
        unfold G endpointResponse localContinuum
        simpa only [neg_mul] using gaussian_continuum_eq (x := (n-m : ℕ)) n (itemStep i) hv htrim
  rw [hG]
  simp only [Algebra.smul_def]
  ring

set_option maxHeartbeats 13000000 in
theorem sharpSum_sub_gaussianReference (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ)
    (hn : 0 < n) (hH : 0 < cutoffH n) (htrim : 2*trim n+1 ≤ n) :
    sharpSum n gate A-gaussianReference n gate A = totalCutoffError n gate A := by
  let S := rightItems n gate
  let B := cutoffU n
  let M := centralIndices n
  have hg (q : ℕ) (hq : 0 < q) (i : Σ _ : ℕ, ℕ) (hi : i ∈ S) :
      (∑ a ∈ range q with a.Coprime q, gaussianArc n q a A i) =
        (itemStep i : ℝ)⁻¹ •
          ∑ m ∈ M, A m*circleCoefficient q ((m : ℤ)-(n : ℤ))*
            endpointResponse n q (itemStep i) (n-m) := by
    have hv : 0 < itemStep i := (itemStep_bounds hi).1
    simp only [gaussianArc_eq_modes n q _ A i hn hq hH hv htrim,← Finset.smul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    have hc : circleCoefficient q ((m : ℤ)-(n : ℤ)) =
        ∑ a ∈ range q with a.Coprime q, phase ((((m : ℤ)-(n : ℤ) : ℤ) : ℝ)*((a : ℝ)/q)) :=
      reducedRamanujan_eq_unit_sum _ _ hq
    rw [hc,mul_sum,sum_mul]
  have href : gaussianReference n gate A =
      ∑ q ∈ Icc 1 B, ∑ a ∈ range q with a.Coprime q,
        ∑ i ∈ S with q ∣ itemStep i, itemWeight i*gaussianArc n q a A i := by
    unfold gaussianReference
    refine sum_congr rfl fun q hq => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum,hg q (mem_Icc.mp hq).1 i (mem_filter.mp hi).1]
    have hmap : algebraMap ℝ ℂ ((itemStep i : ℝ)⁻¹) = (itemStep i : ℂ)⁻¹ := by
      rw [map_inv₀,map_natCast]
    simp only [Algebra.smul_def,hmap,div_eq_mul_inv,mul_assoc,M]
  simp only [S,B] at href
  rw [href]
  unfold sharpSum totalCutoffError
  simp only [← sum_sub_distrib,← mul_sub]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  rw [cutoffIntegral_eq_sub n q a A i hn (mem_Icc.mp hq).1 hH]

end B13GaussianArcSum
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
open DyadicMixedB4ArcCenters DyadicMixedB4ArcDecomposition
open DyadicMixedB4Ramanujan
open B13MiddleMajorArcs

namespace B13GaussianArcTranslate

set_option maxHeartbeats 13000000 in
theorem integral_wrap_shifted {n H : ℕ} (hn : 0 < n) (hH : H ≤ n)
    (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t : ℝ in 0..1, (arc n H ⟨1,0⟩).indicator f t) +
      (∫ t : ℝ in 0..1, (arc n H ⟨1,1⟩).indicator (fun t => f (t-1)) t) =
      ∫ t : ℝ in -arcWidth n H 1..arcWidth n H 1, f t := by
  let w := arcWidth n H 1
  have hw0 : 0 ≤ w := by unfold w arcWidth; positivity
  have hw1 : w ≤ 1 := by
    simpa only [w,arcWidth,Nat.cast_one,one_mul] using
      (div_le_one (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by exact_mod_cast hH : (H : ℝ) ≤ n)
  have h0 : Set.Icc 0 1 ∩ arc n H ⟨1,0⟩ = Set.Icc 0 w := by
    ext t
    change (0 ≤ t ∧ t ≤ 1) ∧ |t - (0 : ℝ)/1| ≤ w ↔ 0 ≤ t ∧ t ≤ w
    rw [zero_div,sub_zero,abs_le]
    constructor
    · exact fun h => ⟨h.1.1,h.2.2⟩
    · exact fun h => ⟨⟨h.1,h.2.trans hw1⟩,by linarith only [h.1,hw0],h.2⟩
  have h1 : Set.Icc 0 1 ∩ arc n H ⟨1,1⟩ = Set.Icc (1-w) 1 := by
    ext t
    change (0 ≤ t ∧ t ≤ 1) ∧ |t - (1 : ℝ)/1| ≤ w ↔ 1-w ≤ t ∧ t ≤ 1
    rw [div_one,abs_le]
    constructor
    · exact fun h => ⟨by linarith only [h.2.1],h.1.2⟩
    · refine fun h => ⟨⟨by linarith only [h.1,hw1],h.2⟩,?_,?_⟩ <;>
        linarith only [h.1,h.2,hw0]
  have hi0 : (∫ t : ℝ in 0..1, (arc n H ⟨1,0⟩).indicator f t) = ∫ t : ℝ in 0..w, f t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator (arc_measurable ..),h0,intervalIntegral.integral_of_le hw0,
      integral_Icc_eq_integral_Ioc]
  have hi1 : (∫ t : ℝ in 0..1, (arc n H ⟨1,1⟩).indicator (fun t => f (t-1)) t) =
      ∫ t : ℝ in -w..0, f t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator (arc_measurable ..),h1,
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hw0] : 1-w ≤ 1),
      intervalIntegral.integral_comp_sub_right]
    simp only [sub_self]
    rw [show 1-w-1 = -w by ring]
  rw [hi0,hi1,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

set_option maxHeartbeats 13000000 in
theorem sum_shifted_modes {n H q : ℕ} (hn : 0 < n) (hH : H ≤ n) (hq : 0 < q)
    (k : ℤ) (f : ℝ → ℂ) (hf : Continuous f) :
    (∑ a ∈ numSet q, ∫ t : ℝ in 0..1, (arc n H ⟨q,a⟩).indicator
      (fun x => phase ((k : ℝ)*x)*f (x-(a : ℝ)/q)) t) =
      circleCoefficient q k *
        ∫ t : ℝ in -arcWidth n H q..arcWidth n H q, phase ((k : ℝ)*t)*f t := by
  by_cases hq1 : q = 1
  · subst q
    let g (x : ℝ) := phase ((k : ℝ)*x)*f x
    have hg : Continuous g := by unfold g phase; fun_prop
    have hp : phase (k : ℝ) = 1 := by
      unfold phase
      have he : (((2*Real.pi*(k : ℝ) : ℝ) : ℂ)*Complex.I) =
          (k : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by push_cast; ring
      rw [he]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hshift (x : ℝ) : phase ((k : ℝ)*x)*f (x-1) = g (x-1) := by
      unfold g
      have hx : (k : ℝ)*x = (k : ℝ)*(x-1)+k := by ring
      rw [hx,phase_add,hp,mul_one]
    have hnums : numSet 1 = {0,1} := by decide
    rw [hnums,sum_insert (by simp : 0 ∉ ({1} : Finset ℕ)),sum_singleton,circleCoefficient,ite_eq_left rfl,one_mul]
    simp only [Nat.cast_zero,Nat.cast_one,div_one,sub_zero,hshift]
    exact integral_wrap_shifted hn hH g hg
  · have hq' : 1 < q := by omega
    rw [circleCoefficient,ite_eq_right hq1,ramanujan,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [intervalTranslate_arc hn hH hq' ha, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change phase ((k : ℝ)*(t+(a : ℝ)/q))*f (t+(a : ℝ)/q-(a : ℝ)/q) =
      phase ((k : ℝ)*((a : ℝ)/q))*(phase ((k : ℝ)*t)*f t)
    rw [add_sub_cancel_right,mul_add,phase_add]
    ring

set_option maxHeartbeats 13000000 in
theorem sum_shifted_periodic_arcs {n H q : ℕ} (hn : 0 < n) (hH : H ≤ n) (hq : 0 < q)
    (A F : ℝ → ℂ) (hA : Continuous A) (hp : Function.Periodic A 1) (hF : Continuous F) :
    (∑ a ∈ numSet q, ∫ t : ℝ in 0..1, (arc n H ⟨q,a⟩).indicator
      (fun x => A x*F (x-(a : ℝ)/q)) t) =
      ∑ a ∈ range q with a.Coprime q,
        ∫ t : ℝ in -arcWidth n H q..arcWidth n H q, A ((a : ℝ)/q+t)*F t := by
  by_cases hq1 : q = 1
  · subst q
    let g (x : ℝ) := A x*F x
    have hg : Continuous g := hA.mul hF
    have hp' (x : ℝ) : A x = A (x-1) := by
      have h := hp (x-1)
      simpa only [sub_add_cancel] using h
    have he (x : ℝ) : A x*F (x-1) = g (x-1) := by
      unfold g
      exact congrArg (fun z : ℂ => z*F (x-1)) (hp' x)
    have hnums : numSet 1 = {0,1} := by decide
    rw [hnums,sum_insert (by simp : 0 ∉ ({1} : Finset ℕ)),sum_singleton]
    have hzero : (0 : ℕ).Coprime 1 := by decide
    simp only [Nat.cast_zero,Nat.cast_one,div_one,sub_zero,he,range_one,filter_singleton,
      ite_eq_left hzero,sum_singleton,zero_add]
    exact integral_wrap_shifted hn hH g hg
  · have hq' : 1 < q := by omega
    have hnums := numSet_eq_coprime_filter hq'
    conv_rhs => rw [← hnums]
    refine sum_congr rfl fun a ha => ?_
    rw [intervalTranslate_arc hn hH hq' ha]
    apply intervalIntegral.integral_congr
    intro t _
    change A (t+(a : ℝ)/q)*F (t+(a : ℝ)/q-(a : ℝ)/q) =
      A ((a : ℝ)/q+t)*F t
    rw [add_sub_cancel_right,add_comm t]

end B13GaussianArcTranslate
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
open DyadicMixedB4ArcDecomposition DyadicMixedB4ArcCenters
open B13MiddleMajorArcs B13MiddleResonantRiemann
open scoped Classical

namespace B13MiddleResonantAggregate

noncomputable def quadratureError {ι : Type*} (S : Finset ι) (v l r : ι → ℕ) (w : ι → ℂ)
    (n B H : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ B13MiddleMajorArcs.centers B, (arc n H i).indicator (fun x =>
    ∑ j ∈ S with i.1 ∣ v j, w j*(wave (v j) (l j) (r j) x -
      continuum (v j) (l j) (r j) (x-(i.2 : ℝ)/i.1))) t

set_option maxHeartbeats 13000000 in
theorem norm_quadratureError_le {ι : Type*} (S : Finset ι) (v l r : ι → ℕ) (w : ι → ℂ)
    {n B H V : ℕ} (hn : 0 < n) (hwidth : 2*H*B < n) (hw : 4*Real.pi*H*V ≤ n)
    (hv : ∀ j ∈ S, 0 < v j ∧ v j ≤ V) (hlr : ∀ j ∈ S, l j ≤ r j)
    (A : ℝ → ℂ) (hA : Continuous A) :
    ‖∫ t : ℝ in 0..1, A t*quadratureError S v l r w n B H t‖ ≤
      (4*∑ j ∈ S, ‖w j‖)*Real.sqrt (4*(H : ℝ)*B/n)*
        Real.sqrt (∫ t : ℝ in 0..1, ‖A t‖^2) := by
  let P := quadratureError S v l r w n B H
  let C : ℝ := 4*∑ j ∈ S, ‖w j‖
  let Ω := Set.Icc (0 : ℝ) 1 ∩ wide n B H
  have hC : 0 ≤ C := by unfold C; positivity
  have hP0 (t : ℝ) (ht : t ∉ wide n B H) : P t = 0 := by
    unfold P quadratureError
    refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
    intro h
    apply ht
    rw [wide_eq_arcs]
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,h⟩⟩
  have hP (t : ℝ) : ‖P t‖ ≤ C := by
    by_cases ht : t ∈ wide n B H
    · have hh := ht
      rw [wide_eq_arcs] at hh
      obtain ⟨i,hi,ha⟩ := by simpa only [Set.mem_iUnion] using hh
      have hq : 0 < i.1 := (mem_Icc.mp (mem_sigma.mp hi).1).1
      let u := t - (i.2 : ℝ)/i.1
      have hu : |u| ≤ (H : ℝ)/((i.1 : ℝ)*n) := ha
      have he : t = u+(i.2 : ℝ)/i.1 := by dsimp [u]; ring
      unfold P quadratureError
      rw [sum_eq_single_of_mem i hi, Set.indicator_of_mem ha]
      · refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ j ∈ S with i.1 ∣ v j, 4*‖w j‖ := by
            refine sum_le_sum fun j hj => ?_
            obtain ⟨hjS,hdiv⟩ := mem_filter.mp hj
            have hv' : (v j : ℝ) ≤ V := by exact_mod_cast (hv j hjS).2
            have hsmall : 4*Real.pi*(v j : ℝ)*|u| ≤ 1 := by
              refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
              rw [← mul_div_assoc]
              apply (div_le_one (by positivity)).mpr
              have hleft : 4*Real.pi*(v j : ℝ)*H ≤ n :=
                (by gcongr : 4*Real.pi*(v j : ℝ)*H ≤ 4*Real.pi*V*H).trans
                  (by simpa [mul_assoc,mul_left_comm,mul_comm] using hw)
              have hright : (n : ℝ) ≤ (i.1 : ℝ)*n := by
                have hq' : (1 : ℝ) ≤ i.1 := by exact_mod_cast hq
                nlinarith only [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg n)]
              exact hleft.trans hright
            have hphase : wave (v j) (l j) (r j) t = wave (v j) (l j) (r j) u := by
              rw [he,wave_at_cell_center hq hdiv]
            rw [norm_mul,hphase,mul_comm (4 : ℝ)]
            exact mul_le_mul_of_nonneg_left
              (norm_wave_sub_continuum_le (hv j hjS).1 (hlr j hjS) hsmall) (norm_nonneg _)
          _ ≤ C := by
            unfold C
            rw [mul_sum]
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => by positivity
      · intro a ha' hne
        refine Set.indicator_of_notMem ?_ _
        intro hat
        exact Set.disjoint_left.mp (arcs_disjoint hn hwidth ha' hi hne) hat ha
    · rw [hP0 t ht,norm_zero]
      exact hC
  have hmeas : Measurable P := by
    unfold P quadratureError
    refine Finset.measurable_fun_sum _ fun i _ => Measurable.indicator ?_ (arc_measurable n H i)
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    have hc : Continuous (fun t => continuum (v j) (l j) (r j) (t-(i.2 : ℝ)/i.1)) :=
      (continuous_continuum ..).comp (continuous_id.sub continuous_const)
    exact measurable_const.mul ((by unfold wave phase; fun_prop : Measurable (wave (v j) (l j) (r j))).sub hc.measurable)
  have heq : (fun t => A t*P t) = (wide n B H).indicator (fun t => A t*P t) := by
    funext t
    by_cases ht : t ∈ wide n B H
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht,hP0 t ht,mul_zero]
  have hprod : (∫ t : ℝ in 0..1, A t*P t) = ∫ t in Ω, A t*P t := by
    conv_lhs => rw [heq]
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator (wide_measurable n B H)]
  have hdom : IntegrableOn (fun t => C*‖A t‖) Ω :=
    ((continuous_const.mul hA.norm).continuousOn.integrableOn_Icc).mono_set Set.inter_subset_left
  have hpoint (t : ℝ) : ‖A t*P t‖ ≤ C*‖A t‖ := by
    rw [norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hP t) (norm_nonneg _)
  have hInt : IntegrableOn (fun t => A t*P t) Ω :=
    (show Integrable (fun t => C*‖A t‖) (volume.restrict Ω) from hdom).mono'
      (hA.measurable.mul hmeas).aestronglyMeasurable (ae_of_all _ hpoint)
  change ‖∫ t in (0 : ℝ)..1, A t*P t‖ ≤ _
  rw [hprod]
  calc
    _ ≤ ∫ t in Ω, ‖A t*P t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ω, C*‖A t‖ := integral_mono hInt.norm hdom hpoint
    _ ≤ _ := by
      rw [integral_const_mul]
      have h := mul_le_mul_of_nonneg_left (integral_norm_over_wide_le n B H hn A hA) hC
      simpa only [C,mul_assoc] using h

end B13MiddleResonantAggregate
end

section
open Finset MeasureTheory Filter Topology Asymptotics
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4EnergyTail DyadicMixedB4FinalGrowth DyadicMixedB4TailScale DyadicMixedB4PairIntegral
open B13MiddleCentralSupport B13MiddleLongExactSplit B13MiddleResonantAggregate
open scoped Classical

namespace B13MiddleQuadratureScale

noncomputable def quadrature (n : ℕ) (gate : ℕ → Prop) : ℝ → ℂ :=
  quadratureError (rightItems n gate) itemStep (fun i => trim n/itemStep i)
    (fun i => (n-trim n-1)/itemStep i) itemWeight n (cutoffU n) (cutoffH n)

set_option maxHeartbeats 13000000 in
theorem eventually_trim_ordered : ∀ᶠ n : ℕ in atTop, 2*trim n+1 ≤ n := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ)^(1/64 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/64)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hp.eventually_ge_atTop (3 : ℝ)] with n hn h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have htrim : (trim n : ℝ) ≤ (n : ℝ)^(63/64 : ℝ) := Nat.floor_le (by positivity)
  have htrim1 : 1 ≤ trim n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hmul : (n : ℝ)^(63/64 : ℝ)*(n : ℝ)^(1/64 : ℝ) = n := by
    rw [← Real.rpow_add hn0]
    norm_num
  have hh : 3*(trim n : ℝ) ≤ n := by
    calc
      _ ≤ 3*(n : ℝ)^(63/64 : ℝ) := by gcongr
      _ ≤ (n : ℝ)^(1/64 : ℝ)*(n : ℝ)^(63/64 : ℝ) := by gcongr
      _ = _ := (mul_comm ..).trans hmul
  have hh' : 3*trim n ≤ n := by exact_mod_cast hh
  omega

set_option maxHeartbeats 13000000 in
theorem norm_frozen_quadrature_le (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n)
    (htrim : 2*trim n+1 ≤ n) (hw : 16*cutoffH n*middleStepBound n ≤ n) :
    ‖∫ t : ℝ in 0..1, centralShift n A t*quadrature n gate t‖ ≤
      (4*(middleStepBound n : ℝ)*logBudget n)*Real.sqrt (4*(cutoffH n : ℝ)*cutoffU n/n)*
        Real.sqrt (∑ m ∈ centralIndices n, ‖A m‖^2) := by
  have hs (i : Sigma (fun _ : ℕ => ℕ)) (hi : i ∈ rightItems n gate) :
      itemStep i ∈ Icc 1 (middleStepBound n) :=
    mem_Icc.mpr (itemStep_bounds hi)
  have hg : (∑ i ∈ rightItems n gate, ‖itemWeight i‖) ≤
      (middleStepBound n : ℝ)*logBudget n := by
    rw [← sum_fiberwise_of_maps_to hs]
    calc
      _ ≤ ∑ _ ∈ Icc 1 (middleStepBound n), logBudget n :=
        sum_le_sum fun i _ => bound_weight_by_step n gate hn i
      _ = _ := by simp [sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 1 ≤ rootCut n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hU : cutoffU n ≤ middleStepBound n := by
    unfold middleStepBound
    simpa only [mul_one] using Nat.mul_le_mul_left (cutoffU n) hR
  have hwidth : 2*cutoffH n*cutoffU n < n := by
    have h := (Nat.mul_le_mul_left (16*cutoffH n) hU).trans hw
    have he : 16*cutoffH n*cutoffU n = 8*(2*cutoffH n*cutoffU n) := by ring
    rw [he] at h
    omega
  have hw' : 4*Real.pi*(cutoffH n : ℝ)*middleStepBound n ≤ n := by
    have hReal : 16*(cutoffH n : ℝ)*middleStepBound n ≤ n := by exact_mod_cast hw
    exact (by gcongr; linarith [Real.pi_lt_four] :
      4*Real.pi*(cutoffH n : ℝ)*middleStepBound n ≤ 16*(cutoffH n : ℝ)*middleStepBound n).trans hReal
  have hAf : Continuous (centralShift n A) := by unfold centralShift phase; fun_prop
  have hLR (i : Sigma (fun _ : ℕ => ℕ)) (_ : i ∈ rightItems n gate) :
      trim n/itemStep i ≤ (n-trim n-1)/itemStep i := Nat.div_le_div_right (by omega)
  unfold quadrature
  refine (norm_quadratureError_le (rightItems n gate) itemStep _ _ itemWeight hn hwidth hw'
    (fun _ hi => itemStep_bounds hi) hLR _ hAf).trans ?_
  rw [centralShift_parseval]
  calc
    _ ≤ (4*((middleStepBound n : ℝ)*logBudget n))*Real.sqrt (4*(cutoffH n : ℝ)*cutoffU n/n)*
        Real.sqrt (∑ m ∈ centralIndices n, ‖A m‖^2) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 13000000 in
private theorem short_denominator_scale (n : ℕ) (hn : 2 ≤ n)
    (hlog : logBudget n ≤ (n : ℝ)^(1/1024 : ℝ)) :
    Real.sqrt (4*(cutoffH n : ℝ)*cutoffU n/n) ≤
      128*(n : ℝ)^(-(29/96) : ℝ)*(n : ℝ)^(1/1024 : ℝ) := by
  let X := (n : ℝ)^(1/1024 : ℝ)
  let B := (n : ℝ)^(1/3 : ℝ)
  let U := (n : ℝ)^(1/16 : ℝ)
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hB : (cutoffB n : ℝ) ≤ B := Nat.floor_le (by positivity)
  have hU : (cutoffU n : ℝ) ≤ U := Nat.floor_le (by positivity)
  have hz : (Nat.log 2 (n+2) : ℝ) ≤ 4*X := (log2_le_four_log n hn).trans
    (mul_le_mul_of_nonneg_left ((log_le_logBudget hn0 le_rfl).trans hlog) (by norm_num))
  have hH : (cutoffH n : ℝ) ≤ 4096*B*X^2 := by
    delta cutoffH
    push_cast
    calc
      _ ≤ 256*B*(4*X)^2 := by gcongr
      _ = _ := by ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4*(4096*B*X^2)*U/n := by gcongr
    _ = 16384*((n : ℝ)^(-(29/48) : ℝ))*X^2 := by
      have hr : B*U/n = (n : ℝ)^(-(29/48) : ℝ) := by
        unfold B U
        calc
          _ = (n : ℝ)^(1/3+1/16 : ℝ)/(n : ℝ)^(1 : ℝ) :=
            by rw [Real.rpow_one,Real.rpow_add hnR]
          _ = _ := by rw [← Real.rpow_sub hnR]; norm_num
      calc
        _ = 16384*(B*U/n)*X^2 := by ring
        _ = _ := by rw [hr]
    _ = _ := by
      change 16384*((n : ℝ)^(-(29/48) : ℝ))*X^2 = (128*(n : ℝ)^(-(29/96) : ℝ)*X)^2
      have hr : ((n : ℝ)^(-(29/96) : ℝ))^2 = (n : ℝ)^(-(29/48) : ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
        norm_num
      rw [mul_pow,mul_pow,hr]
      ring

set_option maxHeartbeats 13000000 in
theorem frozen_quadrature_power (gate : ℕ → ℕ → Prop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*quadrature n (gate n) t‖ ≤
        C*(n : ℝ)^(4/5 : ℝ) := by
  obtain ⟨D,hD,hdiv⟩ := divisor_envelope
  have hD0 := (show (0 : ℝ) ≤ 1 by norm_num).trans hD
  let C := 1024*D^2
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_trim_ordered, eventually_middle_width,
    eventually_log_budget_le] with n hn ht hw hlog
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hlog0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  let X := (n : ℝ)^(1/1024 : ℝ)
  refine (norm_frozen_quadrature_le n (gate n) (lowCoefficients n) hn0 ht hw).trans ?_
  calc
    _ ≤ (4*(n : ℝ)^(9/16 : ℝ)*X)*(128*(n : ℝ)^(-(29/96) : ℝ)*X)*
        (2*(n : ℝ)^(1/2 : ℝ)*D^2*X^3) := by
      gcongr
      · exact middleStepBound_le_power n hn0
      · exact short_denominator_scale n hn hlog
      · exact root_energy_le n D hn0 hD0 hlog (hdiv n)
    _ = C*(n : ℝ)^(73/96+5/1024 : ℝ) := by
      have hpow (p q : ℝ) : (n : ℝ)^p*(n : ℝ)^q = (n : ℝ)^(p+q) := (Real.rpow_add hnR p q).symm
      have hx : X^5 = (n : ℝ)^(5/1024 : ℝ) := by
        unfold X
        rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
        norm_num
      calc
        _ = C*((n : ℝ)^(9/16 : ℝ)*((n : ℝ)^(-(29/96) : ℝ)*(n : ℝ)^(1/2 : ℝ)))*X^5 := by unfold C; ring
        _ = _ := by rw [hpow,hpow,hx,mul_assoc,hpow]; norm_num
    _ ≤ C*(n : ℝ)^(4/5 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by unfold C; positivity)

end B13MiddleQuadratureScale
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition
open B13MiddleCentralSupport B13MiddleLongExactSplit B13MiddleMajorArcs
open B13GaussianArcSum B13GaussianArcTranslate B13CentralPeriod B13ResonantRows
open B13MiddleResonantRiemann B13MiddleResonantAggregate B13MiddleQuadratureScale
open scoped Classical

namespace B13ContinuumArcBridge

noncomputable def arcPolynomial (n B H : ℕ) (S : Finset (Σ _ : ℕ, ℕ)) (v : (Σ _ : ℕ, ℕ) → ℕ)
    (K : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ c ∈ B13MiddleMajorArcs.centers B, (arc n H c).indicator
    (fun x => ∑ i ∈ S with c.1 ∣ v i, K c i x) t

set_option maxHeartbeats 13000000 in
private theorem weighted_arcPolynomial_eq (n B H : ℕ) (S : Finset (Σ _ : ℕ, ℕ))
    (v : (Σ _ : ℕ, ℕ) → ℕ) (K : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ → ℂ) (A : ℝ → ℂ) :
    (fun t => A t*arcPolynomial n B H S v K t) = fun t =>
      ∑ c ∈ B13MiddleMajorArcs.centers B, (arc n H c).indicator
        (fun x => A x*∑ i ∈ S with c.1 ∣ v i, K c i x) t := by
  funext t
  unfold arcPolynomial
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  by_cases ht : t ∈ arc n H c <;> simp [ht]

set_option maxHeartbeats 13000000 in
theorem intervalIntegrable_weighted_arcPolynomial (n B H : ℕ) (S : Finset (Σ _ : ℕ, ℕ))
    (v : (Σ _ : ℕ, ℕ) → ℕ) (K : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ → ℂ)
    (hK : ∀ c i, Continuous (K c i)) (A : ℝ → ℂ) (hA : Continuous A) :
    IntervalIntegrable (fun t => A t*arcPolynomial n B H S v K t) volume 0 1 := by
  rw [weighted_arcPolynomial_eq]
  have hc (c : Σ _ : ℕ, ℕ) :
      Continuous (fun x => A x*∑ i ∈ S with c.1 ∣ v i, K c i x) :=
    hA.mul (continuous_finsetSum _ fun i _ => hK c i)
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum (B13MiddleMajorArcs.centers B)
    (fun c _ => indicator_intervalIntegrable (hc c) (arc_measurable n H c))

noncomputable def continuumPolynomial (n : ℕ) (gate : ℕ → Prop) : ℝ → ℂ :=
  arcPolynomial n (cutoffU n) (cutoffH n) (rightItems n gate) itemStep
    (fun c i x => itemWeight i*localContinuum n i (x-(c.2 : ℝ)/c.1))

set_option maxHeartbeats 13000000 in
private theorem resonance_polynomial_short_denominators (n : ℕ) (gate : ℕ → Prop) (hn : 0 < n) (t : ℝ) :
    resonantPolynomial n gate t =
      arcPolynomial n (cutoffU n) (cutoffH n) (rightItems n gate) itemStep
        (fun _ i x => itemWeight i*wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i) x) t := by
  have hU := cutoffU_le_cutoffB hn
  have hs : B13MiddleMajorArcs.centers (cutoffU n) ⊆ B13MiddleMajorArcs.centers (cutoffB n) := by
    intro c hc
    obtain ⟨hq,ha⟩ := mem_sigma.mp hc
    obtain ⟨hql,hqu⟩ := mem_Icc.mp hq
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hql,hqu.trans hU⟩,ha⟩
  unfold resonantPolynomial arcPolynomial
  symm
  apply sum_subset hs
  intro c hc hnot
  have he : (rightItems n gate).filter (fun i => c.1 ∣ itemStep i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi',hdiv⟩ := mem_filter.mp hi
    obtain ⟨hc1,hc2⟩ := mem_sigma.mp hc
    have hh : c.1 ∈ i.2.divisors := by
      rw [← resonant_denominators_eq hn hi' hU le_rfl]
      exact mem_filter.mpr ⟨hc1,hdiv⟩
    rw [← resonant_denominators_eq hn hi' le_rfl hU] at hh
    exact hnot (mem_sigma.mpr ⟨(mem_filter.mp hh).1,hc2⟩)
  simp [he]

set_option maxHeartbeats 13000000 in
theorem resonance_integral_sub_continuum (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n) :
    (∫ t : ℝ in 0..1, centralShift n A t*resonantPolynomial n gate t) =
      (∫ t : ℝ in 0..1, centralShift n A t*continuumPolynomial n gate t) +
      (∫ t : ℝ in 0..1, centralShift n A t*quadrature n gate t) := by
  let Q := centralShift n A
  have hQ : Continuous Q := by unfold Q centralShift phase; fun_prop
  have hpoint (t : ℝ) : resonantPolynomial n gate t =
      continuumPolynomial n gate t+quadrature n gate t := by
    rw [resonance_polynomial_short_denominators n gate hn]
    unfold continuumPolynomial arcPolynomial quadrature quadratureError
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases ht : t ∈ arc n (cutoffH n) c
    · simp only [Set.indicator_of_mem ht,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold localContinuum
      ring
    · simp [ht]
  have hc : IntervalIntegrable (fun t => Q t*continuumPolynomial n gate t) volume 0 1 := by
    unfold continuumPolynomial
    refine intervalIntegrable_weighted_arcPolynomial _ _ _ _ _ _ ?_ Q hQ
    intro c i
    exact continuous_const.mul ((continuous_continuum ..).comp (continuous_id.sub continuous_const))
  have hq : IntervalIntegrable (fun t => Q t*quadrature n gate t) volume 0 1 := by
    unfold quadrature quadratureError
    refine intervalIntegrable_weighted_arcPolynomial _ _ _ _ _ _ ?_ Q hQ
    intro c i
    have hw : Continuous (wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i)) := by
      unfold wave phase
      fun_prop
    exact continuous_const.mul (hw.sub ((continuous_continuum ..).comp (continuous_id.sub continuous_const)))
  simp_rw [hpoint,mul_add]
  exact intervalIntegral.integral_add hc hq

set_option maxHeartbeats 13000000 in
theorem continuum_integral_eq_sharpSum (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n)
    (hH : cutoffH n ≤ n) :
    (∫ t : ℝ in 0..1, centralShift n A t*continuumPolynomial n gate t) = sharpSum n gate A := by
  let Q := centralShift n A
  let S := rightItems n gate
  let B := cutoffU n
  let H := cutoffH n
  let E (c : Σ _ : ℕ, ℕ) := arc n H c
  let F (c i : Σ _ : ℕ, ℕ) (x : ℝ) := Q x*localContinuum n i (x-(c.2 : ℝ)/c.1)
  let P (c : Σ _ : ℕ, ℕ) (x : ℝ) :=
    (E c).indicator (fun t => Q t*∑ i ∈ S with c.1 ∣ itemStep i,
      itemWeight i*localContinuum n i (t-(c.2 : ℝ)/c.1)) x
  have hQ : Continuous Q := by unfold Q centralShift phase; fun_prop
  have hF (c i : Σ _ : ℕ, ℕ) : Continuous (F c i) :=
    hQ.mul ((continuous_continuum ..).comp (continuous_id.sub continuous_const))
  have he (c : Σ _ : ℕ, ℕ) : P c = fun t =>
      ∑ i ∈ S with c.1 ∣ itemStep i, itemWeight i*(E c).indicator (F c i) t := by
    funext t
    unfold P
    by_cases ht : t ∈ E c
    · simp only [Set.indicator_of_mem ht,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold F
      ring
    · simp [ht]
  have hi (c i : Σ _ : ℕ, ℕ) :
      IntervalIntegrable (fun t => itemWeight i*(E c).indicator (F c i) t) volume 0 1 :=
    (indicator_intervalIntegrable (hF c i) (arc_measurable n H c)).const_mul _
  have hP (c : Σ _ : ℕ, ℕ) : IntervalIntegrable (P c) volume 0 1 := by
    rw [he]
    have heq : (fun t => ∑ i ∈ S with c.1 ∣ itemStep i, itemWeight i*(E c).indicator (F c i) t) =
        ∑ i ∈ S with c.1 ∣ itemStep i, (fun t => itemWeight i*(E c).indicator (F c i) t) := by
      funext t
      rw [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum (S.filter (fun i => c.1 ∣ itemStep i)) (fun i _ => hi c i)
  unfold continuumPolynomial
  rw [weighted_arcPolynomial_eq]
  change (∫ t : ℝ in 0..1, ∑ c ∈ B13MiddleMajorArcs.centers B, P c t) = _
  rw [intervalIntegral.integral_finsetSum (fun c _ => hP c)]
  unfold B13MiddleMajorArcs.centers
  rw [sum_sigma]
  unfold sharpSum
  refine sum_congr rfl fun q hq => ?_
  simp_rw [he,intervalIntegral.integral_finsetSum (fun i _ => hi _ i),intervalIntegral.integral_const_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,← mul_sum]
  congr 1
  exact sum_shifted_periodic_arcs hn hH (mem_Icc.mp hq).1 Q (localContinuum n i) hQ
    (periodic_centralShift n A) (continuous_continuum ..)

end B13ContinuumArcBridge
end

section
open Finset MeasureTheory Filter Topology
open B13BilateralVaughanReductionProof DyadicMixedB4Scale DyadicMixedB4EnergyTail
open DyadicMixedB4PairIntegral DyadicMixedB4FinalGrowth DyadicMixedB4TailScale DyadicMixedB4LowBand
open B13MiddleCentralSupport B13MiddleLongExactSplit B13MiddleMajorArcs B13ResonantGaussianAggregate
open scoped Classical

namespace B13GaussianScale

set_option maxHeartbeats 13000000 in
theorem floor_double {x : ℝ} (hx : 1 ≤ x) : x ≤ 2*(⌊x⌋₊ : ℝ) := by
  have h : (1 : ℝ) ≤ (⌊x⌋₊ : ℕ) := by exact_mod_cast Nat.le_floor hx
  linarith only [Nat.lt_floor_add_one x,h]

set_option maxHeartbeats 13000000 in
theorem real_cutoffH_lower (n : ℕ) (hn : 0 < n) :
    (n : ℝ)^(1/3 : ℝ) ≤ cutoffH n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : (n : ℝ)^(1/3 : ℝ) ≤ 2*(cutoffB n : ℝ) :=
    floor_double (Real.one_le_rpow hn1 (by norm_num))
  have hlog : (1 : ℝ) ≤ Nat.log 2 (n+2) := by exact_mod_cast Nat.log_pos (by norm_num : 1 < 2) (by omega : 2 ≤ n+2)
  refine hB.trans ?_
  delta cutoffH
  push_cast
  calc
    _ ≤ 256*(cutoffB n : ℝ)*1^2 := by norm_num; gcongr; norm_num
    _ ≤ _ := by gcongr

set_option maxHeartbeats 13000000 in
theorem inv_arcWidth_le (n q : ℕ) (hn : 0 < n) (hq : q ∈ Icc 1 (cutoffU n)) :
    (arcWidth n (cutoffH n) q)⁻¹ ≤ (n : ℝ)^(3/4 : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (cutoffU n : ℝ) ≤ (n : ℝ)^(1/16 : ℝ) := Nat.floor_le (by positivity)
  have hqU : (q : ℝ) ≤ (n : ℝ)^(1/16 : ℝ) :=
    (by exact_mod_cast (mem_Icc.mp hq).2 : (q : ℝ) ≤ cutoffU n).trans hU
  have hHlo := real_cutoffH_lower n hn
  unfold arcWidth
  rw [inv_div]
  calc
    _ ≤ ((n : ℝ)^(1/16 : ℝ)*n)/(n : ℝ)^(1/3 : ℝ) :=
      div_le_div₀ (by positivity) (by gcongr) (by positivity) hHlo
    _ = (n : ℝ)^(35/48 : ℝ) := by
      calc
        _ = ((n : ℝ)^(1/16 : ℝ)*(n : ℝ)^(1 : ℝ))/(n : ℝ)^(1/3 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hnR, ← Real.rpow_sub hnR]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

set_option maxHeartbeats 13000000 in
private theorem coefficient_mass_le (n : ℕ) (A : ℕ → ℂ) (hn : 0 < n) :
    (∑ m ∈ centralIndices n, ‖A m‖) ≤
      2*Real.sqrt n*Real.sqrt (∑ m ∈ centralIndices n, ‖A m‖^2) := by
  have hsubset : centralIndices n ⊆ range (n+1) := by
    intro m hm
    have hm' := (mem_Ioo.mp hm).2
    exact mem_range.mpr (by omega)
  have hc : ((centralIndices n).card : ℝ) ≤ 4*(n : ℝ) := by
    have h := (card_le_card hsubset).trans_eq (card_range _)
    have h' : (centralIndices n).card ≤ 4*n := by omega
    exact_mod_cast h'
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ ((centralIndices n).card : ℝ)*∑ m ∈ centralIndices n, ‖A m‖^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (4*(n : ℝ))*∑ m ∈ centralIndices n, ‖A m‖^2 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)),
        Real.sq_sqrt (by positivity : 0 ≤ ∑ m ∈ centralIndices n, ‖A m‖^2)]
      ring

set_option maxHeartbeats 13000000 in
theorem perDenominator_power (n q : ℕ) (A : ℕ → ℂ) (hn : 0 < n) (hq : q ∈ Icc 1 (cutoffU n))
    (hw : 16*cutoffH n*middleStepBound n ≤ n) :
    perDenominator n q A ≤
      10*(n : ℝ)^(3/8 : ℝ)*Real.sqrt (∑ m ∈ centralIndices n, ‖A m‖^2) := by
  let T := arcWidth n (cutoffH n) q
  let E := ∑ m ∈ centralIndices n, ‖A m‖^2
  let M := ∑ m ∈ centralIndices n, ‖A m‖
  have hE : 0 ≤ E := by unfold E; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1 : 0 < q := (mem_Icc.mp hq).1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hHlo := real_cutoffH_lower n hn
  have hH : 0 < (cutoffH n : ℝ) := (Real.rpow_pos_of_pos hnR _).trans_le hHlo
  have hT : 0 < T := by unfold T arcWidth; positivity
  have hinv : T⁻¹ ≤ (n : ℝ)^(3/4 : ℝ) := inv_arcWidth_le n q hn hq
  have hrad : Real.sqrt n*T ≤ 1 := by
    have hU1 : 1 ≤ cutoffU n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
    have hV : (rootCut n : ℝ) ≤ middleStepBound n := by
      exact_mod_cast (show rootCut n ≤ middleStepBound n by
        unfold middleStepBound
        simpa only [one_mul] using Nat.mul_le_mul_right (rootCut n) hU1)
    have hs : Real.sqrt n ≤ 2*(middleStepBound n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact (floor_double (Real.one_le_rpow hn1 (by norm_num))).trans
        (mul_le_mul_of_nonneg_left hV (by norm_num))
    have hwR : 16*(cutoffH n : ℝ)*middleStepBound n ≤ n := by exact_mod_cast hw
    have hN : Real.sqrt n*(cutoffH n : ℝ) ≤ n := by
      calc
        _ ≤ (2*(middleStepBound n : ℝ))*(cutoffH n : ℝ) := by gcongr
        _ ≤ 16*(cutoffH n : ℝ)*middleStepBound n := by
          nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (middleStepBound n)) hH.le]
        _ ≤ n := hwR
    unfold T arcWidth
    rw [← mul_div_assoc]
    apply (div_le_one (by positivity)).mpr
    exact hN.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hqR hnR.le)
  have hπ : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hp1 : Real.sqrt (4*Real.sqrt (Real.pi*(T⁻¹)^2)) ≤ 4*(n : ℝ)^(3/8 : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq (inv_nonneg.mpr hT.le)]
    have hpiS : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [Real.pi_lt_four]⟩
    have hinner : 4*(Real.sqrt Real.pi*T⁻¹) ≤ 16*(n : ℝ)^(3/4 : ℝ) := by
      calc
        _ ≤ 4*(2*(n : ℝ)^(3/4 : ℝ)) := by gcongr
        _ ≤ _ := by nlinarith only [Real.rpow_nonneg hnR.le (3/4 : ℝ)]
    apply (Real.sqrt_le_sqrt hinner).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hnR.le]
    norm_num
  have hp2 : Real.sqrt (Real.pi/(Real.pi*(T⁻¹)^2)) = T := by
    rw [show Real.pi/(Real.pi*(T⁻¹)^2) = T^2 by field_simp [Real.pi_pos.ne',hT.ne']]
    exact Real.sqrt_sq hT.le
  have hleft : Real.sqrt (2*E)/Real.pi ≤ 2*Real.sqrt E := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt (2 : ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
    exact (div_le_self (by positivity) hπ).trans (by gcongr)
  have htail : (M/Real.pi)*T ≤ 2*Real.sqrt E := by
    calc
      _ ≤ M*T := mul_le_mul_of_nonneg_right (div_le_self hM hπ) hT.le
      _ ≤ (2*Real.sqrt n*Real.sqrt E)*T :=
        mul_le_mul_of_nonneg_right (coefficient_mass_le n A hn) hT.le
      _ = (2*Real.sqrt E)*(Real.sqrt n*T) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ 2*Real.sqrt E)
  change Real.sqrt (2*E)/Real.pi*Real.sqrt (4*Real.sqrt (Real.pi*(T⁻¹)^2)) +
    M/Real.pi*Real.sqrt (Real.pi/(Real.pi*(T⁻¹)^2)) ≤ _
  rw [hp2]
  have hpow : 1 ≤ (n : ℝ)^(3/8 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  calc
    _ ≤ (2*Real.sqrt E)*(4*(n : ℝ)^(3/8 : ℝ))+2*Real.sqrt E := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg E)]

set_option maxHeartbeats 13000000 in
theorem totalCutoffError_power (gate : ℕ → ℕ → Prop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖totalCutoffError n (gate n) (lowCoefficients n)‖ ≤ C*(n : ℝ)^(31/32 : ℝ) := by
  obtain ⟨D,hD,hdiv⟩ := divisor_envelope
  have hD0 := (show (0 : ℝ) ≤ 1 by norm_num).trans hD
  let C := 20*D^2
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_middle_width,eventually_log_budget_le] with n hn hwidth hlog
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hH : 0 < cutoffH n := by
    exact_mod_cast (Real.rpow_pos_of_pos hnR (1/3 : ℝ)).trans_le (real_cutoffH_lower n hn0)
  have hU : 1 ≤ cutoffU n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hr : 1 ≤ rootCut n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hV : 1 ≤ middleStepBound n := Nat.mul_pos hU hr
  have hHn : cutoffH n ≤ n := by
    have hh : cutoffH n ≤ 16*cutoffH n := by omega
    exact (hh.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (16*cutoffH n) hV)).trans hwidth
  have hVn : (middleStepBound n : ℝ) ≤ n :=
    (middleStepBound_le_power n hn0).trans (Real.rpow_le_self_of_one_le hn1 (by norm_num))
  have hlogV : 1+Real.log (middleStepBound n) ≤ logBudget n := by
    have hlogn := Real.log_le_log (by exact_mod_cast hV : (0 : ℝ) < middleStepBound n)
      (hVn.trans (by linarith : (n : ℝ) ≤ (n : ℝ)+2))
    unfold logBudget
    linarith only [hlogn]
  have hlog0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  let A := lowCoefficients n
  let X := (n : ℝ)^(1/1024 : ℝ)
  let E := Real.sqrt (∑ m ∈ centralIndices n, ‖A m‖^2)
  have hsum : (∑ q ∈ Icc 1 (cutoffU n), perDenominator n q A) ≤
      (cutoffU n : ℝ)*(10*(n : ℝ)^(3/8 : ℝ)*E) := by
    calc
      _ ≤ ∑ _q ∈ Icc 1 (cutoffU n), 10*(n : ℝ)^(3/8 : ℝ)*E :=
        sum_le_sum fun q hq => perDenominator_power n q A hn0 hq hwidth
      _ = _ := by simp [sum_const,Nat.card_Icc,nsmul_eq_mul]
  have hUbound : (cutoffU n : ℝ) ≤ (n : ℝ)^(1/16 : ℝ) := Nat.floor_le (by positivity)
  have hEnergy : E ≤ 2*(n : ℝ)^(1/2 : ℝ)*D^2*X^3 :=
    root_energy_le n D hn0 hD0 hlog (hdiv n)
  refine (norm_totalCutoffError_le n (gate n) A hn0 hH hHn).trans ?_
  calc
    _ ≤ X^2*((n : ℝ)^(1/16 : ℝ)*(10*(n : ℝ)^(3/8 : ℝ)*
        (2*(n : ℝ)^(1/2 : ℝ)*D^2*X^3))) := by
      have hz : logBudget n*(1+Real.log (middleStepBound n)) ≤ X^2 := by
        rw [pow_two]
        exact (mul_le_mul_of_nonneg_left hlogV hlog0).trans (by gcongr)
      refine mul_le_mul hz (hsum.trans (by gcongr)) ?_ (by positivity)
      exact sum_nonneg fun q _ => by unfold perDenominator; positivity
    _ = C*(n : ℝ)^(15/16+5/1024 : ℝ) := by
      have hpow (p q : ℝ) : (n : ℝ)^p*(n : ℝ)^q = (n : ℝ)^(p+q) := (Real.rpow_add hnR p q).symm
      have hX : X^5 = (n : ℝ)^(5/1024 : ℝ) := by
        unfold X
        rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
        norm_num
      calc
        _ = C*(((n : ℝ)^(1/16 : ℝ)*(n : ℝ)^(3/8 : ℝ))*(n : ℝ)^(1/2 : ℝ))*X^5 := by unfold C; ring
        _ = _ := by rw [hpow,hpow,hX,mul_assoc,hpow]; norm_num
    _ ≤ C*(n : ℝ)^(31/32 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by unfold C; positivity)

end B13GaussianScale
end

section
open Finset Filter Topology
open B13BilateralVaughanReductionProof DyadicMixedB4Scale DyadicMixedB4EnergyTail
open DyadicMixedB4PairIntegral DyadicMixedB4FinalGrowth DyadicMixedB4TailScale DyadicMixedB4LowBand
open B13MiddleCentralSupport B13GaussianScale B13GaussianResponseAggregate B13MiddleQuadratureScale
open scoped Classical

namespace B13GaussianResponseScale

noncomputable def edgeWidth (n : ℕ) : ℕ := ⌊(n : ℝ)^(7/8 : ℝ)⌋₊

set_option maxHeartbeats 13000000 in
theorem eventually_edgeWidth : ∀ᶠ n : ℕ in atTop, 2*middleStepBound n ≤ edgeWidth n := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ)^(5/16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5/16)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hp.eventually_ge_atTop (4 : ℝ)] with n hn h4
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : (n : ℝ)^(7/8 : ℝ) ≤ 2*(edgeWidth n : ℝ) :=
    floor_double (Real.one_le_rpow hn1 (by norm_num))
  have hmul : (n : ℝ)^(9/16 : ℝ)*(n : ℝ)^(5/16 : ℝ) = (n : ℝ)^(7/8 : ℝ) := by
    rw [← Real.rpow_add hnR]; norm_num
  have h : 4*(middleStepBound n : ℝ) ≤ 2*(edgeWidth n : ℝ) := by
    calc
      _ ≤ (n : ℝ)^(9/16 : ℝ)*4 := by
        linarith only [middleStepBound_le_power n hn]
      _ ≤ _ := (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (hmul.le.trans hfloor)
  have he : 2*(middleStepBound n : ℝ) ≤ (edgeWidth n : ℝ) := by linarith only [h]
  exact_mod_cast he

set_option maxHeartbeats 13000000 in
theorem totalEndpointError_power (gate : ℕ → ℕ → Prop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖totalEndpointError n (gate n) (lowCoefficients n)‖ ≤ C*(n : ℝ)^(31/32 : ℝ) := by
  obtain ⟨D,hD,hdiv⟩ := divisor_envelope
  let C := 18*D^2
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_trim_ordered,eventually_edgeWidth,
    eventually_log_budget_le] with n hn ht he hlog
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hH : 0 < cutoffH n := by
    exact_mod_cast (Real.rpow_pos_of_pos hnR (1/3 : ℝ)).trans_le (real_cutoffH_lower n hn0)
  let X := (n : ℝ)^(1/1024 : ℝ)
  let L := edgeWidth n
  let R := (n : ℝ)^(3/4 : ℝ)
  let W := D^2*X^3
  have hL : 0 < L := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hLhi : (L : ℝ) ≤ (n : ℝ)^(7/8 : ℝ) := Nat.floor_le (by positivity)
  have hLlo : (n : ℝ)^(7/8 : ℝ) ≤ 2*(L : ℝ) := floor_double (Real.one_le_rpow hn1 (by norm_num))
  have hA (m : ℕ) (hm : m ∈ centralIndices n) : ‖lowCoefficients n m‖ ≤ W := by
    have hm' : m ≤ n := by have hh := (mem_Ioo.mp hm).2; omega
    unfold lowCoefficients
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine (abs_lowBandCoefficient_le (cutoffU n) (lowCut n) m n hm' hn0).trans ?_
    calc
      _ ≤ (D*X)^2*X := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv n m hm') 2)
        ((log_le_logBudget hn0 le_rfl).trans hlog) (Real.log_nonneg hn1) (sq_nonneg _)
      _ = _ := by unfold W; ring
  have hU1 : 1 ≤ cutoffU n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hr : 1 ≤ rootCut n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hV : 1 ≤ middleStepBound n := Nat.mul_pos hU1 hr
  have hVn : (middleStepBound n : ℝ) ≤ n :=
    (middleStepBound_le_power n hn0).trans (Real.rpow_le_self_of_one_le hn1 (by norm_num))
  have hlogV : 1+Real.log (middleStepBound n) ≤ logBudget n := by
    have hlogn := Real.log_le_log (by exact_mod_cast hV : (0 : ℝ) < middleStepBound n)
      (hVn.trans (by linarith : (n : ℝ) ≤ (n : ℝ)+2))
    unfold logBudget
    linarith only [hlogn]
  have hlog0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hlogs : logBudget n*(1+Real.log (middleStepBound n)) ≤ X^2 := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left hlogV hlog0).trans (by gcongr)
  have hsmall : 4*R/(L : ℝ) ≤ 8*(n : ℝ)^(-(1/8) : ℝ) := by
    calc
      _ = 8*R/(2*(L : ℝ)) := by ring
      _ ≤ 8*R/(n : ℝ)^(7/8 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hLlo
      _ = _ := by rw [mul_div_assoc]; unfold R; rw [← Real.rpow_sub hnR]; norm_num
  have hcost : 2*(L : ℝ)+((n : ℝ)+1)*(4*R/L) ≤ 18*(n : ℝ)^(7/8 : ℝ) := by
    calc
      _ ≤ 2*(n : ℝ)^(7/8 : ℝ)+(2*(n : ℝ))*(8*(n : ℝ)^(-(1/8) : ℝ)) := by
        gcongr
        linarith only [hn1]
      _ = _ := by
        have hpow : (n : ℝ)*(n : ℝ)^(-(1/8) : ℝ) = (n : ℝ)^(7/8 : ℝ) := by
          calc
            _ = (n : ℝ)^(1 : ℝ)*(n : ℝ)^(-(1/8) : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hnR]; norm_num
        calc
          _ = 2*(n : ℝ)^(7/8 : ℝ)+16*((n : ℝ)*(n : ℝ)^(-(1/8) : ℝ)) := by ring
          _ = _ := by rw [hpow]; ring
  have hU : (cutoffU n : ℝ) ≤ (n : ℝ)^(1/16 : ℝ) := Nat.floor_le (by positivity)
  refine (norm_totalEndpointError_le n L (gate n) (lowCoefficients n) hn0 hH ht hL he
    (by unfold W; positivity) (by positivity) hA (fun q hq => inv_arcWidth_le n q hn0 hq)).trans ?_
  calc
    _ ≤ (n : ℝ)^(1/16 : ℝ)*X^2*(W*(18*(n : ℝ)^(7/8 : ℝ))) := by
      have hW0 : 0 ≤ W := by unfold W; positivity
      have hR0 : 0 ≤ R := by unfold R; positivity
      gcongr
    _ = C*(n : ℝ)^(15/16+5/1024 : ℝ) := by
      have hpow (p q : ℝ) : (n : ℝ)^p*(n : ℝ)^q = (n : ℝ)^(p+q) := (Real.rpow_add hnR p q).symm
      have hX : X^5 = (n : ℝ)^(5/1024 : ℝ) := by
        unfold X
        rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
        norm_num
      calc
        _ = C*((n : ℝ)^(1/16 : ℝ)*(n : ℝ)^(7/8 : ℝ))*X^5 := by unfold C W; ring
        _ = _ := by rw [hpow,hX,mul_assoc,hpow]; norm_num
    _ ≤ C*(n : ℝ)^(31/32 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by unfold C; positivity)

end B13GaussianResponseScale
end

section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

def longNonresonantTerm : Prop :=
  let I := Σ _ : ℕ, ℕ
  let p := fun (x : ℝ) => (Real.fourierChar x : ℂ)
  let wave := fun (v l r : ℕ) (t : ℝ) => ∑ j ∈ Ioc l r, p ((↑(v*j) : ℝ)*t)
  ∀ (S : Finset I) (v l r : I → ℕ) (w : I → ℂ) (n B H V : ℕ) (W : ℝ) (f : ℝ → ℂ),
    0 < n → 0 < B → 0 ≤ W → 2*H*B < n → 2*H*V ≤ n →
    (∀ i ∈ S, 0 < v i ∧ v i ≤ V) →
    (∀ k ∈ Icc 1 V, ∑ i ∈ S with v i = k, ‖w i‖ ≤ W) → Continuous f →
    ‖∫ t : ℝ in 0..1, f t * ∑ q ∈ Icc 1 B, ∑ a ∈ Icc 0 q with a.Coprime q,
      ({x : ℝ | |x-(a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)} : Set ℝ).indicator
        (fun x => ∑ i ∈ S with ¬q ∣ v i, w i*wave (v i) (l i) (r i) x) t‖ ≤
      2*W*((V : ℝ)+B)*(1+Real.log B)*Real.sqrt (4*(H : ℝ)*B/n)*
        Real.sqrt (∫ t : ℝ in 0..1, ‖f t‖^2)

def longResonantTerm : Prop :=
  let F := fun (n : ℕ) (s : ℝ) => ⌊(n : ℝ)^s⌋₊
  let W := fun n => F n (63/64)
  let H := fun (n : ℕ) => (256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ)
  let p := fun (x : ℝ) => (Real.fourierChar x : ℂ)
  let A := fun n m => ∑ c ∈ m.divisors with F n (1/16) < c ∧ c ≤ F n (1/4) ∧ F n (1/16) < m/c,
    (∑ s ∈ c.divisors with F n (1/16) < s, (μ s : ℂ))*(vonMangoldt (m/c) : ℂ)
  let R := fun n d => {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ∣ d ∧ a ≤ q ∧ a.Coprime q ∧
    |x-(a : ℝ)/q| ≤ (H n : ℝ)/((q : ℝ)*n)}
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    |(∫ t : ℝ in 0..1, (∑ m ∈ Ioo (W n) (n-W n), A n m * p (((m : ℝ)-n)*t)) *
      ∑ b ∈ Ioc (F n (111/256)) (F n (1/2)) with b.Prime ∧ ¬b ∣ n,
      ∑ d ∈ Icc 1 (F n (1/16)) with F n (1/16)*F n (111/256) < d*b,
        -(μ d : ℂ)*(vonMangoldt b : ℂ)*(R n d)ᶜ.indicator (fun x =>
          ∑ j ∈ Ioc (W n/(d*b)) ((n-W n-1)/(d*b)), p ((↑(d*b*j) : ℝ)*x)) t).re| ≤ ε*n
end

section
open Finset MeasureTheory Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
open DyadicMixedB4Scale DyadicMixedB4ArcDecomposition DyadicMixedB4PairIntegral DyadicMixedB4LowBand
open DyadicMixedB4EnergyTail DyadicMixedB4ArcCenters
open B13MiddleCentralSupport B13MiddleMajorArcs B13MiddleLongExactSplit
open scoped ArithmeticFunction.Moebius

namespace B13LongCutBridge

noncomputable section
open scoped Classical

set_option maxHeartbeats 13000000 in
theorem prove_nonresonant_child : longNonresonantTerm := by
  dsimp only [longNonresonantTerm]
  intro S v l r w n B H V W f hn hB hW hwidth hstepWidth hstep hw hf
  have h := B13MiddleNonresonantIntegral.norm_nonresonant_integral_le S v l r w hn hB
    hW hwidth hstepWidth hstep hw f hf
  have hnum (q : ℕ) : numSet q = (Icc 0 q).filter (fun a => a.Coprime q) := by
    ext x
    simp [numSet]
  simpa only [B13MiddleNonresonantIntegral.polynomial,B13MiddleMajorArcs.centers,sum_sigma,hnum,arc,
    Real.fourierChar_apply,wave,phase] using h

def resonantSet (n d : ℕ) : Set ℝ := {x | ∃ q a : ℕ, 1 ≤ q ∧ q ∣ d ∧ a ≤ q ∧ a.Coprime q ∧
  |x-(a : ℝ)/q| ≤ (cutoffH n : ℝ)/((q : ℝ)*n)}

def residualPolynomial (n : ℕ) (gate : ℕ → Prop) (t : ℝ) : ℂ :=
  ∑ i ∈ rightItems n gate, itemWeight i*(resonantSet n i.2)ᶜ.indicator
    (wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i)) t

set_option maxHeartbeats 13000000 in
private theorem denominators_le {n : ℕ} (hn : 0 < n) : cutoffU n ≤ cutoffB n := by
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))

set_option maxHeartbeats 13000000 in
private theorem resonantSet_subset_wide (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hU : d ≤ cutoffU n) :
    resonantSet n d ⊆ wide n (cutoffB n) (cutoffH n) := by
  intro t ht
  obtain ⟨q,a,hq,hdvd,ha,hcp,hβ⟩ := ht
  exact ⟨q,a,hq,(Nat.le_of_dvd hd hdvd).trans (hU.trans (denominators_le hn)),ha,hcp,hβ⟩

set_option maxHeartbeats 13000000 in
private theorem resonance_on_arc {n : ℕ} {gate : ℕ → Prop} (hn : 0 < n)
    (hwidth : 2*cutoffH n*cutoffB n < n) {i c : Σ _ : ℕ, ℕ}
    (hi : i ∈ rightItems n gate) (hc : c ∈ B13MiddleMajorArcs.centers (cutoffB n))
    {t : ℝ} (ht : t ∈ arc n (cutoffH n) c) :
    t ∈ resonantSet n i.2 ↔ c.1 ∣ itemStep i := by
  obtain ⟨hb,hd⟩ := mem_sigma.mp hi
  have hd' := mem_Icc.mp (mem_filter.mp hd).1
  have hbp := (mem_filter.mp hb).2.1
  have hb' := mem_Ioc.mp (mem_filter.mp hb).1
  have hdenom := middle_resonant_denominators hn hb'.1 hbp hd'.1 hd'.2
  constructor
  · rintro ⟨q,a,hq,hdiv,ha,hcp,hβ⟩
    let ca : Sigma (fun _ : ℕ => ℕ) := ⟨q,a⟩
    have hqB := (Nat.le_of_dvd hd'.1 hdiv).trans (hd'.2.trans (denominators_le hn))
    have hca : ca ∈ B13MiddleMajorArcs.centers (cutoffB n) :=
      mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,hqB⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),hcp⟩⟩
    have he : ca = c := by
      by_contra hne
      exact Set.disjoint_left.mp (arcs_disjoint hn hwidth hca hc hne) hβ ht
    have he' : q = c.1 := congrArg Sigma.fst he
    have hh : c.1 ∣ i.2 := he' ▸ hdiv
    exact hh.trans (dvd_mul_right _ _)
  · intro hcdiv
    obtain ⟨hc₀,hca⟩ := mem_sigma.mp hc
    have hq := mem_Icc.mp hc₀
    obtain ⟨ha,hcp⟩ := mem_filter.mp hca
    have hmem : c.1 ∈ i.2.divisors := by
      rw [← hdenom]
      exact mem_filter.mpr ⟨hc₀,hcdiv⟩
    exact ⟨c.1,c.2,hq.1,Nat.dvd_of_mem_divisors hmem,
      Nat.le_of_lt_succ (mem_range.mp ha),hcp,ht⟩

set_option maxHeartbeats 13000000 in
theorem residual_polynomial_split (n : ℕ) (gate : ℕ → Prop) (hn : 0 < n)
    (hwidth : 2*cutoffH n*cutoffB n < n) (t : ℝ) :
    residualPolynomial n gate t =
      (wide n (cutoffB n) (cutoffH n))ᶜ.indicator (continuumInput n gate) t+
        nonresonantPolynomial n gate t := by
  let B := cutoffB n
  let H := cutoffH n
  let S := rightItems n gate
  let wv (i : Sigma (fun _ : ℕ => ℕ)) := wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i)
  let K (c : Sigma (fun _ : ℕ => ℕ)) (x : ℝ) :=
    ∑ i ∈ S.filter (fun i => ¬c.1 ∣ itemStep i), itemWeight i*wv i x
  have hnr : nonresonantPolynomial n gate t =
      ∑ c ∈ B13MiddleMajorArcs.centers B, (arc n H c).indicator (K c) t := rfl
  rw [hnr]
  by_cases ht : t ∈ wide n B H
  · have hh := ht
    rw [wide_eq_arcs] at hh
    obtain ⟨c,hc,hct⟩ := by simpa only [Set.mem_iUnion] using hh
    have hsum : (∑ a ∈ B13MiddleMajorArcs.centers B, (arc n H a).indicator (K a) t) = K c t := by
      rw [sum_eq_single_of_mem c hc,Set.indicator_of_mem hct]
      intro a ha hne
      refine Set.indicator_of_notMem ?_ _
      intro hat
      exact Set.disjoint_left.mp (arcs_disjoint hn hwidth ha hc hne) hat hct
    have ht' : t ∉ (wide n B H)ᶜ := not_not_intro ht
    rw [hsum,Set.indicator_of_notMem ht',zero_add]
    unfold residualPolynomial K
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    have hiff := resonance_on_arc hn hwidth hi hc hct
    by_cases hv : c.1 ∣ itemStep i
    · have hnot : t ∉ (resonantSet n i.2)ᶜ := by exact not_not_intro (hiff.mpr hv)
      simp [Set.indicator_of_notMem hnot,hv]
    · have hin : t ∈ (resonantSet n i.2)ᶜ := fun h => hv (hiff.mp h)
      simp [Set.indicator_of_mem hin,hv,wv]
  · have hsum : (∑ a ∈ B13MiddleMajorArcs.centers B, (arc n H a).indicator (K a) t) = 0 := by
      refine sum_eq_zero fun c hc => Set.indicator_of_notMem ?_ _
      intro hct
      apply ht
      rw [wide_eq_arcs]
      exact Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨hc,hct⟩⟩
    have ht' : t ∈ (wide n B H)ᶜ := ht
    rw [hsum,Set.indicator_of_mem ht',add_zero]
    unfold residualPolynomial continuumInput
    refine sum_congr rfl fun i hi => ?_
    have hd := mem_Icc.mp (mem_filter.mp (mem_sigma.mp hi).2).1
    have hh := resonantSet_subset_wide n i.2 hn hd.1 hd.2
    have hin : t ∈ (resonantSet n i.2)ᶜ := fun h => ht (hh h)
    rw [Set.indicator_of_mem hin]

def longGate (n v : ℕ) : Prop := ¬v ≤ maximumStep n

set_option maxHeartbeats 13000000 in
theorem residual_bound_of_child (h : longResonantTerm) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      |(∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*
        residualPolynomial n (longGate n) t).re| ≤ ε*n := by
  unfold longResonantTerm at h
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun n hn he => ?_⟩
  have raw := hN n hn he
  have hA (m : ℕ) (t : ℝ) :
      lowCoefficients n m*phase ((m : ℝ)*t)*phase (-(n : ℝ)*t) =
        (∑ c ∈ m.divisors with cutoffU n < c ∧ c ≤ lowCut n ∧ cutoffU n < m/c,
          (∑ s ∈ c.divisors with cutoffU n < s, (μ s : ℂ))*(vonMangoldt (m/c) : ℂ))*
          (Real.fourierChar (((m : ℝ)-n)*t) : ℂ) := by
    rw [mul_assoc,← phase_add]
    have heq : (m : ℝ)*t + -(n : ℝ)*t = ((m : ℝ)-n)*t := by ring
    rw [heq]
    unfold lowCoefficients lowBandCoefficient lowMoebiusWeight
    push_cast
    rfl
  have hshift (t : ℝ) : centralShift n (lowCoefficients n) t =
      ∑ m ∈ centralIndices n,
        (∑ c ∈ m.divisors with cutoffU n < c ∧ c ≤ lowCut n ∧ cutoffU n < m/c,
          (∑ s ∈ c.divisors with cutoffU n < s, (μ s : ℂ))*(vonMangoldt (m/c) : ℂ))*
          (Real.fourierChar (((m : ℝ)-n)*t) : ℂ) := by
    unfold centralShift
    rw [sum_mul]
    exact sum_congr rfl fun m _ => hA m t
  simp_rw [hshift]
  have hwave (v l r : ℕ) : wave v l r =
      fun x => ∑ j ∈ Ioc l r, Complex.exp ((↑((2 : ℝ)*Real.pi*((↑(v*j) : ℝ)*x)) : ℂ)*Complex.I) := rfl
  simp only [centralIndices,trim,rootCut,residualPolynomial,rightItems,selectedPrimes,itemWeight,
    itemStep,longGate,resonantSet,hwave,
    Real.fourierChar_apply,sum_sigma,not_le] at raw ⊢
  delta cutoffH maximumStep lowCut cofactorCap cutoffU cutoffB
  convert raw using 4

set_option maxHeartbeats 13000000 in
private theorem nonres_integrable (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) :
    IntervalIntegrable (fun t => centralShift n A t*nonresonantPolynomial n gate t) volume 0 1 := by
  unfold nonresonantPolynomial B13MiddleNonresonantIntegral.polynomial
  have h : (fun t => centralShift n A t *
      ∑ i ∈ B13MiddleMajorArcs.centers (cutoffB n), (arc n (cutoffH n) i).indicator (fun x =>
        ∑ j ∈ (rightItems n gate).filter (fun j => ¬i.1 ∣ itemStep j),
        itemWeight j*wave (itemStep j) (trim n/itemStep j) ((n-trim n-1)/itemStep j) x) t) =
      ∑ i ∈ B13MiddleMajorArcs.centers (cutoffB n), (arc n (cutoffH n) i).indicator (fun x =>
        centralShift n A x * ∑ j ∈ (rightItems n gate).filter (fun j => ¬i.1 ∣ itemStep j),
        itemWeight j*wave (itemStep j) (trim n/itemStep j) ((n-trim n-1)/itemStep j) x) := by
    funext t
    simp only [Finset.sum_apply,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases ht : t ∈ arc n (cutoffH n) i
    · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,mul_sum]
    · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,mul_zero]
  rw [h]
  exact IntervalIntegrable.sum _ fun i _ => indicator_intervalIntegrable
    (by unfold centralShift wave phase; fun_prop) (arc_measurable n (cutoffH n) i)

set_option maxHeartbeats 13000000 in
theorem residual_integral_split (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n)
    (hwidth : 2*cutoffH n*cutoffB n < n) :
    (∫ t : ℝ in 0..1, centralShift n A t*residualPolynomial n gate t) = frozenMinor n gate A +
      ∫ t : ℝ in 0..1, centralShift n A t*nonresonantPolynomial n gate t := by
  let f (t : ℝ) := centralShift n A t*continuumInput n gate t
  let g (t : ℝ) := centralShift n A t*nonresonantPolynomial n gate t
  let D := (wide n (cutoffB n) (cutoffH n))ᶜ
  have heq : (fun t => centralShift n A t*residualPolynomial n gate t) = fun t => D.indicator f t+g t := by
    funext t
    rw [residual_polynomial_split n gate hn hwidth,mul_add]
    by_cases ht : t ∈ D <;> simp [ht,f,g,D]
  have hI : (∫ t in (0 : ℝ)..1, D.indicator f t) = frozenMinor n gate A := by
    unfold frozenMinor
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ (wide n (cutoffB n) (cutoffH n))ᶜ
    · rw [Set.indicator_of_mem (show t ∈ D from ht),Set.indicator_of_mem ht]
      unfold f continuumInput centralShift
      rw [← central_right_polynomial_eq_waves n gate hn]
      ring
    · rw [Set.indicator_of_notMem (show t ∉ D from ht),Set.indicator_of_notMem ht]
  have hf : IntervalIntegrable (D.indicator f) volume 0 1 :=
    indicator_intervalIntegrable (by unfold f centralShift continuumInput wave phase; fun_prop)
      (wide_measurable ..).compl
  have hg : IntervalIntegrable g volume 0 1 := nonres_integrable n gate A
  rw [heq,intervalIntegral.integral_add hf hg,hI]

set_option maxHeartbeats 13000000 in
theorem frozen_estimate_from_child (h : longNonresonantTerm) : FrozenNonresBound := by
  unfold FrozenNonresBound
  intro n gate A hn hw hstepWidth
  have hnum (q : ℕ) : numSet q = (Icc 0 q).filter (fun a => a.Coprime q) := by
    ext x
    simp [numSet]
  have hf : Continuous (centralShift n A) := by unfold centralShift phase; fun_prop
  have hraw := h (rightItems n gate) itemStep (fun i => trim n/itemStep i)
    (fun i => (n-trim n-1)/itemStep i) itemWeight n (cutoffB n) (cutoffH n) (middleStepBound n)
    (logBudget n) (centralShift n A) hn (cuts_ordered n hn).1 (zero_le_one.trans (one_le_logBudget n))
    hw hstepWidth (fun _ hi => itemStep_bounds hi) (fun v _ => bound_weight_by_step n gate hn v) hf
  rw [← centralShift_parseval n A]
  simpa only [nonresonantPolynomial,B13MiddleNonresonantIntegral.polynomial,
    B13MiddleMajorArcs.centers,sum_sigma,hnum,arc,Real.fourierChar_apply,wave,phase] using hraw

def fullLongSaving : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
  |(frozenMinor n (longGate n) (lowCoefficients n)).re| ≤ ε*n

set_option maxHeartbeats 13000000 in
theorem combine_children (hN : longNonresonantTerm) (hR : longResonantTerm) : fullLongSaving := by
  intro ε hε
  have hε2 : 0 < ε/2 := by positivity
  obtain ⟨N,hR'⟩ := residual_bound_of_child hR hε2
  obtain ⟨M,hN'⟩ := eventually_atTop.mp (frozen_nonresonant_o_linear_using
    (frozen_estimate_from_child hN) longGate hε2)
  obtain ⟨K,hwidth⟩ := eventually_atTop.mp eventually_middle_width
  refine ⟨max 2 (max N (max M K)),fun n hn he => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hBV : cutoffB n ≤ middleStepBound n := by
    have hBR : cutoffB n ≤ rootCut n :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
    have hU : 1 ≤ cutoffU n := Nat.le_floor (Real.one_le_rpow hnR (by norm_num))
    exact hBR.trans (by simpa only [middleStepBound,one_mul] using Nat.mul_le_mul_right (rootCut n) hU)
  have hw : 2*cutoffH n*cutoffB n < n := by
    have hh := (Nat.mul_le_mul_left (16*cutoffH n) hBV).trans (hwidth n (by omega))
    have eq : 16*cutoffH n*cutoffB n = 8*(2*cutoffH n*cutoffB n) := by ring
    rw [eq] at hh
    omega
  have hsplit := residual_integral_split n (longGate n) (lowCoefficients n) hn0 hw
  have hleft := hR' n (by omega) he
  have hright := hN' n (by omega)
  let L := (∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*residualPolynomial n (longGate n) t)
  let R := (∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*nonresonantPolynomial n (longGate n) t)
  have heq : frozenMinor n (longGate n) (lowCoefficients n) = L-R := by
    exact eq_sub_iff_add_eq.mpr hsplit.symm
  have hpoint : |R.re| ≤ ε/2*n := (Complex.abs_re_le_norm _).trans hright
  rw [heq,Complex.sub_re]
  exact (abs_sub _ _).trans (by linarith only [hleft,hpoint])

end

end B13LongCutBridge
end

section
open Finset MeasureTheory
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4ArcCenters DyadicMixedB4ArcDecomposition DyadicMixedB4ArcGeometry
open B13MiddleCentralSupport B13MiddleLongExactSplit B13MiddleMajorArcs
open scoped Classical

namespace B13MiddleResonantSum

noncomputable def row (n : ℕ) (m : ℕ) (i : Σ _ : ℕ, ℕ) (t : ℝ) : ℂ :=
  phase ((((m : ℤ)-(n : ℤ) : ℤ) : ℝ)*t)*
    wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i) t

noncomputable def resonantSum (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∑ m ∈ centralIndices n, ∑ i ∈ rightItems n gate, (A m*itemWeight i) *
    ∑ q ∈ i.2.divisors, circleCoefficient q ((m : ℤ)-(n : ℤ)) *
      ∫ t : ℝ in -arcWidth n (cutoffH n) q..arcWidth n (cutoffH n) q, row n m i t

set_option maxHeartbeats 13000000 in
theorem resonantIntegral_eq_sum (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ)
    (hn : 0 < n) (hH : cutoffH n ≤ n) :
    (∫ t : ℝ in 0..1, centralShift n A t*resonantPolynomial n gate t) =
      resonantSum n gate A := by
  let S := rightItems n gate
  let C := B13MiddleMajorArcs.centers (cutoffB n)
  let E (c : Σ _ : ℕ, ℕ) := arc n (cutoffH n) c
  let h (m : ℕ) (i c : Σ _ : ℕ, ℕ) (t : ℝ) :=
    (A m*itemWeight i)*(E c).indicator (row n m i) t
  let J (m : ℕ) (i c : Σ _ : ℕ, ℕ) : ℂ := ∫ t : ℝ in 0..1, h m i c t
  have hA (t : ℝ) : centralShift n A t =
      ∑ m ∈ centralIndices n, A m*phase ((((m : ℤ)-(n : ℤ) : ℤ) : ℝ)*t) := by
    unfold centralShift
    rw [sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_assoc, ← phase_add]
    push_cast
    congr 1
    ring
  have hprod (t : ℝ) :
      centralShift n A t*resonantPolynomial n gate t =
        ∑ m ∈ centralIndices n, ∑ i ∈ S, ∑ c ∈ C with c.1 ∣ itemStep i, h m i c t := by
    rw [hA,resonantPolynomial,sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    simp only [sum_filter]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    by_cases ht : t ∈ E c
    · rw [Set.indicator_of_mem (show t ∈ arc n (cutoffH n) c from ht),mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : c.1 ∣ itemStep i
      · simp only [hi,ite_true,h,Set.indicator_of_mem ht,row]
        ring
      · simp [hi]
    · rw [Set.indicator_of_notMem (show t ∉ arc n (cutoffH n) c from ht),mul_zero]
      refine (sum_eq_zero fun i _ => ?_).symm
      by_cases hi : c.1 ∣ itemStep i <;> simp [hi,h,Set.indicator_of_notMem ht]
  have hi (m : ℕ) (i c : Σ _ : ℕ, ℕ) : IntervalIntegrable (h m i c) volume 0 1 := by
    unfold h
    exact (indicator_intervalIntegrable
      (by unfold row wave phase; fun_prop) (arc_measurable n (cutoffH n) c)).const_mul _
  simp_rw [hprod]
  rw [intervalIntegral.integral_finsetSum]
  · unfold resonantSum
    refine sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun i hiS => ?_
      rw [intervalIntegral.integral_finsetSum]
      · change (∑ c ∈ C with c.1 ∣ itemStep i, J m i c) = _
        have he : C.filter (fun c => c.1 ∣ itemStep i) =
            (i.2.divisors).sigma numSet := by
          obtain ⟨hb,hd⟩ := mem_sigma.mp hiS
          have hdb := mem_Icc.mp (mem_filter.mp hd).1
          have hbp := (mem_filter.mp hb).2.1
          have hbb := mem_Ioc.mp (mem_filter.mp hb).1
          have hdenom := middle_resonant_denominators hn hbb.1 hbp hdb.1 hdb.2
          rw [← hdenom]
          ext c
          simp only [C,B13MiddleMajorArcs.centers,mem_filter,mem_sigma,itemStep]
          tauto
        rw [he,sum_sigma,mul_sum]
        refine sum_congr rfl fun q hq => ?_
        have hq₀ : 0 < q := Nat.pos_of_mem_divisors hq
        have hqv : q ∣ itemStep i := (Nat.dvd_of_mem_divisors hq).trans (dvd_mul_right _ _)
        simp only [J,h,intervalIntegral.integral_const_mul,← mul_sum]
        congr 1
        exact sum_resonant_arc_integrals hn hH hq₀ hqv _ _ _
      · exact fun c _ => hi m i c
    · intro i _
      simpa only [← Finset.sum_apply] using
        IntervalIntegrable.sum (C.filter (fun c => c.1 ∣ itemStep i)) (fun c _ => hi m i c)
  · intro m _
    simpa only [← Finset.sum_apply] using
      IntervalIntegrable.sum S (fun i _ => IntervalIntegrable.sum
        (C.filter (fun c => c.1 ∣ itemStep i)) (fun c _ => hi m i c))

end B13MiddleResonantSum
end

section
open Finset MeasureTheory ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open B13MiddleCentralSupport B13MiddleLongExactSplit B13LongCutBridge
open B13MiddleResonantSum B13MiddleRamanujanBridge
open scoped Classical ArithmeticFunction.Moebius

namespace B13LongResonantCenterBridge

noncomputable def centeredDiscrepancy (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∑ m ∈ centralIndices n, A m * ∑ b ∈ selectedPrimes n,
    ∑ d ∈ Icc 1 (cutoffU n) with gate (d*b) ∧ d ∣ n-m,
      (-(μ d : ℂ)*(vonMangoldt b : ℂ)) *
        ((if b ∣ (n-m)/d then (1 : ℂ) else 0) - 1/(b : ℂ))

set_option maxHeartbeats 13000000 in
theorem residual_eq_centeredDiscrepancy_add_error (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ)
    (hn : 0 < n) (hH : cutoffH n ≤ n) (hwidth : 2*cutoffH n*cutoffB n < n) :
    (∫ t : ℝ in 0..1, centralShift n A t*residualPolynomial n gate t) =
      centeredDiscrepancy n gate A + (continuousCenter n gate A-resonantSum n gate A) := by
  have h := full_circle_sub_continuousCenter n gate A hn
  rw [full_circle_frozen_step n gate A hn] at h
  change integerContribution n gate A-continuousCenter n gate A = centeredDiscrepancy n gate A at h
  rw [residual_integral_split n gate A hn hwidth, frozen_minor_exact_split n gate A hn hwidth,
    resonantIntegral_eq_sum n gate A hn hH, ← h]
  ring

end B13LongResonantCenterBridge
end

section
open Finset MeasureTheory Filter Topology
open B13BilateralVaughanReductionProof DyadicMixedB4Scale DyadicMixedB4PairIntegral
open B13MiddleCentralSupport B13MiddleLongExactSplit B13LongCutBridge
open B13GaussianArcSum B13GaussianReference B13GaussianResponseAggregate B13ResonantGaussianAggregate
open B13GaussianScale B13GaussianResponseScale B13MiddleQuadratureScale B13LongResonantCenterBridge
open B13ContinuumArcBridge B13MiddleRamanujanBridge
open scoped Classical

namespace B13ResonantAnalyticClosure

noncomputable def resonantResidual (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, centralShift n A t*residualPolynomial n gate t

set_option maxHeartbeats 13000000 in
theorem residual_eq_discrepancy_sub_errors (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ)
    (hn : 0 < n) (hH : 0 < cutoffH n) (hHn : cutoffH n ≤ n)
    (ht : 2*trim n+1 ≤ n) (hw : 2*cutoffH n*cutoffB n < n) :
    resonantResidual n gate A =
      centeredDiscrepancy n gate A -
        ((∫ t : ℝ in 0..1, centralShift n A t*quadrature n gate t) +
          totalCutoffError n gate A + totalEndpointError n gate A) := by
  have h1 := B13LongResonantCenterBridge.residual_eq_centeredDiscrepancy_add_error n gate A hn hHn hw
  rw [← B13MiddleResonantSum.resonantIntegral_eq_sum n gate A hn hHn,
    resonance_integral_sub_continuum n gate A hn,continuum_integral_eq_sharpSum n gate A hn hHn] at h1
  have h2 := sharpSum_sub_gaussianReference n gate A hn hH ht
  have h3 := gaussianReference_sub_center n gate A hn
  unfold resonantResidual
  rw [h1,← h2,← h3]
  ring

set_option maxHeartbeats 13000000 in
theorem norm_residual_sub_discrepancy_le (gate : ℕ → ℕ → Prop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖resonantResidual n (gate n) (lowCoefficients n)-
          centeredDiscrepancy n (gate n) (lowCoefficients n)‖ ≤ C*(n : ℝ)^(31/32 : ℝ) := by
  obtain ⟨Cq,hCq,hq⟩ := frozen_quadrature_power gate
  obtain ⟨Ct,hCt,hcut⟩ := totalCutoffError_power gate
  obtain ⟨Ce,hCe,hend⟩ := totalEndpointError_power gate
  refine ⟨Cq+Ct+Ce,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_trim_ordered,eventually_middle_width,hq,hcut,hend]
    with n hn ht hw hq' hcut' hend'
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hH : 0 < cutoffH n := by
    exact_mod_cast (Real.rpow_pos_of_pos hnR (1/3 : ℝ)).trans_le (real_cutoffH_lower n hn0)
  have hU : 1 ≤ cutoffU n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hr : 1 ≤ rootCut n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hV : 1 ≤ middleStepBound n := Nat.mul_pos hU hr
  have hHn : cutoffH n ≤ n := by
    have hh : cutoffH n ≤ 16*cutoffH n := by omega
    exact (hh.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (16*cutoffH n) hV)).trans hw
  have hBV : cutoffB n ≤ middleStepBound n := by
    have hBR : cutoffB n ≤ rootCut n :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    unfold middleStepBound
    exact hBR.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (rootCut n) hU)
  have hwidth : 2*cutoffH n*cutoffB n < n := by
    have h := (Nat.mul_le_mul_left (16*cutoffH n) hBV).trans hw
    have he : 16*cutoffH n*cutoffB n = 8*(2*cutoffH n*cutoffB n) := by ring
    rw [he] at h
    omega
  rw [residual_eq_discrepancy_sub_errors n (gate n) (lowCoefficients n) hn0 hH hHn ht hwidth]
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  let Q := ∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*quadrature n (gate n) t
  let T := totalCutoffError n (gate n) (lowCoefficients n)
  let E := totalEndpointError n (gate n) (lowCoefficients n)
  change ‖Q+T+E‖ ≤ _
  refine (norm_add_le (Q+T) E).trans ((add_le_add_left (norm_add_le Q T) ‖E‖).trans ?_)
  have hq'' := hq'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (4/5 : ℝ) ≤ 31/32)) hCq)
  exact (add_le_add (add_le_add hq'' hcut') hend').trans_eq (by ring)

def SublinearOnEven (F : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n → |(F n).re| ≤ ε*n

set_option maxHeartbeats 13000000 in
theorem eventually_residual_error (gate : ℕ → ℕ → Prop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖resonantResidual n (gate n) (lowCoefficients n)-
          centeredDiscrepancy n (gate n) (lowCoefficients n)‖ ≤ ε*n := by
  obtain ⟨C,hC,hCE⟩ := norm_residual_sub_discrepancy_le gate
  have hlimit : Tendsto (fun n : ℕ => C*(n : ℝ)^(-(1/32) : ℝ)) atTop (𝓝 0) := by
    have hbase := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/32 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,mul_zero] using tendsto_const_nhds.mul hbase
  filter_upwards [eventually_ge_atTop (1 : ℕ),hCE,hlimit.eventually_lt_const hε] with n hn hE hN
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ)^(31/32 : ℝ) = (n : ℝ)^(-(1/32) : ℝ)*n := by
    calc
      _ = (n : ℝ)^(-(1/32) : ℝ)*(n : ℝ)^(1 : ℝ) := by rw [← Real.rpow_add hnR]; norm_num
      _ = _ := by rw [Real.rpow_one]
  exact hE.trans (by rw [hp,← mul_assoc]; exact mul_le_mul_of_nonneg_right hN.le hnR.le)

set_option maxHeartbeats 13000000 in
private theorem transfer_smallness {F G : ℕ → ℂ}
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ‖F n-G n‖ ≤ ε*n)
    (hG : SublinearOnEven G) : SublinearOnEven F := by
  intro ε hε
  have hε2 : 0 < ε/2 := half_pos hε
  filter_upwards [herr (ε/2) hε2,hG (ε/2) hε2] with n hE hF
  intro he
  have hleft : |(F n-G n).re| ≤ ε/2*n := (Complex.abs_re_le_norm _).trans hE
  have heq : (F n).re = (F n-G n).re+(G n).re := by rw [Complex.sub_re,sub_add_cancel]
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith only [hleft,hF he])

set_option maxHeartbeats 13000000 in
theorem residual_sublinear_iff (gate : ℕ → ℕ → Prop) :
    SublinearOnEven (fun n => resonantResidual n (gate n) (lowCoefficients n)) ↔
      SublinearOnEven (fun n => centeredDiscrepancy n (gate n) (lowCoefficients n)) := by
  have herr (ε : ℝ) (hε : 0 < ε) := eventually_residual_error gate hε
  refine ⟨?_, transfer_smallness herr⟩
  refine transfer_smallness fun ε hε => ?_
  filter_upwards [herr ε hε] with n h
  simpa only [norm_sub_rev] using h

end B13ResonantAnalyticClosure
end

section
open Finset MeasureTheory Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4ArcCenters DyadicMixedB4PairIntegral DyadicMixedB4LowBand
open B13MiddleCentralSupport B13MiddleLongExactSplit B13LongCutBridge
open B13ResonantAnalyticClosure B13LongResonantCenterBridge
open scoped Classical ArithmeticFunction.Moebius

namespace B13ResonantFrozenEquivalence

set_option maxHeartbeats 13000000 in
private theorem residual_small_implies_frozen
    (h : SublinearOnEven (fun n => resonantResidual n (longGate n) (lowCoefficients n))) :
    longResonantTerm := by
  dsimp only [longResonantTerm]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h ε hε)
  refine ⟨N,fun n hn he => ?_⟩
  have raw := hN n hn he
  unfold resonantResidual at raw
  have hA (m : ℕ) (t : ℝ) :
      lowCoefficients n m*phase ((m : ℝ)*t)*phase (-(n : ℝ)*t) =
        (∑ c ∈ m.divisors with cutoffU n < c ∧ c ≤ lowCut n ∧ cutoffU n < m/c,
          (∑ s ∈ c.divisors with cutoffU n < s, (μ s : ℂ))*(vonMangoldt (m/c) : ℂ))*
          (Real.fourierChar (((m : ℝ)-n)*t) : ℂ) := by
    rw [mul_assoc,← phase_add]
    have heq : (m : ℝ)*t + -(n : ℝ)*t = ((m : ℝ)-n)*t := by ring
    rw [heq]
    unfold lowCoefficients lowBandCoefficient lowMoebiusWeight
    push_cast
    rfl
  have hshift (t : ℝ) : centralShift n (lowCoefficients n) t =
      ∑ m ∈ centralIndices n,
        (∑ c ∈ m.divisors with cutoffU n < c ∧ c ≤ lowCut n ∧ cutoffU n < m/c,
          (∑ s ∈ c.divisors with cutoffU n < s, (μ s : ℂ))*(vonMangoldt (m/c) : ℂ))*
          (Real.fourierChar (((m : ℝ)-n)*t) : ℂ) := by
    unfold centralShift
    rw [sum_mul]
    exact sum_congr rfl fun m _ => hA m t
  simp_rw [hshift] at raw
  have hwave (v l r : ℕ) : wave v l r =
      fun x => ∑ j ∈ Ioc l r, Complex.exp ((↑((2 : ℝ)*Real.pi*((↑(v*j) : ℝ)*x)) : ℂ)*Complex.I) := rfl
  have hU (k : ℕ) : cutoffU k = ⌊(k : ℝ)^(1/16 : ℝ)⌋₊ := rfl
  have hB (k : ℕ) : cutoffB k = ⌊(k : ℝ)^(1/3 : ℝ)⌋₊ := rfl
  have hH (k : ℕ) : cutoffH k = 256*cutoffB k*(Nat.log 2 (k+2))^2 := rfl
  have hLow (k : ℕ) : lowCut k = ⌊(k : ℝ)^(1/4 : ℝ)⌋₊ := rfl
  have hCap (k : ℕ) : cofactorCap k = ⌊(k : ℝ)^(111/256 : ℝ)⌋₊ := rfl
  have hStep (k : ℕ) : maximumStep k = cutoffU k*cofactorCap k := rfl
  simp only [centralIndices,trim,rootCut,residualPolynomial,rightItems,selectedPrimes,itemWeight,
    itemStep,longGate,resonantSet,hwave,Real.fourierChar_apply,sum_sigma,not_le,hU,hB,hH,hLow,hCap,hStep] at raw ⊢
  convert raw using 4

set_option maxHeartbeats 13000000 in
theorem frozen_iff_centeredDiscrepancy :
    longResonantTerm ↔
      SublinearOnEven (fun n => centeredDiscrepancy n (longGate n) (lowCoefficients n)) := by
  rw [← residual_sublinear_iff longGate]
  refine ⟨?_,residual_small_implies_frozen⟩
  intro hf ε hε
  exact eventually_atTop.mpr (residual_bound_of_child hf hε)

end B13ResonantFrozenEquivalence
end

section
open Finset Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4PairIntegral
open B13MiddleCentralSupport B13MiddleLongExactSplit B13LongResonantCenterBridge
open B13LongCutBridge B13ResonantAnalyticClosure
open scoped Classical ArithmeticFunction.Moebius

namespace B13ResonantMobiusSwitch

noncomputable def mobiusPrefix (a T : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 T with d ∣ a, (μ d : ℂ)

set_option maxHeartbeats 13000000 in
private theorem prefix_sub (a U T : ℕ) :
    (∑ d ∈ Icc 1 U with T < d ∧ d ∣ a, (μ d : ℂ)) =
      mobiusPrefix a U - mobiusPrefix a (min U T) := by
  classical
  have h := sum_filter_add_sum_filter_not
    (s := (Icc 1 U).filter fun d => d ∣ a) (p := fun d => T < d)
    (f := fun d => (μ d : ℂ))
  apply eq_sub_of_add_eq
  convert h using 2
  · apply sum_congr _ (by simp)
    ext d
    simp only [mem_filter, mem_Icc]
    tauto
  · apply sum_congr _ (by simp)
    ext d
    simp only [mem_filter, mem_Icc, not_lt, le_min_iff]
    tauto
  · rfl

set_option maxHeartbeats 13000000 in
private theorem gate_iff (M b d : ℕ) (hb : 0 < b) :
    M < d * b ↔ M / b < d := by
  exact (Nat.div_lt_iff_lt_mul hb).symm

set_option maxHeartbeats 13000000 in
private theorem dvd_quotient_iff (x b d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (hx : d ∣ x) : b ∣ x / d ↔ b ∣ x ∧ d ∣ x / b := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h
    have heq : x = b * (d*y) := by
      calc
        x = d * (x / d) := (Nat.mul_div_cancel' hx).symm
        _ = b * (d*y) := by rw [hy]; ac_rfl
    refine ⟨⟨d*y, heq⟩, ?_⟩
    rw [heq, Nat.mul_div_cancel_left _ hb]
    exact dvd_mul_right _ _
  · rintro ⟨hbx, h⟩
    obtain ⟨y, hy⟩ := h
    have heq : x = d * (b*y) := by
      calc
        x = b * (x/b) := (Nat.mul_div_cancel' hbx).symm
        _ = d * (b*y) := by rw [hy]; ac_rfl
    rw [heq, Nat.mul_div_cancel_left _ hd]
    exact dvd_mul_right _ _

set_option maxHeartbeats 13000000 in
theorem hit_sum_switch (x b U M : ℕ) (hb : 0 < b) :
    (∑ d ∈ Icc 1 U with M < d*b ∧ d ∣ x,
      (-(μ d : ℂ) * (vonMangoldt b : ℂ)) * (if b ∣ x/d then 1 else 0)) =
      if b ∣ x then -(vonMangoldt b : ℂ) *
        (mobiusPrefix (x/b) U - mobiusPrefix (x/b) (min U (M/b))) else 0 := by
  classical
  by_cases hx : b ∣ x
  · rw [ite_eq_left hx, ← prefix_sub, mul_sum]
    have hf :
        (Icc 1 U).filter (fun d => (M < d*b ∧ d ∣ x) ∧ b ∣ x/d) =
          (Icc 1 U).filter (fun d => M/b < d ∧ d ∣ x/b) := by
      ext d
      simp only [mem_filter, mem_Icc, and_assoc]
      constructor
      · rintro ⟨hd,hU,hM,hdx,hdb⟩
        exact ⟨hd,hU,(gate_iff M b d hb).mp hM,
          ((dvd_quotient_iff x b d hb hd hdx).mp hdb).2⟩
      · rintro ⟨hd,hU,hM,hdb⟩
        have hdx : d ∣ x := by
          rw [← Nat.mul_div_cancel' hx]
          exact dvd_mul_of_dvd_right hdb b
        exact ⟨hd,hU,(gate_iff M b d hb).mpr hM,hdx,
          (dvd_quotient_iff x b d hb hd hdx).mpr ⟨hx,hdb⟩⟩
    simp_rw [mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [filter_filter, hf]
    exact sum_congr rfl fun d _ => by ring
  · rw [ite_eq_right hx]
    apply sum_eq_zero
    intro d hd
    simp only [mem_filter,mem_Icc] at hd
    have hh : ¬ b ∣ x/d := fun h =>
      hx ((dvd_quotient_iff x b d hb hd.1.1 hd.2.2).mp h).1
    simp [hh]

set_option maxHeartbeats 13000000 in
theorem centered_sum_switch (x b U M : ℕ) (hb : 0 < b) :
    (∑ d ∈ Icc 1 U with M < d*b ∧ d ∣ x,
      (-(μ d : ℂ) * (vonMangoldt b : ℂ)) *
        ((if b ∣ x/d then (1 : ℂ) else 0) - 1/(b : ℂ))) =
      (if b ∣ x then -(vonMangoldt b : ℂ) *
        (mobiusPrefix (x/b) U - mobiusPrefix (x/b) (min U (M/b))) else 0) +
      (vonMangoldt b : ℂ)/(b : ℂ) *
        (mobiusPrefix x U - mobiusPrefix x (min U (M/b))) := by
  calc
    _ = (∑ d ∈ Icc 1 U with M < d*b ∧ d ∣ x,
      (-(μ d : ℂ) * (vonMangoldt b : ℂ)) * (if b ∣ x/d then 1 else 0)) -
        ∑ d ∈ Icc 1 U with M < d*b ∧ d ∣ x,
          (-(μ d : ℂ) * (vonMangoldt b : ℂ)) * (1/(b : ℂ)) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib]
    _ = _ := ?_
  rw [hit_sum_switch x b U M hb, sub_eq_add_neg]
  congr 1
  rw [← sum_neg_distrib, ← prefix_sub x U (M/b), mul_sum]
  have heq :
      (Icc 1 U).filter (fun d => M < d*b ∧ d ∣ x) =
        (Icc 1 U).filter (fun d => M/b < d ∧ d ∣ x) := by
    simp_rw [gate_iff M b _ hb]
  rw [heq]
  exact sum_congr rfl fun d _ => by ring

noncomputable def signedHit (n : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ m ∈ centralIndices n, A m * ∑ b ∈ selectedPrimes n,
    if b ∣ n-m then -(vonMangoldt b : ℂ) *
      (mobiusPrefix ((n-m)/b) (cutoffU n) -
       mobiusPrefix ((n-m)/b) (min (cutoffU n) (maximumStep n/b))) else 0

noncomputable def conditionalTerm (n : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ m ∈ centralIndices n, A m * ∑ b ∈ selectedPrimes n,
    (vonMangoldt b : ℂ)/(b : ℂ) *
      (mobiusPrefix (n-m) (cutoffU n) -
       mobiusPrefix (n-m) (min (cutoffU n) (maximumStep n/b)))

set_option maxHeartbeats 13000000 in
theorem frozen_centeredDiscrepancy_switch (n : ℕ) (A : ℕ → ℂ) :
    centeredDiscrepancy n (longGate n) A = signedHit n A + conditionalTerm n A := by
  unfold centeredDiscrepancy signedHit conditionalTerm
  simp_rw [← sum_add_distrib, ← mul_add]
  apply Finset.sum_congr (M := ℂ) (s₁ := centralIndices n) rfl
  intro m _
  congr 1
  rw [← sum_add_distrib]
  apply Finset.sum_congr (M := ℂ) (s₁ := selectedPrimes n) rfl
  intro b hb
  have hp : b.Prime := (mem_filter.mp hb).2.1
  simpa only [B13LongCutBridge.longGate, not_le] using
    centered_sum_switch (n-m) b (cutoffU n) (maximumStep n) hp.pos

set_option maxHeartbeats 13000000 in
theorem frozen_iff_sublinear_switched :
    longResonantTerm ↔
      SublinearOnEven (fun n =>
        signedHit n (lowCoefficients n) + conditionalTerm n (lowCoefficients n)) := by
  simpa only [frozen_centeredDiscrepancy_switch] using
    B13ResonantFrozenEquivalence.frozen_iff_centeredDiscrepancy

set_option maxHeartbeats 13000000 in
private theorem sublinear_add {F G : ℕ → ℂ} (hf : SublinearOnEven F) (hg : SublinearOnEven G) :
    SublinearOnEven (fun n => F n + G n) := by
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε), hg (ε/2) (half_pos hε)] with n hnF hnG
  intro hn
  rw [Complex.add_re]
  exact (abs_add_le _ _).trans (by linarith only [hnF hn, hnG hn])

set_option maxHeartbeats 13000000 in
theorem frozen_iff_signedHit
    (hc : SublinearOnEven (fun n => conditionalTerm n (lowCoefficients n))) :
    longResonantTerm ↔ SublinearOnEven (fun n => signedHit n (lowCoefficients n)) := by
  rw [frozen_iff_sublinear_switched]
  have hneg : SublinearOnEven (fun n => -conditionalTerm n (lowCoefficients n)) := by
    intro ε hε
    simpa only [Complex.neg_re, abs_neg] using hc ε hε
  refine ⟨fun h => ?_, fun h => sublinear_add h hc⟩
  simpa only [add_neg_cancel_right] using sublinear_add h hneg

set_option maxHeartbeats 13000000 in
theorem quotient_sieve_congruence (n t s ℓ : ℕ) (ht : t ≤ n)
    (hs : s ∣ n-t) : ℓ ∣ (n-t)/s ↔ t ≡ n [MOD s*ℓ] := by
  rw [Nat.modEq_iff_dvd' ht, Nat.dvd_div_iff_mul_dvd hs, Nat.mul_comm]

set_option maxHeartbeats 13000000 in
theorem gcd_dvd_switched_multiplier (n a b s y : ℕ) (h : s*y+b*a = n)
    (hb : b.Coprime n) : s.gcd n ∣ a := by
  have hs : s.gcd n ∣ s*y := dvd_mul_of_dvd_left (Nat.gcd_dvd_left s n) y
  have hn : s.gcd n ∣ s*y+b*a := by
    rw [h]
    exact Nat.gcd_dvd_right s n
  exact (hb.coprime_dvd_right (Nat.gcd_dvd_right s n)).symm.dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_right hs).2 hn)

end B13ResonantMobiusSwitch
end

section
open Finset MeasureTheory Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale
open DyadicMixedB4PairIntegral DyadicMixedB4LowBand
open B13MiddleCentralSupport B13MiddleLongExactSplit B13LongCutBridge
open B13ResonantAnalyticClosure B13LongResonantCenterBridge B13ResonantMobiusSwitch
open scoped Classical ArithmeticFunction.Moebius

namespace B13OriginalUpperPrefix

noncomputable section

def shortGate (n v : ℕ) : Prop := v ≤ maximumStep n

private def boundedLow (n m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors with cutoffU n < a ∧ a ≤ lowCut n ∧
      max (cutoffU n) 0 < m/a ∧ m/a ≤ n,
    (∑ d ∈ a.divisors with cutoffU n < d, (μ d : ℝ)) * vonMangoldt (m/a)

set_option maxHeartbeats 13000000 in
private theorem boundedLow_eq {n m : ℕ} (hm : m ≤ n) :
    (boundedLow n m : ℂ) = lowCoefficients n m := by
  unfold boundedLow lowCoefficients lowBandCoefficient lowMoebiusWeight
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  have h := (Nat.div_le_self m a).trans hm
  simp [h]

set_option maxHeartbeats 13000000 in
private theorem filter_with_instances (p : ℕ → Prop) (i j : DecidablePred p) (s : Finset ℕ) :
    @Finset.filter ℕ p i s = @Finset.filter ℕ p j s := by
  rw [Subsingleton.elim i j]

set_option maxHeartbeats 13000000 in
private theorem minor_short_le : SublinearOnEven (fun n =>
    frozenMinor n (shortGate n) (lowCoefficients n)) := by
  intro ε hε
  have hShort := Conjectures.Cuts.Task4719470d11b6443738146164
  dsimp only at hShort
  obtain ⟨N, hN⟩ := hShort ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn hEven => ?_⟩
  have h := hN n hn hEven
  have raw : |(frozenMinor n (shortGate n) (fun m => (boundedLow n m : ℂ))).re| ≤ ε * n := by
    dsimp only [frozenMinor, shortGate, frozenRight, boundedLow, phase, centralIndices, trim,
      rootCut, maximumStep, cofactorCap, cutoffU, cutoffB, cutoffH, upperCut, lowCut, DyadicMixedB4ArcGeometry.wide]
    refine Eq.mp ?_ h
    congr! (postTransparency := .reducible) <;> funext S <;>
      exact filter_with_instances _ _ _ S
  have hpoly (x : ℝ) :
      (∑ m ∈ centralIndices n, (boundedLow n m : ℂ) * phase ((m : ℝ) * x)) =
      ∑ m ∈ centralIndices n, lowCoefficients n m * phase ((m : ℝ) * x) := by
    refine sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := (mem_Ioo.mp hm).2.le.trans (Nat.sub_le n (trim n))
    rw [boundedLow_eq hmn]
  unfold frozenMinor at raw ⊢
  simpa only [hpoly] using raw

 
set_option maxHeartbeats 13000000 in
theorem short_centered_sublinear : SublinearOnEven (fun n =>
    centeredDiscrepancy n (shortGate n) (lowCoefficients n)) := by
  apply (residual_sublinear_iff shortGate).mp
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_small_width,
    minor_short_le (ε/2) (half_pos hε), frozen_nonresonant_o_linear shortGate (half_pos hε)]
    with n hn hw hS hN hEven
  have hn0 : 0 < n := hn
  have hB : cutoffB n ≤ maximumStep n := (cutoffs_ordered n hn0).2.2.1
  have hWidth : 2 * cutoffH n * cutoffB n < n := by
    have h' := Nat.mul_le_mul_left (2 * cutoffH n) hB
    rw [show 4 * cutoffH n * maximumStep n = 2 * (2 * cutoffH n * maximumStep n) by ring] at hw
    omega
  unfold resonantResidual
  rw [residual_integral_split n (shortGate n) _ hn0 hWidth, Complex.add_re]
  exact (abs_add_le _ _).trans (by
    have hN' : |(∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t *
        nonresonantPolynomial n (shortGate n) t).re| ≤ ε / 2 * n :=
      (Complex.abs_re_le_norm _).trans hN
    linarith only [hS hEven, hN'])

set_option maxHeartbeats 13000000 in
private theorem centered_split (n : ℕ) (A : ℕ → ℂ) :
    centeredDiscrepancy n (fun _ => True) A =
      centeredDiscrepancy n (longGate n) A + centeredDiscrepancy n (shortGate n) A := by
  unfold centeredDiscrepancy
  simp only [true_and]
  simp_rw [← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro m _
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  let S := (Icc 1 (cutoffU n)).filter (fun d => d ∣ n - m)
  let f (d : ℕ) := (-(μ d : ℂ) * (vonMangoldt b : ℂ)) *
    ((if b ∣ (n - m) / d then (1 : ℂ) else 0) - 1 / (b : ℂ))
  have h := sum_filter_add_sum_filter_not S (fun d => maximumStep n < d * b) f
  simpa only [S, f, filter_filter, longGate, shortGate, not_lt, not_le, and_comm] using h.symm

set_option maxHeartbeats 13000000 in
private theorem sublinear_add {F G : ℕ → ℂ} (hF : SublinearOnEven F) (hG : SublinearOnEven G) :
    SublinearOnEven (fun n => F n + G n) := by
  intro ε hε
  filter_upwards [hF (ε/2) (half_pos hε), hG (ε/2) (half_pos hε)] with n hFn hGn hn
  rw [Complex.add_re]
  exact (abs_add_le _ _).trans (by linarith only [hFn hn, hGn hn])

set_option maxHeartbeats 13000000 in
private theorem sublinear_neg {F : ℕ → ℂ} (hF : SublinearOnEven F) :
    SublinearOnEven (fun n => -F n) := by
  intro ε hε
  simpa only [Complex.neg_re, abs_neg] using hF ε hε

 
set_option maxHeartbeats 13000000 in
theorem frozen_iff_all_centered : longResonantTerm ↔
    SublinearOnEven (fun n => centeredDiscrepancy n (fun _ => True) (lowCoefficients n)) := by
  rw [B13ResonantFrozenEquivalence.frozen_iff_centeredDiscrepancy]
  simp_rw [centered_split]
  constructor
  · intro h
    exact sublinear_add h short_centered_sublinear
  · intro h
    simpa only [add_neg_cancel_right] using sublinear_add h (sublinear_neg short_centered_sublinear)

def upperHit (n : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ m ∈ centralIndices n, A m * ∑ b ∈ selectedPrimes n,
    if b ∣ n - m then -(vonMangoldt b : ℂ) * mobiusPrefix ((n - m) / b) (cutoffU n) else 0

def upperConditional (n : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ m ∈ centralIndices n, A m * ∑ b ∈ selectedPrimes n,
    (vonMangoldt b : ℂ) / (b : ℂ) * mobiusPrefix (n - m) (cutoffU n)

set_option maxHeartbeats 13000000 in
theorem all_centered_eq_upper (n : ℕ) (A : ℕ → ℂ) :
    centeredDiscrepancy n (fun _ => True) A = upperHit n A + upperConditional n A := by
  unfold centeredDiscrepancy upperHit upperConditional
  simp only [true_and]
  simp_rw [← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro m _
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  have hp := (mem_filter.mp hb).2.1
  have hs := centered_sum_switch (n-m) b (cutoffU n) 0 hp.pos
  have hz (x : ℕ) : mobiusPrefix x 0 = 0 := by simp [mobiusPrefix]
  simp only [Nat.zero_div, min_eq_right (Nat.zero_le _), hz, sub_zero] at hs
  rw [← hs]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, mem_Icc, Nat.mul_pos_iff_of_pos_right hp.pos]
  omega

 
set_option maxHeartbeats 13000000 in
theorem frozen_iff_upper_hit
    (hD : SublinearOnEven (fun n => upperConditional n (lowCoefficients n))) :
    longResonantTerm ↔ SublinearOnEven (fun n => upperHit n (lowCoefficients n)) := by
  rw [frozen_iff_all_centered]
  simp_rw [all_centered_eq_upper]
  constructor
  · intro h
    simpa only [add_neg_cancel_right] using sublinear_add h (sublinear_neg hD)
  · intro h
    exact sublinear_add h hD

end
end B13OriginalUpperPrefix
end

section
open Finset Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4LowBand DyadicMixedB4Scale
open DyadicMixedB4PairIntegral DyadicMixedB4Geometric B13MiddleLongExactSplit
open B13MiddleCentralSupport B13LongCutBridge B13ResonantMobiusSwitch
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B13UnexpandedHit

noncomputable section

set_option maxHeartbeats 13000000 in
theorem lowMoebiusWeight_sign {U a : ℕ} (hU : 1≤U) (ha : U<a) :
    (lowMoebiusWeight U a : ℂ) = -mobiusPrefix a U := by
  have ha₀ : a≠0 := by omega
  have ha₁ : a≠1 := by omega
  have hTotal : (∑ d ∈ a.divisors, (μ d:ℂ)) = 0 := by
    have hz := congrArg (fun f : ArithmeticFunction ℂ => f a)
      (coe_moebius_mul_coe_zeta (R:=ℂ))
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne ha₁] at hz
    exact hz
  have hFilter : a.divisors.filter (fun d => ¬ U<d) = (Icc 1 U).filter fun d => d∣a := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors,not_lt]
    exact ⟨fun ⟨⟨hd,_⟩,hdU⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hdU⟩,hd⟩,
      fun ⟨⟨_,hdU⟩,hd⟩ => ⟨⟨hd,ha₀⟩,hdU⟩⟩
  have hSplit := sum_filter_add_sum_filter_not (s:=a.divisors) (p:=fun d => U<d)
    (f:=fun d => (μ d:ℂ))
  rw [hFilter,hTotal] at hSplit
  apply eq_neg_iff_add_eq_zero.mpr
  simpa [mobiusPrefix,lowMoebiusWeight,Complex.ofReal_sum] using hSplit

set_option maxHeartbeats 13000000 in
theorem lowCoefficients_eq_neg (n m : ℕ) (hU : 1≤cutoffU n) :
    lowCoefficients n m =
      -(∑ a ∈ m.divisors with cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < (m / a),
        mobiusPrefix a (cutoffU n)*(vonMangoldt (m/a):ℂ)) := by
  unfold lowCoefficients lowBandCoefficient
  push_cast
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  have haU := (mem_filter.mp ha).2.1
  rw [lowMoebiusWeight_sign hU haU,neg_mul]

 
set_option maxHeartbeats 13000000 in
theorem signedHit_unexpanded (n : ℕ) (hU : 1≤cutoffU n) :
    signedHit n (lowCoefficients n) =
      ∑ m ∈ centralIndices n,
        (∑ a ∈ m.divisors with cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < (m / a),
          mobiusPrefix a (cutoffU n)*(vonMangoldt (m/a):ℂ)) *
        ∑ b ∈ selectedPrimes n,
          if b∣n-m then (vonMangoldt b:ℂ)*
            (mobiusPrefix ((n-m)/b) (cutoffU n) -
             mobiusPrefix ((n-m)/b) (min (cutoffU n) (maximumStep n/b))) else 0 := by
  unfold signedHit
  apply sum_congr rfl
  intro m _
  rw [lowCoefficients_eq_neg n m hU, neg_mul, ← mul_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro b _
  by_cases hb : b∣n-m <;> simp [hb]

end

end B13UnexpandedHit
end

section
open Finset Filter ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Scale DyadicMixedB4PairIntegral
open B13MiddleCentralSupport B13LongCutBridge
open B13ResonantAnalyticClosure B13ResonantMobiusSwitch B13OriginalUpperPrefix
open scoped Classical

namespace B13UpperHitUnexpanded

noncomputable section

 
def unexpanded (n : ℕ) : ℂ :=
  ∑ m ∈ centralIndices n,
    (∑ a ∈ m.divisors with cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m / a,
      mobiusPrefix a (cutoffU n) * (vonMangoldt (m/a) : ℂ)) *
    ∑ b ∈ selectedPrimes n,
      if b ∣ n - m then (vonMangoldt b : ℂ) * mobiusPrefix ((n - m) / b) (cutoffU n) else 0

set_option maxHeartbeats 13000000 in
theorem upperHit_eq_unexpanded (n : ℕ) (hU : 1 ≤ cutoffU n) :
    upperHit n (lowCoefficients n) = unexpanded n := by
  unfold upperHit unexpanded
  apply sum_congr rfl
  intro m _
  rw [B13UnexpandedHit.lowCoefficients_eq_neg n m hU, neg_mul, ← mul_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro b _
  by_cases hb : b ∣ n - m <;> simp [hb]

 
set_option maxHeartbeats 13000000 in
theorem frozen_iff_unexpanded
    (hD : SublinearOnEven (fun n => upperConditional n (lowCoefficients n))) :
    longResonantTerm ↔ SublinearOnEven unexpanded := by
  rw [frozen_iff_upper_hit hD]
  have hU : ∀ᶠ n : ℕ in atTop, 1 ≤ cutoffU n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Nat.le_floor (Real.one_le_rpow hnR (by norm_num))
  constructor
  · intro h ε hε
    filter_upwards [h ε hε, hU] with n hn hUn hEven
    simpa only [upperHit_eq_unexpanded n hUn] using hn hEven
  · intro h ε hε
    filter_upwards [h ε hε, hU] with n hn hUn hEven
    simpa only [← upperHit_eq_unexpanded n hUn] using hn hEven

end
end B13UpperHitUnexpanded
end

open Finset Filter MeasureTheory ArithmeticFunction
open B13BilateralVaughanReductionProof DyadicMixedB4Geometric DyadicMixedB4Scale DyadicMixedB4PairIntegral
open DyadicMixedB4ArcCenters DyadicMixedB4LowBand
open B13MiddleCentralSupport B13MiddleLongExactSplit B13LongCutBridge
open B13LongResonantCenterBridge B13ResonantAnalyticClosure
open B13ResonantMobiusSwitch B13OriginalUpperPrefix B13UnexpandedHit B13UpperHitUnexpanded
open scoped Classical ArithmeticFunction.Moebius

set_option maxRecDepth 8000 in
set_option maxHeartbeats 18000000 in
theorem Conjectures.Cuts.Task41eadb611ff04dfad81abbfb :
(have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x1 x3 (63 / 64 : ℝ); have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => Finset.Ioo (x3 x4) (x4 - x3 x4); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Ioc (x1 x5 (111 / 256 : ℝ)) (x1 x5 (1 / 2 : ℝ)) | Nat.Prime x6 ∧ ¬x6 ∣ x5}; have x6 : ℝ → ℂ := fun (x6 : ℝ) => (↑((Real.fourierChar : ℝ → Circle) x6) : ℂ); have x7 : ℕ → ℕ → Set ℝ := fun (x7 x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ∣ x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑((256 : ℕ) * x1 x7 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x7 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x10 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → ℕ → ℂ := fun (x8 x9 : ℕ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) (x2 x8) with x10 ∣ x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℂ); have x9 : ℕ → ℕ → ℂ := fun (x9 x10 : ℕ) => ∑ x11 ∈ x10.divisors with x2 x9 < x11 ∧ x11 ≤ x1 x9 (1 / 4 : ℝ) ∧ x2 x9 < x10 / x11, x8 x9 x11 * (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x10 / x11)) : ℂ); have x10 : ℕ → ℂ := fun (x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x12 ∈ x4 x10, -x9 x10 x12 * x6 (((↑x12 : ℝ) - (↑x10 : ℝ)) * x11)) * ∑ x12 ∈ x5 x10, ∑ x13 ∈ Finset.Icc (1 : ℕ) (x2 x10) with x2 x10 * x1 x10 (111 / 256 : ℝ) < x13 * x12, -(↑((ArithmeticFunction.moebius : ℕ → ℤ) x13) : ℂ) * (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) : ℂ) * (x7 x10 x13)ᶜ.indicator (fun (x14 : ℝ) => ∑ x15 ∈ Finset.Ioc (x3 x10 / (x13 * x12)) ((x10 - x3 x10 - (1 : ℕ)) / (x13 * x12)), x6 ((↑(x13 * x12 * x15) : ℝ) * x14)) x11; have x11 : ℕ → ℂ := fun (x11 : ℕ) => ∑ x12 ∈ x4 x11, x9 x11 x12 * ∑ x13 ∈ x5 x11, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13) : ℂ) * ((if x13 ∣ x11 - x12 then x8 x11 ((x11 - x12) / x13) else (0 : ℂ)) - x8 x11 (x11 - x12) / (↑x13 : ℂ)); ∀ (x12 : ℝ), (0 : ℝ) < x12 → ∀ᶠ (x14 : ℕ) in Filter.atTop, Even x14 → |(x10 x14 - x11 x14).re| ≤ x12 * (↑x14 : ℝ)) := by
  let f : ℕ → ℝ → ℕ := fun n s => ⌊(n : ℝ)^s⌋₊
  let u : ℕ → ℕ := fun n => f n (1/16)
  let t : ℕ → ℕ := fun n => f n (63/64)
  let S : ℕ → Finset ℕ := fun n => Finset.Ioo (t n) (n-t n)
  let B : ℕ → Finset ℕ := fun n => (Finset.Ioc (f n (111/256)) (f n (1/2))).filter (fun b => b.Prime ∧ ¬b∣n)
  let E : ℝ → ℂ := fun x => (Real.fourierChar x : ℂ)
  let R : ℕ → ℕ → Set ℝ := fun n d =>
    {x | ∃ q a : ℕ, 1≤q ∧ q∣d ∧ a≤q ∧ a.Coprime q ∧
      |x-(a:ℝ)/q| ≤ ((256*f n (1/3)*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q:ℝ)*n)}
  let P : ℕ → ℕ → ℂ := fun n m =>
    ∑ d ∈ Finset.Icc 1 (u n) with d∣m, (ArithmeticFunction.moebius d : ℂ)
  let A : ℕ → ℕ → ℂ := fun n m =>
    ∑ a ∈ m.divisors with u n < a ∧ a ≤ f n (1/4) ∧ u n < m/a,
      P n a * (ArithmeticFunction.vonMangoldt (m/a) : ℂ)
  let W : ℕ → ℂ := fun n =>
    ∫ x : ℝ in (0:ℝ)..1,
      (∑ m ∈ S n, -(A n m) * E (((m:ℝ)-n)*x)) *
      ∑ b ∈ B n, ∑ d ∈ Finset.Icc 1 (u n) with u n*f n (111/256) < d*b,
        -(ArithmeticFunction.moebius d : ℂ)*(ArithmeticFunction.vonMangoldt b : ℂ) *
        (R n d)ᶜ.indicator (fun y =>
          ∑ j ∈ Finset.Ioc (t n/(d*b)) ((n-t n-1)/(d*b)), E (((d*b*j:ℕ):ℝ)*y)) x
  let K : ℕ → ℂ := fun n =>
    ∑ m ∈ S n, A n m *
      ∑ b ∈ B n, (ArithmeticFunction.vonMangoldt b : ℂ) *
        ((if b∣n-m then P n ((n-m)/b) else 0) - P n (n-m)/(b:ℂ))

  have cutoffU_eq (n : ℕ) : cutoffU n = ⌊(n : ℝ)^(1/16 : ℝ)⌋₊ := rfl
  have hUlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ cutoffU n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Nat.le_floor (Real.one_le_rpow hnR (by norm_num))
  have density_eq (n : ℕ) (hU : 1 ≤ cutoffU n) :
      upperConditional n (lowCoefficients n) =
        -((∑ m ∈ centralIndices n,
          (∑ a ∈ m.divisors with cutoffU n < a ∧ a ≤ lowCut n ∧ cutoffU n < m/a,
            mobiusPrefix a (cutoffU n) * (vonMangoldt (m/a) : ℂ)) *
              mobiusPrefix (n-m) (cutoffU n)) *
          ∑ b ∈ selectedPrimes n, (vonMangoldt b : ℂ)/(b : ℂ)) := by
    unfold upperConditional
    simp_rw [lowCoefficients_eq_neg n _ hU, neg_mul, sum_neg_distrib]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl
    intro m _
    rw [← sum_mul]
    ring

  have split_all (n : ℕ) (A : ℕ → ℂ) :
      centeredDiscrepancy n (fun _ => True) A =
        centeredDiscrepancy n (longGate n) A + centeredDiscrepancy n (shortGate n) A := by
    unfold centeredDiscrepancy
    simp only [true_and]
    simp_rw [← sum_add_distrib, ← mul_add]
    apply sum_congr rfl
    intro m _
    congr 1
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    let S := (Icc 1 (cutoffU n)).filter (fun d => d ∣ n - m)
    let f (d : ℕ) := (-(μ d : ℂ) * (vonMangoldt b : ℂ)) *
      ((if b ∣ (n - m) / d then (1 : ℂ) else 0) - 1 / (b : ℂ))
    have h := sum_filter_add_sum_filter_not S (fun d => maximumStep n < d * b) f
    simpa only [S, f, filter_filter, longGate, shortGate, not_lt, not_le, and_comm] using h.symm
  have hw (n : ℕ) (hu : 1 ≤ cutoffU n) :
      W n = resonantResidual n (longGate n) (lowCoefficients n) := by
    have hA (m : ℕ) (x : ℝ) :
        lowCoefficients n m*phase ((m : ℝ)*x)*phase (-(n : ℝ)*x) =
          -(A n m) * (Real.fourierChar (((m : ℝ)-n)*x) : ℂ) := by
      rw [mul_assoc,← phase_add]
      rw [show (m : ℝ)*x + -(n : ℝ)*x = ((m : ℝ)-n)*x by ring,
        lowCoefficients_eq_neg n m hu]
      rfl
    have hshift (x : ℝ) : centralShift n (lowCoefficients n) x =
        ∑ m ∈ centralIndices n, -(A n m)*(Real.fourierChar (((m : ℝ)-n)*x) : ℂ) := by
      unfold centralShift
      rw [sum_mul]
      exact sum_congr rfl fun m _ => hA m x
    have hwave (v l r : ℕ) : wave v l r =
        fun x => ∑ j ∈ Ioc l r, Complex.exp ((↑((2 : ℝ)*Real.pi*((↑(v*j) : ℝ)*x)) : ℂ)*Complex.I) := rfl
    have hU (k : ℕ) : cutoffU k = ⌊(k : ℝ)^(1/16 : ℝ)⌋₊ := rfl
    have hB (k : ℕ) : cutoffB k = ⌊(k : ℝ)^(1/3 : ℝ)⌋₊ := rfl
    have hH (k : ℕ) : cutoffH k = 256*cutoffB k*(Nat.log 2 (k+2))^2 := rfl
    have hLow (k : ℕ) : lowCut k = ⌊(k : ℝ)^(1/4 : ℝ)⌋₊ := rfl
    have hCap (k : ℕ) : cofactorCap k = ⌊(k : ℝ)^(111/256 : ℝ)⌋₊ := rfl
    have hStep (k : ℕ) : maximumStep k = cutoffU k*cofactorCap k := rfl
    unfold W S B R E t u f resonantResidual
    simp_rw [hshift]
    simp only [centralIndices,trim,rootCut,residualPolynomial,rightItems,selectedPrimes,itemWeight,
      itemStep,longGate,resonantSet,hwave,Real.fourierChar_apply,sum_sigma,not_le,hU,hB,hH,hLow,hCap,hStep]
  have hk (n : ℕ) (hu : 1 ≤ cutoffU n) :
      K n = centeredDiscrepancy n (fun _ => True) (lowCoefficients n) := by
    rw [all_centered_eq_upper, upperHit_eq_unexpanded n hu, density_eq n hu]
    rw [← sub_eq_add_neg]
    unfold K A S B t u f P unexpanded
    simp only [centralIndices, trim, selectedPrimes, rootCut, cofactorCap, cutoffU_eq,
      lowCut, mobiusPrefix]
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl
    intro m _
    rw [mul_sum, mul_sum]
    exact sum_congr rfl (fun b _ => by dsimp only [u,f]; ring)
  change ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, Even n →
    |(W n - K n).re| ≤ ε * (n : ℝ)
  intro ε hε
  filter_upwards [eventually_residual_error longGate (half_pos hε),
    short_centered_sublinear (ε/2) (half_pos hε), hUlarge] with n hE hS hUn hEven
  rw [hw n hUn, hk n hUn, split_all n, ← sub_sub]
  have hR := (Complex.abs_re_le_norm _).trans hE
  rw [Complex.sub_re]
  exact (abs_sub _ _).trans (by linarith only [hR, hS hEven])
