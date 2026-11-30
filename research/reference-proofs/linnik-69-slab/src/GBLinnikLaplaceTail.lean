import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace GBLinnikLaplaceTail
open MeasureTheory

noncomputable def u (a v : ℝ) : ℂ := (a:ℂ) - (2*Real.pi*v:ℝ)*Complex.I
noncomputable def c : ℂ := (2*Real.pi:ℝ)*Complex.I

noncomputable def kernel (a v : ℝ) : ℂ :=
  (2*Real.pi^2:ℝ)*(Complex.exp (u a v)-1)/(u a v*(u a v+c)*(u a v-c))

theorem denom (a v : ℝ) (hv : 16 ≤ |v|) :
    (2*Real.pi)^3 * |v| * (|v|^2-1) ≤ ‖u a v*(u a v+c)*(u a v-c)‖ := by
  have hP : 0 ≤ 2*Real.pi := by positivity
  have h (x : ℂ) := Complex.abs_im_le_norm x
  have h₀ : (2*Real.pi)*|v| ≤ ‖u a v‖ := by
    convert h (u a v) using 1
    simp [u,Complex.mul_im, abs_mul, abs_of_nonneg hP]
  have h₁ : (2*Real.pi)*|v-1| ≤ ‖u a v+c‖ := by
    convert h (u a v+c) using 1
    simp [u,c,Complex.mul_im]
    rw [show -(2*Real.pi*v) + 2*Real.pi = -(2*Real.pi*(v-1)) by ring,
      abs_neg, abs_mul, abs_of_nonneg hP]
  have h₂ : (2*Real.pi)*|v+1| ≤ ‖u a v-c‖ := by
    convert h (u a v-c) using 1
    simp [u,c,Complex.mul_im]
    rw [show -(2*Real.pi*v) - 2*Real.pi = -(2*Real.pi*(v+1)) by ring,
      abs_neg, abs_mul, abs_of_nonneg hP]
  have hprod : |v-1| * |v+1| = |v|^2-1 := by
    rw [← abs_mul, show (v-1)*(v+1) = v^2-1 by ring, sq_abs]
    apply abs_of_nonneg
    have hh := mul_le_mul hv hv (by norm_num : (0:ℝ) ≤ 16) (abs_nonneg v)
    nlinarith only [hh,sq_abs v]
  simp only [norm_mul]
  calc
    _ = ((2*Real.pi)*|v|)*((2*Real.pi)*|v-1|)*((2*Real.pi)*|v+1|) := by rw [← hprod]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul h₀ h₁ (by positivity) (norm_nonneg _))
      h₂ (by positivity) (by positivity)

noncomputable def coeff (a : ℝ) := (Real.exp a+1)/(4*Real.pi)*(256/255)

theorem coeff_pos (a : ℝ) : 0 < coeff a := by
  unfold coeff
  have hp := Real.pi_pos
  positivity

theorem kernel_le (a v : ℝ) (hv : 16 ≤ |v|) :
    ‖kernel a v‖ ≤ coeff a / |v|^3 := by
  have hπ := Real.pi_pos
  have hx : 0 < |v| := by linarith
  have hsq : (255/256:ℝ)*|v|^2 ≤ |v|^2-1 := by
    have hh := mul_le_mul hv hv (by norm_num : (0:ℝ) ≤ 16) hx.le
    nlinarith only [hh]
  let B := (2*Real.pi)^3*(255/256:ℝ)*|v|^3
  have hB : 0 < B := by dsimp [B]; positivity
  have hden : B ≤ ‖u a v*(u a v+c)*(u a v-c)‖ := by
    refine le_trans ?_ (denom a v hv)
    calc
      B = ((2*Real.pi)^3 * |v|) * ((255/256:ℝ)*|v|^2) := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hnum : ‖Complex.exp (u a v)-1‖ ≤ Real.exp a+1 := by
    calc
      _ ≤ ‖Complex.exp (u a v)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = _ := by rw [Complex.norm_exp, norm_one]; simp [u,Complex.mul_re]
  unfold kernel
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 2*Real.pi^2*(Real.exp a+1)/B := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
        hB hden
    _ = _ := by unfold coeff B; field_simp; ring

#print axioms kernel_le
theorem moment_pointwise (a v r : ℝ) (hv : 16 ≤ |v|) :
    |v|^r * ‖kernel a v‖ ≤ coeff a * |v|^(r-3) := by
  have hx : 0 < |v| := by linarith
  calc
    _ ≤ |v|^r * (coeff a / |v|^3) :=
      mul_le_mul_of_nonneg_left (kernel_le a v hv) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [Real.rpow_sub hx,Real.rpow_ofNat]; ring

theorem tail_pow_integrable (R r : ℝ) (hR : 16 ≤ R) (hr : r < 2) :
    IntegrableOn (fun x : ℝ => |x|^(r-3)) {x : ℝ | R < |x|} ∧
    IntegrableOn (fun x : ℝ => |x|^(r-3)) (Set.Iio (-R)) ∧
    IntegrableOn (fun x : ℝ => |x|^(r-3)) (Set.Ioi R) := by
  let S : Set ℝ := {v : ℝ | R < |v|}
  let f : ℝ → ℝ := fun x => |x|^(r-3)
  have hS : S = Set.Iio (-R) ∪ Set.Ioi R := by
    ext x
    change (R < |x|) ↔ (x < -R ∨ R < x)
    rw [lt_abs]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  have hi : IntegrableOn f (Set.Ioi R) := by
    refine (integrableOn_Ioi_rpow_of_lt (show r-3 < -1 by linarith)
      (show (0:ℝ) < R by linarith)).congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx' : 0 ≤ x := by have := Set.mem_Ioi.mp hx; linarith
    simp only [f, abs_of_nonneg hx']
  have hme : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hi' : IntegrableOn f (Set.Iio (-R)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff]
    have he : (fun x : ℝ => -x) ⁻¹' Set.Iio (-R) = Set.Ioi R := by
      ext x
      change -x < -R ↔ R < x
      exact neg_lt_neg_iff
    rw [he]
    simpa only [Function.comp_def, f, abs_neg] using hi
  have hI : IntegrableOn f S := by rw [hS]; exact hi'.union hi
  exact ⟨hI,hi',hi⟩

theorem tail_upper (a R r : ℝ) (hR : 16 ≤ R) (hr : r < 2) :
    (∫ v in {v : ℝ | R < |v|}, |v|^r * ‖kernel a v‖) ≤
      ((Real.exp a+1)/(2*Real.pi))*(256/255)*R^(r-2)/(2-r) := by
  let S : Set ℝ := {v : ℝ | R < |v|}
  let f : ℝ → ℝ := fun x => |x|^(r-3)
  have hS : S = Set.Iio (-R) ∪ Set.Ioi R := by
    ext x
    change (R < |x|) ↔ (x < -R ∨ R < x)
    rw [lt_abs]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  have hmeas : MeasurableSet S := by rw [hS]; exact measurableSet_Iio.union measurableSet_Ioi
  obtain ⟨hI,hi',hi⟩ : IntegrableOn f S ∧ IntegrableOn f (Set.Iio (-R)) ∧
      IntegrableOn f (Set.Ioi R) := tail_pow_integrable R r hR hr
  have hpos : 0 ≤ᵐ[volume.restrict S] (fun v => |v|^r * ‖kernel a v‖) :=
    Filter.Eventually.of_forall fun v => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _)
  have hb : ∀ᵐ v ∂volume.restrict S, |v|^r * ‖kernel a v‖ ≤ coeff a * f v := by
    rw [ae_restrict_iff' hmeas]
    exact Filter.Eventually.of_forall (fun v hv => moment_pointwise a v r (hR.trans hv.le))
  refine (integral_mono_of_nonneg hpos (hI.const_mul (coeff a)) hb).trans_eq ?_
  have hdis : Disjoint (Set.Iio (-R)) (Set.Ioi R) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact (not_lt_of_ge (show (-R) ≤ R by linarith)) (hx'.trans hx)
  rw [integral_const_mul, hS, setIntegral_union hdis measurableSet_Ioi hi' hi]
  have hh : (∫ x in Set.Ioi R, f x) = - R^(r-2)/(r-2) := by
    calc
      _ = ∫ x in Set.Ioi R, x^(r-3) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hx' : 0 ≤ x := by have := Set.mem_Ioi.mp hx; linarith
        simp [f, abs_of_nonneg hx']
      _ = _ := by rw [integral_Ioi_rpow_of_lt (by linarith : r-3 < -1) (by linarith)]
                  rw [show r-3+1=r-2 by ring]
  have he : (∫ x in Set.Iio (-R), f x) = ∫ x in Set.Ioi R, f x := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi R f]
    simp [f]
  rw [he, hh]
  unfold coeff
  have hh' : r-2 ≠ 0 := by linarith
  have hp := Real.pi_ne_zero
  field_simp; ring

theorem denom_ne_zero (a v : ℝ) (ha : a ≠ 0) :
    u a v*(u a v+c)*(u a v-c) ≠ 0 := by
  have h0 : (u a v).re = a := by simp [u,Complex.mul_re]
  have hc : c.re = 0 := by simp [c,Complex.mul_re]
  refine mul_ne_zero (mul_ne_zero (fun e => ha ?_) (fun e => ha ?_)) (fun e => ha ?_)
  · simpa [h0] using congrArg Complex.re e
  · simpa [h0,hc] using congrArg Complex.re e
  · simpa [h0,hc] using congrArg Complex.re e

theorem kernel_continuous (a : ℝ) (ha : a ≠ 0) : Continuous (kernel a) := by
  have hu : Continuous (u a) := by
    unfold u
    fun_prop
  unfold kernel
  exact (continuous_const.mul ((Complex.continuous_exp.comp hu).sub continuous_const)).div
    ((hu.mul (hu.add continuous_const)).mul (hu.sub continuous_const))
    (fun v => denom_ne_zero a v ha)

theorem kernel_integrable (a : ℝ) (ha : a ≠ 0) : Integrable (kernel a) := by
  let S : Set ℝ := {x : ℝ | 16 < |x|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hB : IntegrableOn (fun x : ℝ => coeff a * |x|^((0:ℝ)-3)) S :=
    (tail_pow_integrable 16 0 (by norm_num) (by norm_num)).1.const_mul (coeff a)
  have hi : IntegrableOn (kernel a) S := by
    apply hB.mono' (kernel_continuous a ha).aestronglyMeasurable
    rw [ae_restrict_iff' hs]
    apply Filter.Eventually.of_forall
    intro x hx
    have h := moment_pointwise a x 0 (Set.mem_ofPred.mp hx).le
    simpa only [Real.rpow_zero,one_mul] using h
  have hc : Sᶜ = Set.Icc (-16) 16 := by
    ext x
    change ¬ 16 < |x| ↔ -16 ≤ x ∧ x ≤ 16
    rw [not_lt,abs_le]
  have hi' : IntegrableOn (kernel a) Sᶜ := by
    rw [hc]
    exact (kernel_continuous a ha).continuousOn.integrableOn_compact isCompact_Icc
  have hu := hi.union hi'
  rwa [Set.union_compl_self, integrableOn_univ] at hu

#print axioms kernel_integrable
theorem exp_six_fifths_le : Real.exp (6/5:ℝ) ≤ 3.32013 := by
  have hp : Real.exp (6/5:ℝ)^5 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul _ 5, ← Real.exp_nat_mul _ 6]
    norm_num
  by_contra! h
  have hl := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 3.32013) (by decide : 5 ≠ 0)
  have hr := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide : 6 ≠ 0)
  have ht := hl.trans_le (hp.le.trans hr.le)
  norm_num at ht

private theorem moment_coeff_bound :
    ((Real.exp (6/5:ℝ)+1)/(2*Real.pi))*(256/255) ≤ (3.32013+1)/(2*3.141592)*(256/255) := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div₀ (by positivity) (by linarith [exp_six_fifths_le])
    (by positivity)
  linarith [Real.pi_gt_d6]

theorem moment_zero :
    (∫ v in {v : ℝ | 16 < |v|}, ‖kernel (6/5) v‖) ≤ 0.001349 := by
  have hh := tail_upper (6/5) 16 0 (by norm_num) (by norm_num)
  simp only [Real.rpow_zero, one_mul, zero_sub, sub_zero] at hh
  apply hh.trans
  have h := moment_coeff_bound
  norm_num [Real.rpow_neg, Real.rpow_two] at *
  linarith

theorem moment_half :
    (∫ v in {v : ℝ | 16 < |v|}, |v|^(1/2:ℝ) * ‖kernel (6/5) v‖) ≤ 0.007191 := by
  refine (tail_upper _ 16 _ (by norm_num) (by norm_num)).trans ?_
  have h : (16:ℝ)^((1/2:ℝ)-2) = (1/64:ℝ) := by
    rw [show (16:ℝ) = (2:ℝ)^(4:ℝ) by norm_num [Real.rpow_ofNat],
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [Real.rpow_neg, Real.rpow_ofNat]
  rw [h]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right moment_coeff_bound (by norm_num)) (by norm_num)).trans ?_
  norm_num

theorem moment_threequarters :
    (∫ v in {v : ℝ | 16 < |v|}, |v|^(3/4:ℝ) * ‖kernel (6/5) v‖) ≤ 0.017257 := by
  refine (tail_upper _ 16 _ (by norm_num) (by norm_num)).trans ?_
  have h : (16:ℝ)^((3/4:ℝ)-2) = (1/32:ℝ) := by
    rw [show (16:ℝ) = (2:ℝ)^(4:ℝ) by norm_num [Real.rpow_ofNat],
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [Real.rpow_neg, Real.rpow_ofNat]
  rw [h]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right moment_coeff_bound (by norm_num)) (by norm_num)).trans ?_
  norm_num

/-- Absolute kernel mass for a Fourier cutoff proportional to the original scale.
The factor `N²` absorbs the elementary geometric majorant in the far region. -/
theorem far_mass (N : ℝ) (hN : 256 ≤ N) :
    N^2 * (∫ v in {v : ℝ | N/16 < |v|}, ‖kernel (6/5) v‖) ≤ 89 := by
  have ht := tail_upper (6/5) (N/16) 0 (by linarith) (by norm_num)
  simp only [Real.rpow_zero, one_mul, zero_sub, sub_zero, Real.rpow_neg (show 0 ≤ N/16 by linarith),
    Real.rpow_two] at ht
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg N)).trans ?_
  have hM := moment_coeff_bound
  have hNe : N ≠ 0 := by linarith
  calc
    _ = ((Real.exp (6/5:ℝ)+1)/(2*Real.pi))*(256/255)*128 := by
      field_simp; ring
    _ ≤ 89 := by
      refine (mul_le_mul_of_nonneg_right hM (by norm_num)).trans ?_
      norm_num

theorem far_integral (N : ℝ) (hN : 256 ≤ N) (s : Set ℝ)
    (hs : MeasurableSet s) (hsub : s ⊆ {v : ℝ | N/16 < |v|})
    (F : ℝ → ℂ) (hF : ∀ v ∈ s, ‖F v‖ ≤ N^2) :
    ‖∫ v in s, kernel (6/5) v * F v‖ ≤ 89 := by
  let g := fun v : ℝ => N^2 * ‖kernel (6/5) v‖
  have hI : Integrable g := (kernel_integrable (6/5) (by norm_num)).norm.const_mul _
  have hn : ∀ᵐ v ∂volume.restrict {v : ℝ | N/16 < |v|}, 0 ≤ g v :=
    Filter.Eventually.of_forall (fun v => mul_nonneg (sq_nonneg _) (norm_nonneg _))
  calc
    _ ≤ ∫ v in s, ‖kernel (6/5) v * F v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in s, g v := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hI.integrableOn
      change ∀ᵐ v ∂volume.restrict s, ‖kernel (6/5) v * F v‖ ≤ g v
      rw [ae_restrict_iff' hs]
      exact Filter.Eventually.of_forall fun v hv => by
        dsimp [g]
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hF v hv) (norm_nonneg _)
    _ ≤ ∫ v in {v : ℝ | N/16 < |v|}, g v :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl) hn hI.integrableOn
    _ ≤ 89 := by dsimp [g]; rw [integral_const_mul]; exact far_mass N hN

#print axioms far_integral
#print axioms far_mass
#print axioms moment_zero
#print axioms moment_half
#print axioms moment_threequarters
#print axioms tail_upper
#print axioms denom

end GBLinnikLaplaceTail
