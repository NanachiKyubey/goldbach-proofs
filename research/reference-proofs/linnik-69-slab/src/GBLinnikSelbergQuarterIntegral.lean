import GBLinnikSelbergQuarterKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set MeasureTheory Complex
noncomputable section
namespace GBLinnikSelbergQuarterIntegral
open GBLinnikSelbergQuarterKernel GBLinnikSelbergMellinIBP

def cauchy (t : ℝ) := (1+t^2)⁻¹

def tail (t : ℝ) := (Ioi (1:ℝ)).indicator (fun x => x ^ (-3/2:ℝ)) t

def cap (t : ℝ) := (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) t + tail t + tail (-t)

lemma tail_integrable : Integrable tail := by
  unfold tail
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)

lemma cap_integrable : Integrable cap := by
  apply Integrable.add (Integrable.add ?_ tail_integrable) tail_integrable.comp_neg
  apply integrable_indicator_iff measurableSet_Icc |>.mpr
  exact continuousOn_const.integrableOn_Icc

lemma cap_integral : (∫ t : ℝ, cap t) = 6 := by
  have h0 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuousOn_const.integrableOn_Icc
  have hneg : Integrable (fun t => tail (-t)) := tail_integrable.comp_neg
  calc
    (∫ t : ℝ, cap t) = (∫ t : ℝ, (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) t + tail t) +
        (∫ t : ℝ, tail (-t)) :=
      integral_add (h0.add tail_integrable) hneg
    _ = _ := ?_
  rw [integral_add h0 tail_integrable, show (∫ t : ℝ, tail (-t)) = ∫ t : ℝ, tail t from (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg ℝ).measurableEmbedding tail]
  unfold tail
  rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioi, integral_const,
    integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num [Real.volume_Icc, Real.one_rpow]

lemma sqrt_cauchy_le_cap (t : ℝ) : Real.sqrt |t| * cauchy t ≤ cap t := by
  have hc : 0 ≤ cauchy t := by unfold cauchy; positivity
  have h0 (x : ℝ) : 0≤tail x := by
    unfold tail Set.indicator
    split_ifs with h
    · exact Real.rpow_nonneg (zero_le_one.trans (show 1<x from h).le) _
    · exact le_rfl
  by_cases h : |t| ≤ 1
  · have hc1 : cauchy t≤1 := by
      unfold cauchy
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hs : Real.sqrt |t| ≤ 1 := by simpa using Real.sqrt_le_sqrt h
    unfold cap
    rw [indicator_of_mem (abs_le.mp h)]
    nlinarith [mul_le_mul hs hc1 hc (by norm_num : (0:ℝ)≤1),h0 t,h0 (-t)]
  · have h' : 1 < |t| := lt_of_not_ge h
    have hs : Real.sqrt |t| * cauchy t ≤ |t|^(-3/2:ℝ) := by
      have ht : 0 < |t| := by linarith
      have ht2 : 0 < t^2 := by rw [← sq_abs]; positivity
      unfold cauchy
      calc
        _ ≤ Real.sqrt |t| * (t^2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact inv_anti₀ ht2 (by linarith)
        _ = _ := by
          rw [Real.sqrt_eq_rpow, ← sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_neg (abs_nonneg t), ← Real.rpow_add ht]
          norm_num
    by_cases ht : 0≤t
    · have hm : t ∈ Ioi (1:ℝ) := by simpa [abs_of_nonneg ht] using h'
      calc
        _ ≤ tail t := by simpa [tail,hm,abs_of_nonneg ht] using hs
        _ ≤ _ := by
          unfold cap
          have : 0≤(Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) t := by unfold Set.indicator; split_ifs <;> norm_num
          linarith [h0 (-t)]
    · have hm : -t ∈ Ioi (1:ℝ) := by simpa [abs_of_neg (lt_of_not_ge ht)] using h'
      calc
        _ ≤ tail (-t) := by simpa [tail,hm,abs_of_neg (lt_of_not_ge ht)] using hs
        _ ≤ _ := by
          unfold cap
          have : 0≤(Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) t := by unfold Set.indicator; split_ifs <;> norm_num
          linarith [h0 t]

lemma log_add_four_le (t : ℝ) : Real.log (|t|+4) ≤ 2+2*Real.sqrt |t| := by
  have hS : 0<Real.sqrt (|t|+4) := Real.sqrt_pos.2 (by positivity)
  have h1 := Real.log_le_sub_one_of_pos hS
  rw [Real.log_sqrt (by positivity)] at h1
  have h2 : Real.sqrt (|t|+4) ≤ Real.sqrt |t| + 2 := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    nlinarith [Real.sq_sqrt (abs_nonneg t),Real.sqrt_nonneg |t|]
  linarith
theorem contour_quarter_le {N δ q : ℝ} (hN : 0<N) (hLN : 32≤Real.log N)
    (hq : 1≤q) (hqN : q≤N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (G : ℝ → ℂ)
    (hG : ∀ t, ‖G t‖ ≤ (9/2:ℝ)*(Real.log (q*(|t|+4))+1)+23)
    (hM : AEStronglyMeasurable (fun t => G t * (N:ℂ)^(p t) * mellin δ (p t)) volume) :
    (1/(2*Real.pi))*‖∫ t : ℝ, G t * (N:ℂ)^(p t) * mellin δ (p t)‖ ≤
      100*N^(1/4:ℝ)*Real.log N := by
  let A : ℝ := (9/2)*Real.log q+37
  let B : ℝ := 31*N^(1/4:ℝ)
  have hA : 0≤A := by unfold A; linarith [Real.log_nonneg hq]
  have hB : 0≤B := by unfold B; positivity
  have hG' (t : ℝ) : ‖G t‖ ≤ A+9*Real.sqrt |t| := by
    have ht := hG t
    rw [Real.log_mul (by linarith : q≠0) (by positivity : |t|+4≠0)] at ht
    unfold A
    linarith [log_add_four_le t]
  have hK (t : ℝ) : ‖G t * (N:ℂ)^(p t) * mellin δ (p t)‖ ≤ B*(A*cauchy t+9*cap t) := by
    have hRe : (p t).re = 1/4 := by simp [p,mul_re]
    have hC : 0≤cauchy t := by unfold cauchy; positivity
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN,hRe]
    calc
      _ ≤ ((A+9*Real.sqrt |t|)*N^(1/4:ℝ))*(31*cauchy t) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (hG' t) (by positivity))
        · simpa only [cauchy, div_eq_mul_inv] using kernel_cauchy hδ₀ hδ₁ t
        · exact norm_nonneg _
        · positivity
      _ = B*(A*cauchy t+9*(Real.sqrt |t| * cauchy t)) := by unfold B; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left (sqrt_cauchy_le_cap t) (by norm_num : (0:ℝ) ≤ 9)) _) hB
  have hc : Integrable cauchy := integrable_inv_one_add_sq
  have hmajor : Integrable (fun t => B*(A*cauchy t+9*cap t)) :=
    ((hc.const_mul A).add (cap_integrable.const_mul 9)).const_mul B
  have hf := hmajor.mono' hM (Filter.Eventually.of_forall hK)
  have hin := (norm_integral_le_integral_norm _).trans (integral_mono hf.norm hmajor hK)
  have hi : (∫ t : ℝ, B*(A*cauchy t+9*cap t)) = B*(A*Real.pi+54) := by
    rw [integral_const_mul, integral_add (hc.const_mul A) (cap_integrable.const_mul 9),
      integral_const_mul,integral_const_mul, cap_integral]
    change B*(A*(∫ t : ℝ, (1+t^2)⁻¹)+9*6) = _
    rw [integral_univ_inv_one_add_sq]
    ring
  rw [hi] at hin
  have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hlog := Real.log_le_log (by linarith : 0<q) hqN
  have hnum : (31:ℝ)*(A*Real.pi+54) ≤ 200*Real.pi*Real.log N := by
    have h1 : 54≤18*Real.pi := by linarith
    calc
      _ ≤ 31*(A*Real.pi+18*Real.pi) := by gcongr
      _ = Real.pi*(31*(A+18)) := by ring
      _ ≤ Real.pi*(200*Real.log N) := by
        apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
        unfold A
        linarith
      _ = _ := by ring
  rw [show 1/(2*Real.pi) = (2*Real.pi)⁻¹ by ring]
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  apply hin.trans
  unfold B
  convert mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hN.le (1/4:ℝ)) using 1 <;> ring

theorem contour_quarter_integrable {N δ q : ℝ} (hN : 0<N)
    (hq : 1≤q) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (G : ℝ → ℂ)
    (hG : ∀ t, ‖G t‖ ≤ (9/2:ℝ)*(Real.log (q*(|t|+4))+1)+23)
    (hM : AEStronglyMeasurable (fun t => G t * (N:ℂ)^(p t) * mellin δ (p t)) volume) :
    Integrable (fun t => G t * (N:ℂ)^(p t) * mellin δ (p t)) := by
  let A : ℝ := (9/2)*Real.log q+37
  let B : ℝ := 31*N^(1/4:ℝ)
  have hA : 0≤A := by unfold A; linarith [Real.log_nonneg hq]
  have hB : 0≤B := by unfold B; positivity
  have hG' (t : ℝ) : ‖G t‖ ≤ A+9*Real.sqrt |t| := by
    have ht := hG t
    rw [Real.log_mul (by linarith : q≠0) (by positivity : |t|+4≠0)] at ht
    unfold A
    linarith [log_add_four_le t]
  have hK (t : ℝ) : ‖G t * (N:ℂ)^(p t) * mellin δ (p t)‖ ≤ B*(A*cauchy t+9*cap t) := by
    have hRe : (p t).re = 1/4 := by simp [p,mul_re]
    have hC : 0≤cauchy t := by unfold cauchy; positivity
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN,hRe]
    calc
      _ ≤ ((A+9*Real.sqrt |t|)*N^(1/4:ℝ))*(31*cauchy t) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (hG' t) (by positivity))
        · simpa only [cauchy, div_eq_mul_inv] using kernel_cauchy hδ₀ hδ₁ t
        · exact norm_nonneg _
        · positivity
      _ = B*(A*cauchy t+9*(Real.sqrt |t| * cauchy t)) := by unfold B; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left (sqrt_cauchy_le_cap t) (by norm_num : (0:ℝ) ≤ 9)) _) hB
  have hc : Integrable cauchy := integrable_inv_one_add_sq
  have hmajor : Integrable (fun t => B*(A*cauchy t+9*cap t)) :=
    ((hc.const_mul A).add (cap_integrable.const_mul 9)).const_mul B
  exact hmajor.mono' hM (Filter.Eventually.of_forall hK)

end GBLinnikSelbergQuarterIntegral

#print axioms GBLinnikSelbergQuarterIntegral.contour_quarter_le
