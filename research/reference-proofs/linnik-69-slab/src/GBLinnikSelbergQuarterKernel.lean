import Mathlib.Analysis.Real.Pi.Bounds
import GBLinnikSelbergMellinIBP
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set MeasureTheory Complex
noncomputable section
namespace GBLinnikSelbergQuarterKernel
open GBLinnikSelbergMellinIBP

lemma norm_f_le (δ u : ℝ) : ‖f δ u‖ ≤ 1 := by
  rw [f,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h (v : ℝ) : Real.sin v ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (Real.cos v)]
  exact (mul_le_mul (h _) (h _) (sq_nonneg _) (by norm_num)).trans_eq (by ring)

lemma norm_f2_le (δ u : ℝ) : ‖f2 δ u‖ ≤ 6*Real.pi^2 := by
  rw [f2,norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤2*Real.pi^2 by positivity)]
  have h (v : ℝ) : |Real.sin v ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (Real.cos v)]
  have hc (x y : ℝ) : |Real.cos x * Real.sin y ^ 2| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (Real.abs_cos_le_one x) (h y) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hs (x y : ℝ) : |Real.sin x * Real.sin y| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (Real.abs_sin_le_one x) (Real.abs_sin_le_one y) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have H := (hc (2*Real.pi*u) (Real.pi*(u+δ)))
  have H' := (hc (2*Real.pi*(u+δ)) (Real.pi*u))
  have J := hs (2*Real.pi*u) (2*Real.pi*(u+δ))
  calc
    _ ≤ 2 * Real.pi^2 * (1+1+1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (add_le_add (add_le_add H J) H')
    _ = _ := by ring

lemma moment_le_const {δ : ℝ} (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (g : ℝ → ℂ) (hg : Continuous g)
    {σ C : ℝ} (hσ : -1<σ) (hC : 0≤C) (h : ∀ u, ‖g u‖ ≤ C) :
    moment δ g σ ≤ C/(σ+1) := by
  have hb : 0≤1-δ := by linarith
  have hb' : 1-δ≤1 := by linarith
  have hp : IntervalIntegrable (fun u : ℝ => u^σ) volume 0 (1-δ) :=
    intervalIntegral.intervalIntegrable_rpow' hσ
  have hi := hp.continuousOn_mul hg.norm.continuousOn
  have hmon := intervalIntegral.integral_mono_on hb hi (hp.const_mul C)
    (fun u hu => mul_le_mul_of_nonneg_right (h u) (Real.rpow_nonneg hu.1 _))
  unfold moment
  refine hmon.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hσ),
    Real.zero_rpow (by linarith : σ+1 ≠ 0), sub_zero, ← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right (by linarith : 0 < σ+1)).mpr
  simpa using mul_le_mul_of_nonneg_left
    (Real.rpow_le_one hb hb' (by linarith : 0 ≤ σ+1)) hC

def p (t : ℝ) : ℂ := (1/4:ℝ)+(t:ℂ)*I

theorem kernel_cauchy {δ : ℝ} (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (t : ℝ) :
    ‖mellin δ (p t)‖ ≤ 31/(1+t^2) := by
  have hRe : (p t).re = 1/4 := by simp [p,mul_re]
  have hRe' : (p t+1).re = 5/4 := by simp [add_re,hRe]; norm_num
  have hIm : (p t).im = t := by simp [p,mul_im]
  have hIm' : (p t+1).im = t := by simp [add_im,hIm]
  have h := mellin_envelope hδ₁ (s:=p t) (by rw [hRe]; norm_num)
  have e0 := moment_le_const hδ₀ hδ₁ (f δ) (by unfold f; fun_prop)
    (σ:=(-3/4:ℝ)) (C:=1) (by norm_num) (by norm_num) (norm_f_le δ)
  have e2 := moment_le_const hδ₀ hδ₁ (f2 δ) (by unfold f2; fun_prop)
    (σ:=(5/4:ℝ)) (C:=6*Real.pi^2) (by norm_num) (by positivity) (norm_f2_le δ)
  have b0 : ‖mellin δ (p t)‖ ≤ 4 := by
    have he := h.trans (min_le_left _ _)
    rw [hRe,show (1/4:ℝ)-1 = -3/4 by norm_num] at he
    exact he.trans (e0.trans_eq (by norm_num))
  have b2 : ‖mellin δ (p t)‖ * t^2 ≤ 27 := by
    have he := (h.trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [hRe,show (1/4:ℝ)+1=5/4 by norm_num] at he
    have hp : 0<‖p t‖ := by
      apply norm_pos_iff.mpr
      intro hh; rw [hh,zero_re] at hRe; norm_num at hRe
    have hp' : 0<‖p t+1‖ := by
      apply norm_pos_iff.mpr
      intro hh; rw [hh,zero_re] at hRe'; norm_num at hRe'
    have hh := (le_div_iff₀ (mul_pos hp hp')).mp he
    have hP := abs_im_le_norm (p t)
    have hP' := abs_im_le_norm (p t+1)
    rw [hIm] at hP
    rw [hIm'] at hP'
    have ht : t^2 ≤ ‖p t‖*‖p t+1‖ := by
      simpa [← pow_two, sq_abs] using mul_le_mul hP hP' (abs_nonneg t) hp.le
    refine ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans hh).trans (e2.trans ?_)
    have hi := Real.pi_lt_d4
    have hpπ := Real.pi_pos
    have hi2 : Real.pi^2 ≤ (22/7:ℝ)^2 := by gcongr; linarith
    calc
      _ ≤ 6*(22/7:ℝ)^2/(5/4+1) := by gcongr
      _ ≤ _ := by norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [b0,b2]
end GBLinnikSelbergQuarterKernel
#print axioms GBLinnikSelbergQuarterKernel.kernel_cauchy
