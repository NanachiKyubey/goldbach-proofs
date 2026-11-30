import GBLinnikMajorAnalyticComplexEuler
import GBLinnikMajorAnalyticMellinStrip
import GBLinnikMajorAnalyticPoissonMoments

open Complex Set MeasureTheory Filter
open scoped Topology
namespace GBLinnikMajorAnalyticGammaLaplace
open GBLinnikMajorAnalyticComplexEuler

noncomputable section
def K (z s : ℂ) : ℂ := z^(-s)*Complex.Gamma s

theorem K_analytic (z : ℂ) (hz : 0<z.re) : AnalyticOnNhd ℂ (K z) H := by
  have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
  have hg : DifferentiableOn ℂ Complex.Gamma H := by
    intro s hs
    have hs' : 0 < s.re := hs
    exact (Complex.differentiableAt_Gamma s (fun n hn => by simp [hn] at hs'; exact (Nat.cast_nonneg (α:=ℝ) n).not_gt hs')).differentiableWithinAt
  have hOpen : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  intro s hs
  rw [show K z = (fun u : ℂ => Complex.exp (Complex.log z * (-u))) * Complex.Gamma by
    funext u; simp [K,cpow_def_of_ne_zero hz0]]
  apply AnalyticAt.mul _ (hg.analyticOnNhd hOpen s hs)
  fun_prop

lemma K_mellin {z s : ℂ} (hz : 0<z.re) (hs : 0<s.re) :
    mellin (fun t : ℝ => Complex.exp (-z*t)) s = K z s := by
  change (∫ t in Ioi (0:ℝ), g s z t) = _
  exact integral_complex hs hz

lemma K_strip {z : ℂ} (hz : 0<z.re) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ C : ℝ, 0≤C ∧ ∀ s : ℂ, a≤s.re → s.re≤b → ‖K z s‖≤C := by
  let F (x : ℝ) := Complex.exp (-z*x)
  have h0 : MellinConvergent F ((a:ℝ):ℂ) := (g_integrable (by simpa using ha) hz)
  have h1 : MellinConvergent F ((b:ℝ):ℂ) := (g_integrable (by simpa using ha.trans_le hab) hz)
  obtain ⟨C,hC,h⟩ := GBLinnikMajorAnalyticMellinStrip.mellin_strip F a b h0 h1
  refine ⟨C,hC,fun s hsa hsb => ?_⟩
  rw [← K_mellin hz (ha.trans_le hsa)]
  exact h s hsa hsb

def tilt (r φ : ℝ) : ℂ := (r:ℂ)*Complex.exp ((φ:ℂ)*I)

lemma tilt_re (r φ : ℝ) : (tilt r φ).re = r*Real.cos φ := by
  unfold tilt
  simp [mul_re,mul_im,Complex.exp_re]

lemma tilt_norm {r : ℝ} (hr : 0≤r) (φ : ℝ) : ‖tilt r φ‖=r := by
  unfold tilt
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,Complex.norm_exp_mul_I]
  simp

lemma tilt_arg {r φ : ℝ} (hr : 0<r) (hφ : |φ|<Real.pi/2) : (tilt r φ).arg=φ := by
  unfold tilt
  rw [Complex.arg_real_mul _ hr,← Complex.log_im]
  have hp := abs_lt.mp hφ
  have h := Complex.log_exp (x:=(φ:ℂ)*I) (by simp [mul_im]; linarith [Real.pi_pos])
    (by simp [mul_im]; linarith [Real.pi_pos])
  rw [h]
  simp [mul_im]

lemma tilt_positive {r φ : ℝ} (hr : 0<r) (hφ : |φ|<Real.pi/2) : 0 < (tilt r φ).re := by
  rw [tilt_re]
  exact mul_pos hr (Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ))

lemma K_ratio {z w : ℂ} (hz : z≠0) (hw : w≠0) (hSame : ‖z‖=‖w‖) (s : ℂ) :
    ‖K z s‖ = ‖K w s‖ * Real.exp ((z.arg-w.arg)*s.im) := by
  unfold K
  rw [norm_mul,norm_mul,norm_cpow_of_ne_zero hz,norm_cpow_of_ne_zero hw,hSame]
  simp only [neg_im]
  simp only [mul_neg,Real.exp_neg,div_inv_eq_mul,sub_mul,Real.exp_sub]
  field_simp [Real.exp_ne_zero]

/-- Uniform exponential decay throughout any closed strip with positive real
part. Unlike asymptotic Stirling estimates this uses just the Euler integral
tilted to either side of the input Laplace parameter. -/
theorem K_exp_strip {z : ℂ} (hz : 0<z.re) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ C d : ℝ, 0≤C ∧ 0<d ∧ ∀ s : ℂ, a≤s.re → s.re≤b →
      ‖K z s‖ ≤ C * Real.exp (-d*|s.im|) := by
  let θ := (|z.arg|+Real.pi/2)/2
  let d := θ-|z.arg|
  have hθ' := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hθ : 0 < θ ∧ θ < Real.pi/2 := by unfold θ; constructor <;> linarith [abs_nonneg z.arg,Real.pi_pos]
  have hd : 0<d := by unfold d θ; linarith
  have hz0 : z≠0 := by intro h; simpa [h] using hz
  let w := tilt ‖z‖ θ
  let u := tilt ‖z‖ (-θ)
  have hwθ : |θ|<Real.pi/2 := by rw [abs_of_pos hθ.1]; exact hθ.2
  have huθ : |-θ|<Real.pi/2 := by rw [abs_neg]; exact hwθ
  have hw := tilt_positive (norm_pos_iff.mpr hz0) hwθ
  have hu := tilt_positive (norm_pos_iff.mpr hz0) huθ
  change 0<w.re at hw
  change 0<u.re at hu
  have hw0 : w≠0 := by intro h; simpa [h] using hw
  have hu0 : u≠0 := by intro h; simpa [h] using hu
  obtain ⟨C,hC,h⟩ := K_strip hw ha hab
  obtain ⟨C',hC',h'⟩ := K_strip hu ha hab
  refine ⟨max C C',d,hC.trans (le_max_left _ _), hd,?_⟩
  have hwN : ‖z‖=‖w‖ := (tilt_norm (norm_nonneg _) _).symm
  have huN : ‖z‖=‖u‖ := (tilt_norm (norm_nonneg _) _).symm
  have hwA : w.arg=θ := tilt_arg (norm_pos_iff.mpr hz0) hwθ
  have huA : u.arg=-θ := tilt_arg (norm_pos_iff.mpr hz0) huθ
  intro s hsa hsb
  by_cases hs : 0≤s.im
  · rw [K_ratio hz0 hw0 hwN,hwA,abs_of_nonneg hs]
    exact mul_le_mul ((h s hsa hsb).trans (le_max_left _ _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold d; linarith [le_abs_self z.arg]) hs))
      (Real.exp_pos _).le (hC.trans (le_max_left _ _))
  · have hs' : s.im≤0 := le_of_not_ge hs
    rw [K_ratio hz0 hu0 huN,huA,abs_of_nonpos hs',neg_mul_neg]
    exact mul_le_mul ((h' s hsa hsb).trans (le_max_right _ _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by unfold d; linarith [neg_abs_le z.arg]) hs'))
      (Real.exp_pos _).le (hC.trans (le_max_left _ _))

lemma K_vertical_integrable {z : ℂ} (hz : 0<z.re) {σ : ℝ} (hσ : 0<σ) :
    VerticalIntegrable (K z) σ := by
  obtain ⟨C,d,hC,hd,h⟩ := K_exp_strip hz hσ (le_refl σ)
  have hm : Integrable (fun t : ℝ => C*Real.exp (-d*|t|)) := by
    have h1 := GBLinnikMajorAnalyticPoissonMoments.scale_integrable 0
      (T := 2/d) (by positivity : 0<2/d)
    have he (t : ℝ) : -2*|t/(2/d)| = -d*|t| := by
      rw [abs_div,abs_of_pos (show 0<2/d by positivity)]
      field_simp
    simpa only [GBLinnikMajorAnalyticPoissonMoments.f,pow_zero,one_mul,he] using h1.const_mul C
  have he (t : ℝ) : (σ+(t:ℂ)*I).re=σ := by simp [add_re,mul_re]
  have hi (t : ℝ) : (σ+(t:ℂ)*I).im=t := by simp [add_im,mul_im]
  have hc : Continuous (fun t : ℝ => K z (σ+(t:ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hh := K_analytic z hz (σ+(t:ℂ)*I) (by change 0 < (σ+(t:ℂ)*I).re; rwa [he])
    have hβ : ContinuousAt (fun y : ℝ => (σ:ℂ)+(y:ℂ)*I) t := by fun_prop
    exact hh.continuousAt.comp (f := fun y : ℝ => (σ:ℂ)+(y:ℂ)*I) hβ
  unfold VerticalIntegrable
  refine hm.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simpa only [hi] using h (σ+(t:ℂ)*I) (by rw [he]) (by rw [he])

/-- Mellin inversion on any positive vertical line for an arbitrary right
half-plane Laplace atom. No real-parameter restriction. -/
theorem inverse_K {z : ℂ} (hz : 0<z.re) {σ : ℝ} (hσ : 0<σ) :
    ((1/(2*Real.pi):ℝ) • ∫ t : ℝ, K z (σ+(t:ℂ)*I)) = Complex.exp (-z) := by
  let F (t : ℝ) := Complex.exp (-z*t)
  have hd : MellinConvergent F ((σ:ℝ):ℂ) := (g_integrable (by simpa using hσ) hz)
  have he (t : ℝ) : mellin F (σ+(t:ℂ)*I) = K z (σ+(t:ℂ)*I) :=
    K_mellin hz (by simpa [add_re,mul_re] using hσ)
  have hV : VerticalIntegrable (mellin F) σ := by
    unfold VerticalIntegrable
    simp_rw [he]
    exact K_vertical_integrable hz hσ
  have h := mellinInv_mellin_eq σ F (show (0:ℝ)<1 by norm_num) hd hV (by unfold F; fun_prop)
  unfold mellinInv at h
  simp_rw [he] at h
  simpa [F] using h

end
end GBLinnikMajorAnalyticGammaLaplace
#print axioms GBLinnikMajorAnalyticGammaLaplace.inverse_K
#print axioms GBLinnikMajorAnalyticGammaLaplace.K_exp_strip
