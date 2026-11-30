import GBLinnikMajorAnalyticResidue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Gamma

open Complex Set MeasureTheory Filter
open scoped Topology
namespace GBLinnikMajorAnalyticComplexEuler
noncomputable section

def H : Set ℂ := {z | 0 < z.re}
def g (s z : ℂ) (t : ℝ) : ℂ := (t:ℂ)^(s-1)*Complex.exp (-z*t)
def gd (s z : ℂ) (t : ℝ) : ℂ := (t:ℂ)^(s-1)*((-t:ℂ)*Complex.exp (-z*t))

private lemma g_cont (s z : ℂ) : ContinuousOn (g s z) (Ioi 0) := by
  intro t ht
  have h := (continuous_ofReal.continuousAt (x:=t)).cpow (continuousAt_const (y:=s-1))
    (by exact ofReal_mem_slitPlane.mpr ht)
  apply ContinuousAt.continuousWithinAt
  exact h.mul (by fun_prop)

private lemma g_norm {s z : ℂ} {t : ℝ} (ht : 0<t) :
    ‖g s z t‖ = t^(s.re-1)*Real.exp (-z.re*t) := by
  unfold g
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos ht,sub_re,one_re,norm_exp]
  simp [mul_re,neg_re,neg_im]

private lemma gd_norm {s z : ℂ} {t : ℝ} (ht : 0<t) :
    ‖gd s z t‖ = t^s.re*Real.exp (-z.re*t) := by
  unfold gd
  rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos ht,sub_re,one_re,
    norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,norm_exp]
  simp only [mul_re,ofReal_re,ofReal_im,neg_re,mul_zero,sub_zero]
  rw [← mul_assoc]
  congr 1
  calc
    _ = t^(s.re-1)*t^(1:ℝ) := by simp
    _ = _ := by rw [← Real.rpow_add ht,sub_add_cancel]

private lemma shaped_integrable {a c : ℝ} (ha : -1<a) (hc : 0<c) :
    IntegrableOn (fun t : ℝ => t^a*Real.exp (-c*t)) (Ioi 0) := by
  simpa only [Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=a) (p:=1) ha (by norm_num) hc)

theorem g_integrable {s z : ℂ} (hs : 0<s.re) (hz : 0<z.re) :
    IntegrableOn (g s z) (Ioi 0) := by
  apply Integrable.mono' (shaped_integrable (a:=s.re-1) (by linarith) hz)
    ((g_cont s z).aestronglyMeasurable measurableSet_Ioi)
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (g_norm ht).le

lemma g_deriv (s z : ℂ) (t : ℝ) : HasDerivAt (fun x => g s x t) (gd s z t) z := by
  unfold g gd
  have hd := (((hasDerivAt_id z).neg.mul_const (t:ℂ)).cexp).const_mul ((t:ℂ)^(s-1))
  convert hd using 1 <;> simp [mul_comm]

lemma integral_differentiable {s : ℂ} (hs : 0<s.re) :
    DifferentiableOn ℂ (fun z => ∫ t in Ioi (0:ℝ), g s z t) H := by
  intro z hz
  have hz' : 0<z.re := hz
  let U := Metric.ball z (z.re/2)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hU : U ∈ 𝓝 z := Metric.ball_mem_nhds _ (by positivity)
  have hRe (w : ℂ) (hw : w∈U) : z.re/2 ≤ w.re := by
    have hnorm := Complex.abs_re_le_norm (w-z)
    have hdist : ‖w-z‖ < z.re/2 := by simpa [U,Metric.mem_ball,dist_eq_norm] using hw
    have hb := neg_abs_le (w-z).re
    simp only [sub_re] at hnorm hb
    linarith
  have hmeas (w : ℂ) : AEStronglyMeasurable (g s w) μ :=
    (g_cont s w).aestronglyMeasurable measurableSet_Ioi
  have hdmeas : AEStronglyMeasurable (gd s z) μ := by
    have heq : gd s z = (fun t : ℝ => (-t:ℂ)) * g s z := by
      funext t; unfold gd g; simp; ring
    rw [heq]
    exact (by fun_prop : Continuous (fun t : ℝ => (-t:ℂ))).aestronglyMeasurable.mul (hmeas z)
  have hBound : ∀ᵐ t ∂μ, ∀ w ∈ U, ‖gd s w t‖ ≤ t^s.re*Real.exp (-(z.re/2)*t) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro t ht w hw
    rw [gd_norm ht]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hRe w hw)) ht.le
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=g s) (F':=gd s)
    hU (Eventually.of_forall hmeas) (g_integrable hs hz') hdmeas hBound
    (shaped_integrable (show -1<s.re by linarith) (show 0<z.re/2 by positivity))
    (Eventually.of_forall fun t w _ => g_deriv s w t)
  exact hd.2.differentiableAt.differentiableWithinAt

private lemma cpow_eval_on_real {r : ℝ} (hr : 0<r) (s : ℂ) :
    ((1 / r:ℂ)^s) = (r:ℂ)^(-s) := by
  have hn : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [one_div,cpow_def_of_ne_zero (inv_ne_zero hn),cpow_def_of_ne_zero hn,
    ← ofReal_inv,← Complex.ofReal_log (inv_nonneg.mpr hr.le),Real.log_inv,
    Complex.ofReal_neg,← Complex.ofReal_log hr.le]
  ring_nf

theorem integral_pos_real {s : ℂ} (hs : 0<s.re) {r : ℝ} (hr : 0<r) :
    (∫ t in Ioi (0:ℝ), g s (r:ℂ) t) = (r:ℂ)^(-s)*Complex.Gamma s := by
  unfold g
  simpa only [neg_mul,cpow_eval_on_real hr] using Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr

private theorem frequently_pos_real : ∃ᶠ u : ℂ in 𝓝[≠] (1:ℂ), ∃ r : ℝ, 0<r ∧ u=(r:ℂ) := by
  let u (n : ℕ) : ℂ := ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hpos (n : ℕ) : 0 < (1 + 1 / ((n : ℝ) + 1) : ℝ) := by positivity
  have htend : Tendsto u atTop (𝓝 (1:ℂ)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hr : Tendsto (fun n : ℕ => 1+1/((n:ℝ)+1)) atTop (𝓝 (1:ℝ)) := by
      simpa using hc.add h0
    simpa [u,Function.comp_def] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp hr
  have hne : ∀ n : ℕ, u n ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    intro n
    simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have h' : (1 : ℝ) + 1 / ((n : ℝ) + 1) = 1 := by exact_mod_cast h
    linarith [show (0:ℝ)<1/((n:ℝ)+1) by positivity]
  have hw : Tendsto u atTop (𝓝[≠] (1:ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend (Eventually.of_forall hne)
  exact hw.frequently (Frequently.of_forall fun n => ⟨_,hpos n,rfl⟩)

/-- Euler's Gamma integral with a genuinely complex Laplace parameter, throughout
the open right half-plane. The proof differentiates under the integral and
continues the positive-real scaling identity. -/
theorem integral_complex {s z : ℂ} (hs : 0<s.re) (hz : 0<z.re) :
    (∫ t in Ioi (0:ℝ), g s z t) = z^(-s)*Complex.Gamma s := by
  have hOpen : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hp : IsPreconnected H := (convex_halfSpace_re_gt 0).isPreconnected
  have hA := (integral_differentiable hs).analyticOnNhd hOpen
  have hB : AnalyticOnNhd ℂ (fun x : ℂ => x^(-s)*Complex.Gamma s) H := by
    intro w hw
    have hs' : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hw)
    exact ((analyticAt_id.cpow analyticAt_const hs').mul analyticAt_const)
  apply hA.eqOn_of_preconnected_of_frequently_eq hB hp (by simp [H] : (1:ℂ)∈H) _ hz
  exact frequently_pos_real.mono fun u ⟨r,hr,he⟩ => he ▸ integral_pos_real hs hr

end
end GBLinnikMajorAnalyticComplexEuler
#print axioms GBLinnikMajorAnalyticComplexEuler.integral_complex
