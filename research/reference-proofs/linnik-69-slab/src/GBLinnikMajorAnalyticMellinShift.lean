import GBLinnikMajorAnalyticMellinPrime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Complex Set MeasureTheory Filter
open scoped Topology
namespace GBLinnikMajorAnalyticMellinShift
open GBLinnikMajorAnalyticGammaLaplace GBLinnikMajorAnalyticResidue
open GBLinnikWeilDirichletPrime

noncomputable section

/-- Exact passage through an exhausting sequence of good rectangles; unlike an
error-norm bound this retains the left-line integral and the summed residues. -/
theorem contour_limit {ι : Type*} {l : Filter ι} [NeBot l] [IsCountablyGenerated l]
    {F : ℂ → ℂ} {a b : ℝ} {lo hi : ι → ℝ} {residue : ι → ℂ} {R : ℂ}
    (hlo : Tendsto lo l atBot) (hhi : Tendsto hi l atTop)
    (ha : Integrable (fun t => F (s a t))) (hb : Integrable (fun t => F (s b t)))
    (hHR : Tendsto (fun i =>
      (∫ x : ℝ in a..b, F (s x (lo i))) - ∫ x : ℝ in a..b, F (s x (hi i))) l (𝓝 0))
    (hRes : Tendsto residue l (𝓝 R))
    (hRect : ∀ᶠ i in l, rectBoundaryIntegral F a b (lo i) (hi i) =
      2*(Real.pi:ℂ)*I*residue i) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, F (s b t)) =
      (1/(2*Real.pi):ℝ) • (∫ t : ℝ, F (s a t)) + R := by
  have hA := intervalIntegral_tendsto_integral ha hlo hhi
  have hB := intervalIntegral_tendsto_integral hb hlo hhi
  have hC := ((hA.add (hRes.const_mul (2*(Real.pi:ℂ)))).add (hHR.const_mul I))
  have he : ∫ t : ℝ, F (s b t) = (∫ t : ℝ, F (s a t)) + 2*(Real.pi:ℂ)*R := by
    apply tendsto_nhds_unique hB
    apply Tendsto.congr' _ (by simpa only [mul_zero,add_zero] using hC)
    filter_upwards [hRect] with i hi'
    exact (right_vertical_integral_of_rect hi').symm
  rw [he,smul_add]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  field_simp [Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Exponential Γ strip decay dominates every fixed polynomial horizontal
log-derivative envelope, even along a sparse sequence of good heights. -/
theorem horizontal_vanish {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    {z : ℂ} (hz : 0<z.re) {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (hu : Tendsto (fun i => |u i|) l atTop) (G : ℂ → ℂ)
    {C : ℝ} (hC : 0≤C) (n : ℕ)
    (hG : ∀ᶠ i in l, ∀ σ ∈ Icc a b, ‖G (s σ (u i))‖ ≤ C*(1+|u i|)^n) :
    Tendsto (fun i => ∫ x : ℝ in a..b, G (s x (u i))*K z (s x (u i))) l (𝓝 0) := by
  obtain ⟨A,d,hA,hd,hK⟩ := K_exp_strip hz ha hab
  have hi (σ t : ℝ) : (s σ t).im=t := by simp [s,mul_im]
  have hP : Tendsto (fun v : ℝ => (1+v)^n*Real.exp (-d*v)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) d hd).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    have hh : Tendsto (fun v : ℝ => Real.exp d*((v+1)^n*Real.exp (-d*(v+1)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,id_eq,Real.rpow_natCast,mul_zero] using h.const_mul (Real.exp d)
    convert hh using 1
    funext v
    rw [show -d*(v+1) = -d*v + -d by ring,Real.exp_add]
    rw [show Real.exp d*((v+1)^n*(Real.exp (-d*v)*Real.exp (-d))) =
      (Real.exp d * Real.exp (-d))* (v+1)^n*Real.exp (-d*v) by ring,
      ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,add_comm v 1]
  have henv : Tendsto (fun i => (b-a)*C*A*((1+|u i|)^n*Real.exp (-d*|u i|))) l (𝓝 0) :=
    by simpa only [Function.comp_def,mul_zero] using (hP.comp hu).const_mul ((b-a)*C*A)
  apply squeeze_zero_norm' _ henv
  filter_upwards [hG] with i hi'
  have hp : 0≤C*(1+|u i|)^n*A*Real.exp (-d*|u i|) := by positivity
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (f:=fun x => G (s x (u i))*K z (s x (u i)))
    (C:=C*(1+|u i|)^n*A*Real.exp (-d*|u i|))
    (by
      intro x hx
      have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab] using (uIoc_subset_uIcc hx)
      have hK' := hK (s x (u i)) (by rw [re_s]; exact hx'.1) (by rw [re_s]; exact hx'.2)
      rw [hi] at hK'
      rw [norm_mul]
      have h := mul_le_mul (hi' x hx') hK' (norm_nonneg _) (by positivity)
      convert h using 1 <;> ring)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
  convert he using 1 <;> ring

end
end GBLinnikMajorAnalyticMellinShift
#print axioms GBLinnikMajorAnalyticMellinShift.contour_limit
#print axioms GBLinnikMajorAnalyticMellinShift.horizontal_vanish
