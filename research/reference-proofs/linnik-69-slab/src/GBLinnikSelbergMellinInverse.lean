import GBLinnikSelbergMellinTransform
import GBLinnikSelbergMellinStrip
import GBLinnikSelbergMellinMeasurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Piecewise

open Set MeasureTheory Complex
noncomputable section
namespace GBLinnikSelbergMellinInverse
open GBLinnikSelbergMellinTransform GBLinnikSelbergMellinMeasurable GBLinnikSelbergMellinStrip

lemma continuous_weight {δ : ℝ} (hδ : δ≤1) : Continuous (weight δ) := by
  classical
  have hf : Continuous (GBLinnikSelbergMellinIBP.f δ) := by unfold GBLinnikSelbergMellinIBP.f; fun_prop
  have he : weight δ = (Icc (0:ℝ) (1-δ)).piecewise (GBLinnikSelbergMellinIBP.f δ) (fun _ => (0:ℂ)) := by
    funext u
    by_cases hu : u ∈ Icc (0:ℝ) (1-δ) <;> simp [weight, Set.piecewise,hu]
  rw [he]
  refine hf.piecewise (s:=Icc (0:ℝ) (1-δ)) ?_ continuous_const
  intro x hx
  rw [frontier_Icc (by linarith : 0 ≤ 1-δ)] at hx
  obtain h1 | h2 := by simpa using hx
  · subst x; exact (GBLinnikSelbergMellinIBP.endpoints δ).1
  · subst x; exact (GBLinnikSelbergMellinIBP.endpoints δ).2.1

theorem vertical_kernel_integrable {δ σ : ℝ} (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (hσ : 1/4≤σ) :
    Integrable (fun t => GBLinnikSelbergMellinIBP.mellin δ (point σ t)) := by
  have hP : Continuous (point σ) := by unfold point; fun_prop
  apply (integrable_inv_one_add_sq.const_mul (31:ℝ)).mono'
    (mellin_stronglyMeasurable hδ₁ _ hP).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    simpa only [div_eq_mul_inv] using kernel_cauchy hδ₀ hδ₁ hσ t

theorem invert {δ σ x : ℝ} (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (hσ : 1/4≤σ) (hx : 0<x) :
    mellinInv σ (GBLinnikSelbergMellinIBP.mellin δ) x = weight δ x := by
  have hline (t : ℝ) : mellin (weight δ) (point σ t) = GBLinnikSelbergMellinIBP.mellin δ (point σ t) :=
    (weight_hasMellin hδ₁ (by simp [point,mul_re]; linarith)).2
  have hv : VerticalIntegrable (mellin (weight δ)) σ := by
    change Integrable (fun t => mellin (weight δ) (point σ t))
    simp_rw [hline]
    exact vertical_kernel_integrable hδ₀ hδ₁ hσ
  have hM := (weight_hasMellin hδ₁ (s:=(σ:ℂ)) (by simpa using (show 0<σ by linarith))).1
  have h := mellinInv_mellin_eq σ (weight δ) hx hM hv (continuous_weight hδ₁).continuousAt
  change (1/(2*Real.pi):ℝ) • (∫ t : ℝ, (x:ℂ)^(-point σ t) • mellin (weight δ) (point σ t)) = _ at h
  simp_rw [hline] at h
  exact h

end GBLinnikSelbergMellinInverse
#print axioms GBLinnikSelbergMellinInverse.invert
