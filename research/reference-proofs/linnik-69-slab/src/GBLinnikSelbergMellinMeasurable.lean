import GBLinnikSelbergMellinIBP
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Complex
noncomputable section
namespace GBLinnikSelbergMellinMeasurable
open GBLinnikSelbergMellinIBP

theorem mellin_stronglyMeasurable {δ : ℝ} (hδ : δ≤1) (s : ℝ→ℂ) (hs : Continuous s) :
    StronglyMeasurable (fun t => mellin δ (s t)) := by
  classical
  have hb : 0≤1-δ := by linarith
  let U : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioc 0 (1-δ)
  let F (a : ℝ × ℝ) : ℂ := f δ a.2 * pw (s a.1 - 1) a.2
  have hF : ContinuousOn F U := by
    apply continuousOn_of_forall_continuousAt
    intro a ha
    have hpos : 0<a.2 := ((show a.2 ∈ Ioc 0 (1-δ) from ha).1)
    have hpath : Continuous (fun a : ℝ × ℝ => (a.2,s a.1-1)) := by fun_prop
    have hpow := (Complex.continuousAt_ofReal_cpow a.2 (s a.1-1) (.inr hpos.ne')).comp (f:=fun a : ℝ × ℝ => (a.2,s a.1-1)) (hpath.continuousAt (x:=a))
    have hf : Continuous (fun a : ℝ × ℝ => f δ a.2) := by unfold f; fun_prop
    exact hf.continuousAt.mul hpow
  have hU : MeasurableSet U := measurable_snd measurableSet_Ioc
  have hMF := (hF.measurable_piecewise continuousOn_const hU (g:=fun _ => (0:ℂ))).stronglyMeasurable
  have hEq : (fun t => mellin δ (s t)) = fun t => ∫ u : ℝ, U.piecewise F (fun _ => 0) (t,u) := by
    funext t
    unfold mellin
    rw [intervalIntegral.integral_of_le hb, ← integral_indicator measurableSet_Ioc]
    congr 1
  rw [hEq]
  exact StronglyMeasurable.integral_prod_right (ν:=volume) hMF
end GBLinnikSelbergMellinMeasurable
#print axioms GBLinnikSelbergMellinMeasurable.mellin_stronglyMeasurable
