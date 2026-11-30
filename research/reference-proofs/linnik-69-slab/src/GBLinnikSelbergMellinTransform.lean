import GBLinnikSelbergMellinIBP
import Mathlib.Analysis.MellinInversion

open MeasureTheory Set
noncomputable section
namespace GBLinnikSelbergMellinTransform
open GBLinnikSelbergMellinIBP hiding mellin

def weight (δ : ℝ) : ℝ → ℂ := (Icc (0:ℝ) (1-δ)).indicator (f δ)

theorem weight_hasMellin {δ : ℝ} (hδ : δ≤1) {s : ℂ} (hs : 0<s.re) :
    HasMellin (weight δ) s (GBLinnikSelbergMellinIBP.mellin δ s) := by
  have hb : 0≤1-δ := by linarith
  have hpow : IntervalIntegrable (pw (s-1)) volume 0 (1-δ) := by
    apply intervalIntegral.intervalIntegrable_cpow'
    simpa [Complex.sub_re] using (show -1 < s.re - 1 by linarith)
  have hf : Continuous (f δ) := by unfold f; fun_prop
  have hI : IntervalIntegrable (fun u => f δ u * pw (s-1) u) volume 0 (1-δ) :=
    hpow.continuousOn_mul hf.continuousOn
  have heq : EqOn (fun u : ℝ => (u:ℂ)^(s-1) • weight δ u)
      ((Ioc (0:ℝ) (1-δ)).indicator fun u => f δ u * pw (s-1) u) (Ioi 0) := by
    intro u hu
    by_cases hle : u≤1-δ
    · have h1 : u∈Icc (0:ℝ) (1-δ) := ⟨(show 0<u from hu).le,hle⟩
      have h2 : u∈Ioc (0:ℝ) (1-δ) := ⟨hu,hle⟩
      simp [weight, h1,h2,pw,smul_eq_mul,mul_comm]
    · simp [weight, hle, mem_Icc,mem_Ioc]
  refine ⟨(integrableOn_congr_fun heq measurableSet_Ioi).mpr ?_, ?_⟩
  · rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet]
    simpa only [inter_eq_left.mpr (show Ioc (0:ℝ) (1-δ) ⊆ Ioi 0 from fun _ h => h.1)] using hI.1
  · unfold _root_.mellin GBLinnikSelbergMellinIBP.mellin
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0:ℝ) (1-δ) ⊆ Ioi 0 from fun _ h => h.1),
      intervalIntegral.integral_of_le hb]

end GBLinnikSelbergMellinTransform
#print axioms GBLinnikSelbergMellinTransform.weight_hasMellin
