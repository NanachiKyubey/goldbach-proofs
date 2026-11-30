import GBLinnikPolygonDirectionWeights
import GBLinnikTransferChernoff
open MeasureTheory Set
namespace GBLinnikPolygon.Batch
open Enclosure GBLinnikWeights GBLinnikCircle GBLinnikSlabs

noncomputable def directionValue (N : ℕ) (r : Layer) (q : Fin 28) (t : ℝ) : ℝ :=
  let z := shiftSpectrum (slab N) t
  eval (r.hs q).real ⟨z.re,z.im⟩

theorem directionValue_cont (N : ℕ) (r : Layer) (q : Fin 28) :
    Continuous (directionValue N r q) := by
  have hc := shiftSpectrum_cont (slab N)
  unfold directionValue eval
  simp only
  fun_prop

theorem directionBad_open (N : ℕ) (r : Layer) (q : Fin 28) :
    IsOpen (directionBad N r q) :=
  isOpen_lt continuous_const (directionValue_cont N r q)

/-- Hook a true exponential-moment certificate on the actual shifted minor
measure into precisely the directional hypothesis of the polygon consumer. -/
theorem direction_probability_of_moment (N : ℕ) (r : Layer) (q : Fin 28)
    (L : ℝ) (M : Set ℝ) (T U ε : ℝ) (hT : 0 < T)
    (hmom : ∫ t in Ioc (-L) (1-L) \ M,
      Real.exp (T * directionValue N r q t) ≤ U)
    (hcoeff : U * Real.exp (-T*(r.hs q).real.c) ≤ ε * probabilityWeight q) :
    (volume ((Ioc (-L) (1-L) \ M) ∩ directionBad N r q)).toReal ≤ ε * probabilityWeight q := by
  let I := Ioc (-L) (1-L) \ M
  let μ := volume.restrict I
  have hr : (OddPeriod.measure L).restrict I = μ :=
    Measure.restrict_restrict_of_subset sdiff_subset
  let hfin : IsFiniteMeasure μ := hr ▸ inferInstance
  have hc : Continuous (fun t => Real.exp (T * directionValue N r q t)) :=
    Real.continuous_exp.comp (continuous_const.mul (directionValue_cont N r q))
  have hi₀ : Integrable (fun t => Real.exp (T * directionValue N r q t))
      (OddPeriod.measure L) := (hc.intervalIntegrable (-L) (1-L)).1
  have hi : Integrable (fun t => Real.exp (T * directionValue N r q t)) μ :=
    hi₀.mono_measure (hr ▸ Measure.restrict_le_self)
  have h := GBLinnikTransfer.chernoff μ (directionValue N r q) T (r.hs q).real.c U hT hi hmom
  have hg : directionBad N r q ⊆ {x | (r.hs q).real.c ≤ directionValue N r q x} := by
    intro x hx
    change (r.hs q).real.c < directionValue N r q x at hx
    exact le_of_lt hx
  have hh := (measureReal_mono (μ:=μ) hg).trans (h.trans hcoeff)
  simpa [measureReal_def,μ,Measure.restrict_apply (directionBad_open N r q).measurableSet,
    Set.inter_comm] using hh
end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.direction_probability_of_moment
