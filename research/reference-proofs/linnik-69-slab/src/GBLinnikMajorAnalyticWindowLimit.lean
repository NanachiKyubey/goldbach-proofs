import GBLinnikMajorAnalyticPrincipalWindow
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory Filter Set Finset
open scoped Topology
namespace GBLinnikMajorAnalyticWindowLimit
open GBLinnikMajorAnalyticWindow

theorem lp2_eq_l2 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (h : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (l2 μ (fun x => ‖f x‖)) := by
  unfold l2
  rw [h.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  norm_num [Real.sqrt_eq_rpow,Real.rpow_two]

/-- Countable spectral sums inherit a uniform finite-packet L² bound. This is
Fatou passage, not a uniform limit of derivatives or an exchange through a conditional sum. -/
theorem limit_packet {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (μ : Measure X) (A : ι → X → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ᵐ x ∂μ, Summable (fun i => A i x))
    (hf : ∀ S : Finset ι, MemLp (fun x => ∑ i ∈ S, A i x) 2 μ)
    (hb : ∀ S : Finset ι, l2 μ (fun x => ‖∑ i ∈ S, A i x‖) ≤ D) :
    MemLp (fun x => ∑' i, A i x) 2 μ ∧
      l2 μ (fun x => ‖∑' i, A i x‖) ≤ D := by
  classical
  obtain ⟨u,hu⟩ := Countable.exists_injective_nat ι
  let T (n : ℕ) : Finset ι := (range n).preimage u hu.injOn
  have hT : Tendsto T atTop atTop :=
    (tendsto_finset_preimage_atTop_atTop hu).comp tendsto_finset_range
  let f (n : ℕ) (x : X) : ℂ := ∑ i ∈ T n, A i x
  let F (x : X) : ℂ := ∑' i, A i x
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) :=
    hS.mono fun x hx => hx.hasSum.comp hT
  have hfm (n : ℕ) : AEStronglyMeasurable (f n) μ := (hf (T n)).aestronglyMeasurable
  have hFm : AEStronglyMeasurable F μ := aestronglyMeasurable_of_tendsto_ae atTop hfm hlim
  have hB (n : ℕ) : eLpNorm (f n) 2 μ ≤ ENNReal.ofReal D := by
    rw [lp2_eq_l2 (hf (T n))]
    exact ENNReal.ofReal_le_ofReal (hb (T n))
  have hFin : eLpNorm F 2 μ ≤ ENNReal.ofReal D :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hB) hfm hFm hlim
  have hLp : MemLp F 2 μ := hFin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hLp,?_⟩
  rw [lp2_eq_l2 hLp] at hFin
  exact (ENNReal.ofReal_le_ofReal_iff hD).mp hFin

end GBLinnikMajorAnalyticWindowLimit
#print axioms GBLinnikMajorAnalyticWindowLimit.limit_packet
