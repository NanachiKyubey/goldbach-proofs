import GBLinnikMajorAnalyticCompactCorrections
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactArcTriangle
open GBLinnikMajorAnalyticWindow

noncomputable section

local instance {ι : Type*} : MeasurableSpace ι := ⊤
local instance {ι : Type*} : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩

/-- Sharp Minkowski put directly in the finite numerator / Lebesgue β product. -/
theorem arc_triangle {ι : Type*} (s : Finset ι) {L : ℝ} (hL : 0≤L)
    (F G : ι → ℝ → ℂ)
    (hF : ∀ a, Continuous (F a)) (hG : ∀ a, Continuous (G a)) :
    √(∫ β in -L..L, ∑ a ∈ s, ‖F a β+G a β‖^2) ≤
      √(∫ β in -L..L, ∑ a ∈ s, ‖F a β‖^2) +
      √(∫ β in -L..L, ∑ a ∈ s, ‖G a β‖^2) := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ioc (-L) L)
  let I := ↥s
  let ν : Measure I := .count
  let hf : I×ℝ → ℝ := fun p => ‖F p.1.val p.2‖
  let hg : I×ℝ → ℝ := fun p => ‖G p.1.val p.2‖
  let hs : I×ℝ → ℝ := fun p => ‖F p.1.val p.2+G p.1.val p.2‖
  have hL' : -L≤L := by linarith
  have hmeas (B : I → ℝ → ℝ) (hB : ∀ a, Continuous (B a)) :
      Measurable (fun p : I×ℝ => B p.1 p.2) := by
    apply measurable_from_prod_countable_right
    exact fun a => (hB a).measurable
  have hf0 : ∀ p, 0≤hf p := fun _ => norm_nonneg _
  have hg0 : ∀ p, 0≤hg p := fun _ => norm_nonneg _
  have hs0 : ∀ p, 0≤hs p := fun _ => norm_nonneg _
  have hF' (a : I) : Continuous (fun β => hf (a,β)) := (hF a.val).norm
  have hG' (a : I) : Continuous (fun β => hg (a,β)) := (hG a.val).norm
  have hS' (a : I) : Continuous (fun β => hs (a,β)) := ((hF a.val).add (hG a.val)).norm
  have hL2 (B : I×ℝ → ℝ) (hB : ∀ a, Continuous (fun β => B (a,β))) :
      Integrable (fun p => (B p)^2) (ν.prod μ) := by
    apply (integrable_prod_iff ((hmeas (fun a β => (B (a,β))^2) fun a => (hB a).pow 2).aestronglyMeasurable)).2
    refine ⟨ae_of_all _ (fun a => ?_),?_⟩
    · exact ((hB a).pow 2 |>.intervalIntegrable (μ:=volume) (-L) L).1
    · exact (integrable_count_iff.mpr Summable.of_finite)
  have hL2' (B : I×ℝ → ℝ) (hB : ∀ a, Continuous (fun β => B (a,β))) (hB0 : ∀ p, 0≤B p) :
      MemLp B 2 (ν.prod μ) := by
    have hm := (hmeas (fun a β => B (a,β)) hB).aestronglyMeasurable (μ:=ν.prod μ)
    apply (memLp_two_iff_integrable_sq_norm hm).2
    simpa only [Real.norm_of_nonneg (hB0 _)] using hL2 B hB
  have h := l2_add_le hf0 hg0 (hL2' hf hF' hf0) (hL2' hg hG' hg0)
  have hT : l2 (ν.prod μ) hs ≤ l2 (ν.prod μ) (fun p => hf p+hg p) := by
    unfold l2
    apply Real.sqrt_le_sqrt
    apply integral_mono (hL2 hs hS') (hL2 _ (fun a => (hF' a).add (hG' a)))
    intro p
    exact pow_le_pow_left₀ (hs0 p) (norm_add_le _ _) 2
  have hEq (B : ι → ℝ → ℝ) (hB : ∀ a, Continuous (B a)) :
      l2 (ν.prod μ) (fun p => B p.1.val p.2) =
        √(∫ β in -L..L, ∑ a ∈ s, (B a β)^2) := by
    unfold l2
    rw [intervalIntegral.integral_of_le hL']
    have hh := hL2 (fun p => B p.1.val p.2) (fun a => hB a.val)
    rw [integral_prod_symm _ hh]
    simp only [ν,integral_count]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun β => Finset.sum_coe_sort s (fun a => (B a β)^2))
  have H := hT.trans h
  rw [hEq (fun a β => ‖F a β+G a β‖) (fun a => ((hF a).add (hG a)).norm),
    hEq (fun a β => ‖F a β‖) (fun a => (hF a).norm),
    hEq (fun a β => ‖G a β‖) (fun a => (hG a).norm)] at H
  exact H

end
end GBLinnikMajorAnalyticCompactArcTriangle
#print axioms GBLinnikMajorAnalyticCompactArcTriangle.arc_triangle
