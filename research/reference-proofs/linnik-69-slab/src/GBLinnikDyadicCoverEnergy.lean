import GBLinnikMajorAnalyticWindow

open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicCoverEnergy
open GBLinnikMajorAnalyticWindow (l2 l2_add_le)

/-- At each point of the omitted union choose any covering arc. Overlapping
centered errors can only overcount in the sum of squares; the global
prime-power and model-tail norms are each charged just once. -/
theorem covered_l2 {ι X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    (S : X → ℂ) (a : ι → X → ℝ) (p m : X → ℝ)
    (hp₀ : ∀ x, 0≤p x) (hm₀ : ∀ x, 0≤m x)
    (hp : MemLp p 2 μ) (hm : MemLp m 2 μ)
    (ha₀ : ∀ i ∈ s, ∀ x, 0≤a i x)
    (ha : ∀ i ∈ s, Integrable (fun x => (a i x)^2) μ)
    (hcover : ∀ᵐ x ∂μ, ∃ i ∈ s, ‖S x‖≤a i x+p x+m x) :
    √(∫ x, ‖S x‖^2 ∂μ) ≤
      √(∑ i ∈ s, ∫ x, (a i x)^2 ∂μ)+l2 μ p+l2 μ m := by
  let H (x : X) := ∑ i ∈ s, (a i x)^2
  let g (x : X) := Real.sqrt (H x)
  have hH : Integrable H μ := integrable_finsetSum s ha
  have hH₀ (x : X) : 0≤H x := sum_nonneg (fun i _ => sq_nonneg (a i x))
  have hg₀ (x : X) : 0≤g x := Real.sqrt_nonneg _
  have hgsq (x : X) : (g x)^2 = H x := Real.sq_sqrt (hH₀ x)
  have hg' : Integrable (fun x => (g x)^2) μ := by simp_rw [hgsq]; exact hH
  have hgm : AEStronglyMeasurable g μ := Real.continuous_sqrt.comp_aestronglyMeasurable hH.aestronglyMeasurable
  have hg : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hgm).mpr
    simpa only [Real.norm_of_nonneg (hg₀ _)] using hg'
  have hGp : MemLp (fun x => g x+p x) 2 μ := hg.add hp
  have hi : Integrable (fun x => (g x+p x+m x)^2) μ := (hGp.add hm).integrable_sq
  have hcmp : (∫ x, ‖S x‖^2 ∂μ) ≤ ∫ x, (g x+p x+m x)^2 ∂μ := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
    filter_upwards [hcover] with x hx
    obtain ⟨i,hi,hS⟩ := hx
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hgi : a i x≤g x := Real.le_sqrt (ha₀ i hi x) (hH₀ x) |>.mpr
      (single_le_sum (fun j _ => sq_nonneg (a j x)) hi)
    exact hS.trans (add_le_add (add_le_add hgi le_rfl) le_rfl)
  have hE : l2 μ g = √(∑ i ∈ s, ∫ x, (a i x)^2 ∂μ) := by
    unfold l2
    simp_rw [hgsq]
    rw [show (∫ x, H x ∂μ) = ∑ i ∈ s, ∫ x, (a i x)^2 ∂μ from integral_finsetSum s ha]
  calc
    _ ≤ l2 μ (fun x => g x+p x+m x) := Real.sqrt_le_sqrt hcmp
    _ ≤ l2 μ (fun x => g x+p x)+l2 μ m :=
      l2_add_le (fun x => add_nonneg (hg₀ x) (hp₀ x)) hm₀ hGp hm
    _ ≤ _ := by
      rw [← hE]
      exact add_le_add (l2_add_le hg₀ hp₀ hg hp) le_rfl

#print axioms covered_l2
end GBLinnikDyadicCoverEnergy
