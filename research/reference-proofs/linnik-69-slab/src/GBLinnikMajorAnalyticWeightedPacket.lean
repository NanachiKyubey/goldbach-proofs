import GBLinnikMajorAnalyticWeightedFrozen
import GBLinnikMajorAnalyticWindowPacket

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticWeightedPacket
open GBLinnikMajorAnalyticWindowPacket GBLinnikMajorAnalyticWindow
  GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticWindowFrozen

/-- Finite critical-Gamma packet L² bound with the precise frozen and varying
Euclidean coefficient energies. B is the width-2 Hadamard row bound.
The purely measure-theoretic input names are exposed for reuse on weighted windows. -/
theorem unit_window_bound {ι : Type*} (s : Finset ι) (ε : ℝ)
    (freq : ι → ℝ) (c : ι → ℂ) {a : ℝ} (ha : 1 ≤ a) (B : ι → ℝ)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 4/(4+(freq i-freq j)^2)) ≤ B i) :
    let J := Ioc a (a+1)
    let μ := (volume : Measure ℝ).restrict J
    let f := fun x => ‖packet s ε freq c x x‖
    let g := fun x => ‖packet s ε freq c a x‖
    let F := fun x t => ‖packetD s ε freq c t x‖
    ∀ (_hf : MemLp f 2 μ) (_hg : MemLp g 2 μ)
    (_hF : ∀ t, MemLp (fun x => F x t) 2 μ)
    (_hH : MemLp (fun x => ∫ t, F x t ∂μ) 2 μ)
    (_hProd : Integrable (fun p : ℝ × ℝ => (∫ t, F p.1 t ∂μ)*F p.1 p.2) (μ.prod μ))
    (_hR : Integrable (fun t => l2 μ (fun x => F x t)) μ)
    (_hRV : Integrable (fun t =>
      Real.sqrt (Real.exp 1 * (∑ i ∈ s, B i * ‖c i * ampD ε (freq i) t‖^2))) μ),
    l2 μ f ≤ Real.sqrt (Real.exp 1 * (∑ i ∈ s, B i * ‖c i * amp ε (freq i) a‖^2)) +
      ∫ t, Real.sqrt (Real.exp 1 * (∑ i ∈ s, B i * ‖c i * ampD ε (freq i) t‖^2)) ∂μ := by
  intro J μ f g F hf hg hF hH hProd hR hRV
  have hμ : ∀ᵐ x ∂μ, x ∈ J := ae_restrict_mem measurableSet_Ioc
  have hdom : ∀ᵐ x ∂μ, f x ≤ g x + ∫ t, F x t ∂μ := by
    filter_upwards [hμ] with x hx
    exact pointwise_packet_bound s ε freq c ha (Ioc_subset_Icc_self hx)
  have hFrozen (coef : ι → ℂ) :
      l2 μ (fun x => ‖∑ i ∈ s, coef i * phase (-freq i) x‖) ≤
        Real.sqrt (Real.exp 1 * (∑ i ∈ s, B i * ‖coef i‖^2)) := by
    apply Real.sqrt_le_sqrt
    have hrows : ∀ i ∈ s, (∑ j ∈ s, 2*(2:ℝ)/((2:ℝ)^2+((-freq i)-(-freq j))^2)) ≤ B i := by
      intro i hi
      simpa only [show ∀ x y : ℝ, (-x-(-y))^2=(x-y)^2 from fun _ _ => by ring,
        show (2:ℝ)^2 = 4 by norm_num,show 2*(2:ℝ)=4 by norm_num] using hB i hi
    have h := GBLinnikMajorAnalyticWeightedFrozen.translated_frozen s (fun i => -freq i) coef (by norm_num : 0 < (2:ℝ))
      (by norm_num : (0:ℝ) ≤ 1/2) (a+1/2) B hrows
    have h₁ : a+1/2-1/2 = a := by ring
    have h₂ : a+1/2+1/2 = a+1 := by ring
    rw [h₁,h₂,intervalIntegral.integral_of_le (by linarith : a ≤ a+1)] at h
    norm_num at h
    exact h
  calc
    _ ≤ l2 μ g + ∫ t, l2 μ (fun x => F x t) ∂μ :=
      l2_window_packet f g F (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (fun _ _ => norm_nonneg _) hf hg hF hH hProd hR hdom
    _ ≤ _ := add_le_add (hFrozen _) (integral_mono hR hRV (fun t => hFrozen _))

end GBLinnikMajorAnalyticWeightedPacket
#print axioms GBLinnikMajorAnalyticWeightedPacket.unit_window_bound
