import GBLinnikMajorAnalyticWeightedPacket
import GBLinnikMajorAnalyticWindowBounded

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticWeightedBounded
open GBLinnikMajorAnalyticWindowPacket GBLinnikMajorAnalyticAmplitudeDecay
  GBLinnikMajorAnalyticWindow GBLinnikMajorAnalyticAmplitude
  GBLinnikMajorAnalyticWindowFrozen GBLinnikMajorAnalyticLogAngle GBLinnikMajorAnalyticWindowBounded

private theorem slope_cont {a b : ℝ} (ha : 1 ≤ a) :
    ContinuousOn GBLinnikMajorAnalyticAmplitude.slope (Icc a b) := by
  unfold GBLinnikMajorAnalyticAmplitude.slope
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro u hu
  have hu' : 0 < u := by have := (Set.mem_Icc.mp hu).1; linarith
  have he := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu')
  have hE := Real.exp_pos (-u)
  exact (Real.sqrt_pos.2 (by nlinarith)).ne'

private theorem simple_ampD_bound {ε t : ℝ} (hε : |ε| ≤ 1) (ht : 1 ≤ t) (γ : ℝ) :
    ‖ampD ε γ t‖ ≤ Real.sqrt (2*Real.pi) * ((269/250:ℝ)*|γ|) := by
  have h₀ : 0 ≤ Real.sqrt (2*Real.pi) * ((269/250:ℝ)*|γ|) := by positivity
  have h₁ : Real.exp (-2*|γ| * Real.exp (-t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hh : 0 ≤ 2*|γ| * Real.exp (-t) := by positivity
      linarith)
  have h₂ : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  apply (sq_le_sq₀ (norm_nonneg _) h₀).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (ampD_sq_decay ht hε γ).trans ?_
  apply mul_le_mul
  · exact mul_le_of_le_one_right (by positivity) h₁
  · apply pow_le_pow_left₀ (by positivity) _ 2
    have hm := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (269/250:ℝ) by norm_num)
    exact mul_le_mul_of_nonneg_right (by simpa using hm) (abs_nonneg _)
  · positivity
  · positivity

set_option maxHeartbeats 1200000 in
/-- No analytic measurability assumptions remain: only the explicit finite Hadamard
row control is required for the unit-length critical-Gamma window. -/
theorem unit_window_clean {ι : Type*} (s : Finset ι) (ε : ℝ) (hε : |ε| ≤ 1)
    (freq : ι → ℝ) (c : ι → ℂ) {a : ℝ} (ha : 1 ≤ a) (B : ι → ℝ)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 4/(4+(freq i-freq j)^2)) ≤ B i) :
    let μ := (volume : Measure ℝ).restrict (Ioc a (a+1))
    l2 μ (fun x => ‖packet s ε freq c x x‖) ≤
      Real.sqrt (Real.exp 1 * (∑ i ∈ s, B i * ‖c i * amp ε (freq i) a‖^2)) +
      ∫ t, Real.sqrt (Real.exp 1 * (∑ i ∈ s, B i * ‖c i * ampD ε (freq i) t‖^2)) ∂μ := by
  intro μ
  let F (x t : ℝ) := ‖packetD s ε freq c t x‖
  have hΘ : Continuous theta := by unfold theta; fun_prop
  have hFmeas : StronglyMeasurable (fun p : ℝ × ℝ => F p.1 p.2) := by
    apply Measurable.stronglyMeasurable
    have hs : Measurable GBLinnikMajorAnalyticAmplitude.slope := by
      unfold GBLinnikMajorAnalyticAmplitude.slope
      fun_prop
    unfold F packetD
    apply Measurable.norm
    apply Finset.measurable_sum
    intro i _
    unfold ampD amp phase
    fun_prop
  have hFtri (x t : ℝ) : F x t ≤ ∑ i ∈ s, ‖c i‖*‖ampD ε (freq i) t‖ := by
    unfold F packetD
    exact (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul,phase_norm,mul_one])
  let C := ∑ i ∈ s, ‖c i‖*(Real.sqrt (2*Real.pi) * ((269/250:ℝ)*|freq i|))
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => by positivity)
  have hBound : ∀ᵐ t ∂μ, ∀ x, F x t ≤ C := by
    have hmem : ∀ᵐ t ∂μ, t ∈ Ioc a (a+1) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem] with t ht
    intro x
    apply (hFtri x t).trans
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (simple_ampD_bound hε (ha.trans ht.1.le) (freq i)) (norm_nonneg _))
  obtain ⟨hF,hH,hProd,hR⟩ := bounded_conditions (μ:=μ) (ν:=μ) F (fun _ _ => norm_nonneg _)
    hFmeas (fun t => ⟨_, fun x => hFtri x t⟩) C hC hBound
  have hm (f : ℝ → ℝ) (hf : Continuous f) : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    exact ((hf.pow 2).intervalIntegrable a (a+1)).1
  have hp (u : ℝ → ℝ) (hu : Continuous u) : Continuous (fun x => ‖packet s ε freq c (u x) x‖) := by
    unfold packet
    apply Continuous.norm
    apply continuous_finsetSum
    intro i _
    unfold amp phase
    fun_prop
  have hRV : Integrable (fun t =>
    Real.sqrt (Real.exp 1 * (∑ i ∈ s, B i * ‖c i * ampD ε (freq i) t‖^2))) μ := by
    have hcont : ContinuousOn (fun t => Real.sqrt (Real.exp 1 *
        (∑ i ∈ s, B i * ‖c i * ampD ε (freq i) t‖^2))) (Icc a (a+1)) := by
      apply ContinuousOn.sqrt
      apply ContinuousOn.mul continuousOn_const
      apply continuousOn_finsetSum
      intro i _
      have hh := slope_cont (b:=a+1) ha
      have hA : ContinuousOn (fun t : ℝ => c i * ampD ε (freq i) t) (Icc a (a+1)) := by
        unfold ampD amp
        fun_prop
      have hB' : ContinuousOn (fun _ : ℝ => B i) (Icc a (a+1)) := continuousOn_const
      exact hB'.mul (hA.norm.pow 2)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact GBLinnikMajorAnalyticWeightedPacket.unit_window_bound s ε freq c ha B hB
    (hm _ (hp id continuous_id)) (hm _ (hp (fun _ => a) continuous_const)) hF hH hProd hR hRV

end GBLinnikMajorAnalyticWeightedBounded
#print axioms GBLinnikMajorAnalyticWeightedBounded.unit_window_clean
