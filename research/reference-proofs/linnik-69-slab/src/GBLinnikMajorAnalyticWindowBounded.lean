import GBLinnikMajorAnalyticAmplitudeDecay

open MeasureTheory
namespace GBLinnikMajorAnalyticWindowBounded
open GBLinnikMajorAnalyticWindow

/-- Measure-theoretic conditions used by the L² window lemma, discharged simultaneously
for bounded kernels on finite rectangles. -/
theorem bounded_conditions {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : X → Y → ℝ) (hF₀ : ∀ x y, 0 ≤ F x y)
    (hFmeas : StronglyMeasurable (fun p : X × Y => F p.1 p.2))
    (hpoint : ∀ y, ∃ C : ℝ, ∀ x, F x y ≤ C)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ᵐ y ∂ν, ∀ x, F x y ≤ C) :
    (∀ y, MemLp (fun x => F x y) 2 μ) ∧
    MemLp (fun x => ∫ y, F x y ∂ν) 2 μ ∧
    Integrable (fun p : X × Y => (∫ v, F p.1 v ∂ν) * F p.1 p.2) (μ.prod ν) ∧
    Integrable (fun y => l2 μ (fun x => F x y)) ν := by
  let H (x : X) := ∫ y, F x y ∂ν
  have hHm : StronglyMeasurable H := hFmeas.integral_prod_right'
  have hFm (x : X) : StronglyMeasurable (fun y => F x y) :=
    hFmeas.comp_measurable (measurable_const.prodMk measurable_id)
  have hFx (y : Y) : StronglyMeasurable (fun x => F x y) :=
    hFmeas.comp_measurable (measurable_id.prodMk measurable_const)
  have hH₀ (x : X) : 0 ≤ H x := integral_nonneg (hF₀ x)
  have hHB (x : X) : H x ≤ ν.real Set.univ * C := by
    have hI : Integrable (fun y => F x y) ν := (MemLp.of_bound (p:=1)
      (hFm x).aestronglyMeasurable C (hbound.mono (fun y hy => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hF₀ x y)]
        exact hy x))).integrable (by simp)
    change H x ≤ ν.real Set.univ • C
    rw [← integral_const]
    exact integral_mono_ae hI (integrable_const C) (hbound.mono fun y hy => hy x)
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    obtain ⟨A,hA⟩ := hpoint y
    apply MemLp.of_bound (hFx y).aestronglyMeasurable A
    exact ae_of_all μ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hF₀ x y)]; exact hA x
  · apply MemLp.of_bound hHm.aestronglyMeasurable (ν.real Set.univ * C)
    exact ae_of_all μ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hH₀ x)]; exact hHB x
  · have hM := (hHm.comp_measurable measurable_fst).mul hFmeas
    rw [← memLp_one_iff_integrable]
    apply MemLp.of_bound hM.aestronglyMeasurable (ν.real Set.univ * C * C)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hM.norm.measurable measurable_const)).mpr
    exact ae_of_all μ fun x => hbound.mono fun y hy => by
        change ‖H x * F x y‖ ≤ ν.real Set.univ * C * C
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hH₀ x) (hF₀ x y))]
        exact mul_le_mul (hHB x) (hy x) (hF₀ x y) (mul_nonneg ENNReal.toReal_nonneg hC)
  · have hLm : StronglyMeasurable (fun y => l2 μ (fun x => F x y)) := by
      have hM : StronglyMeasurable (fun p : X × Y => F p.1 p.2 ^ 2) :=
        hFmeas.pow 2
      exact Real.continuous_sqrt.comp_stronglyMeasurable hM.integral_prod_left'
    rw [← memLp_one_iff_integrable]
    apply MemLp.of_bound hLm.aestronglyMeasurable (Real.sqrt (μ.real Set.univ * C^2))
    filter_upwards [hbound] with y hy
    unfold l2
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    change (∫ x, F x y ^ 2 ∂μ) ≤ μ.real Set.univ • C^2
    rw [← integral_const]
    have hsI : Integrable (fun x => F x y ^ 2) μ := (MemLp.of_bound (p:=1)
      ((hFx y).pow 2).aestronglyMeasurable (C^2) (ae_of_all μ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hF₀ x y) (hy x) 2)).integrable (by simp)
    exact integral_mono hsI (integrable_const _) (fun x => pow_le_pow_left₀ (hF₀ x y) (hy x) 2)

end GBLinnikMajorAnalyticWindowBounded

#print axioms GBLinnikMajorAnalyticWindowBounded.bounded_conditions

open Finset Set
namespace GBLinnikMajorAnalyticWindowBounded
open GBLinnikMajorAnalyticWindowPacket GBLinnikMajorAnalyticAmplitudeDecay
  GBLinnikMajorAnalyticWindow GBLinnikMajorAnalyticAmplitude
  GBLinnikMajorAnalyticWindowFrozen GBLinnikMajorAnalyticLogAngle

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

/-- No analytic measurability assumptions remain: only the explicit finite Hadamard
row control is required for the unit-length critical-Gamma window. -/
theorem unit_window_clean {ι : Type*} (s : Finset ι) (ε : ℝ) (hε : |ε| ≤ 1)
    (freq : ι → ℝ) (c : ι → ℂ) {a : ℝ} (ha : 1 ≤ a) (B : ℝ)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 4/(4+(freq i-freq j)^2)) ≤ B) :
    let μ := (volume : Measure ℝ).restrict (Ioc a (a+1))
    l2 μ (fun x => ‖packet s ε freq c x x‖) ≤
      Real.sqrt (Real.exp 1 * (B * ∑ i ∈ s, ‖c i * amp ε (freq i) a‖^2)) +
      ∫ t, Real.sqrt (Real.exp 1 * (B * ∑ i ∈ s, ‖c i * ampD ε (freq i) t‖^2)) ∂μ := by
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
    Real.sqrt (Real.exp 1 * (B * ∑ i ∈ s, ‖c i * ampD ε (freq i) t‖^2))) μ := by
    have hcont : ContinuousOn (fun t => Real.sqrt (Real.exp 1 *
        (B * ∑ i ∈ s, ‖c i * ampD ε (freq i) t‖^2))) (Icc a (a+1)) := by
      apply ContinuousOn.sqrt
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.mul continuousOn_const
      apply continuousOn_finsetSum
      intro i _
      have hh := slope_cont (b:=a+1) ha
      unfold ampD amp
      fun_prop
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact unit_window_bound s ε freq c ha B hB
    (hm _ (hp id continuous_id)) (hm _ (hp (fun _ => a) continuous_const)) hF hH hProd hR hRV

end GBLinnikMajorAnalyticWindowBounded

#print axioms GBLinnikMajorAnalyticWindowBounded.unit_window_clean
