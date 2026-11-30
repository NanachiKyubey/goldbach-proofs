import GBLinnikMajorAnalyticWindow

open MeasureTheory Filter
namespace GBLinnikMajorAnalyticCompactCauchy
open GBLinnikMajorAnalyticWindow
noncomputable section

/-- Weighted Cauchy-Schwarz for the finite mass of the exact Fourier kernel.
The weight is strictly positive, so this realizes the same scalar bound as
integral Minkowski without a double packet product integrability premise. -/
theorem weighted_Cauchy {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (K G : Y → ℂ) (h : Y → ℝ) (hh : ∀ v, 0<h v)
    (hm : AEStronglyMeasurable (fun v => ‖K v‖*h v) ν)
    (hG : AEStronglyMeasurable (fun v => ‖K v‖/h v*‖G v‖^2) ν)
    (h1 : Integrable (fun v => ‖K v‖*h v) ν)
    (h2 : Integrable (fun v => ‖K v‖/h v*‖G v‖^2) ν) :
    ‖∫ v, K v*G v ∂ν‖^2 ≤
      (∫ v, ‖K v‖*h v ∂ν)*(∫ v, ‖K v‖/h v*‖G v‖^2 ∂ν) := by
  let A (v : Y) := Real.sqrt (‖K v‖*h v)
  let B (v : Y) := Real.sqrt (‖K v‖/h v*‖G v‖^2)
  have hA (v : Y) : 0≤A v := Real.sqrt_nonneg _
  have hB (v : Y) : 0≤B v := Real.sqrt_nonneg _
  have ha (v : Y) : A v^2=‖K v‖*h v := Real.sq_sqrt (mul_nonneg (norm_nonneg _) (hh v).le)
  have hb (v : Y) : B v^2=‖K v‖/h v*‖G v‖^2 := Real.sq_sqrt (by positivity [hh v])
  have hAL : MemLp A 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hm)).2
    change Integrable (fun x => ‖A x‖^2) ν
    simp_rw [Real.norm_of_nonneg (hA _),ha]
    exact h1
  have hBL : MemLp B 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hG)).2
    change Integrable (fun x => ‖B x‖^2) ν
    simp_rw [Real.norm_of_nonneg (hB _),hb]
    exact h2
  have hmAB (v : Y) : A v*B v = ‖K v*G v‖ := by
    have hp := hh v
    apply (sq_eq_sq₀ (mul_nonneg (hA _) (hB _)) (norm_nonneg _)).mp
    rw [mul_pow,ha,hb,norm_mul,mul_pow]
    field_simp [hp.ne']
  have he := holder_l2_nonneg hA hB hAL hBL
  have h0 : ‖∫ v, K v*G v ∂ν‖ ≤ l2 ν A*l2 ν B := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [hmAB] using he
  have haI : 0≤∫ v, ‖K v‖*h v ∂ν :=
    integral_nonneg (fun v => by positivity [hh v])
  have hbI : 0≤∫ v, ‖K v‖/h v*‖G v‖^2 ∂ν :=
    integral_nonneg (fun v => by positivity [hh v])
  apply (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans_eq
  unfold l2
  simp_rw [ha,hb]
  rw [mul_pow,Real.sq_sqrt haI,Real.sq_sqrt hbI]

private theorem inner_integrable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (K G : Y → ℂ) (h : Y → ℝ) (hh : ∀ v, 0<h v)
    (hM : AEStronglyMeasurable (fun v => K v*G v) ν)
    (h1 : Integrable (fun v => ‖K v‖*h v) ν)
    (h2 : Integrable (fun v => ‖K v‖/h v*‖G v‖^2) ν) :
    Integrable (fun v => K v*G v) ν := by
  apply (h1.add h2).mono' hM
  filter_upwards [] with v
  change ‖K v*G v‖ ≤ ‖K v‖*h v+‖K v‖/h v*‖G v‖^2
  rw [norm_mul]
  calc
    _ ≤ (‖K v‖/h v)*(h v^2+‖G v‖^2) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (hh v)).2 ?_
      nlinarith only [sq_nonneg (h v-‖G v‖),mul_nonneg (norm_nonneg (K v)) (sq_nonneg (h v-‖G v‖)),
        mul_nonneg (norm_nonneg (K v)) (mul_nonneg (norm_nonneg (G v)) (hh v).le)]
    _ = _ := by field_simp [(hh v).ne']; <;> ring

/-- The shifted-slice bound yields sharp squared convolution mass. All
Fubini integrability is discharged by the same profile controlling the
individual slices; no second convolution moment is lost. -/
theorem convolution_sq_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (K : Y → ℂ) (G : X → Y → ℂ) (h : Y → ℝ) (hh : ∀ v, 0<h v)
    (hKm : Measurable K) (hHm : Measurable h)
    (hGm : Measurable (fun p : X × Y => G p.1 p.2))
    (hMass : Integrable (fun v => ‖K v‖*h v) ν)
    {A : ℝ} (hA : 0≤A)
    (hInt : ∀ v, Integrable (fun x => ‖G x v‖^2) μ)
    (hSlice : ∀ v, (∫ x, ‖G x v‖^2 ∂μ) ≤ A*(h v)^2) :
    (∀ᵐ x ∂μ, Integrable (fun v => K v*G x v) ν) ∧
    Integrable (fun x => ‖∫ v, K v*G x v ∂ν‖^2) μ ∧
    (∫ x, ‖∫ v, K v*G x v ∂ν‖^2 ∂μ) ≤
      A*(∫ v, ‖K v‖*h v ∂ν)^2 := by
  let Q (x : X) (v : Y) := (‖K v‖/h v)*‖G x v‖^2
  let M := ∫ v, ‖K v‖*h v ∂ν
  let J (x : X) := ∫ v, K v*G x v ∂ν
  have hM : 0≤M := integral_nonneg fun v => mul_nonneg (norm_nonneg _) (hh v).le
  have hQ (x : X) (v : Y) : 0≤Q x v := by
    unfold Q
    positivity [hh v]
  have hQm : Measurable (fun p : X × Y => Q p.1 p.2) := by
    unfold Q
    exact (((hKm.comp measurable_snd).norm).div (hHm.comp measurable_snd)).mul (hGm.norm.pow_const 2)
  have hQle (v : Y) : (∫ x, Q x v ∂μ) ≤ A*(‖K v‖*h v) := by
    unfold Q
    rw [integral_const_mul]
    have h := mul_le_mul_of_nonneg_left (hSlice v) (show 0≤‖K v‖/h v by positivity [hh v])
    apply h.trans_eq
    field_simp [(hh v).ne']
  have hQprod : Integrable (fun p : X × Y => Q p.1 p.2) (μ.prod ν) := by
    apply (integrable_prod_iff' hQm.aestronglyMeasurable).2
    constructor
    · apply Eventually.of_forall
      intro v
      change Integrable (fun x => Q x v) μ
      unfold Q
      exact (hInt v).const_mul _
    · have hI := (hMass.const_mul A)
      apply hI.mono' (hQm.aestronglyMeasurable.norm.prod_swap.integral_prod_right')
      apply Eventually.of_forall
      intro v
      have hEn : 0≤∫ x, ‖Q x v‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
      change ‖∫ x, ‖Q x v‖ ∂μ‖ ≤ _
      rw [Real.norm_of_nonneg hEn]
      simp_rw [Real.norm_of_nonneg (hQ _ v)]
      exact hQle v
  have hpoint : ∀ᵐ x ∂μ, ‖J x‖^2 ≤ M*(∫ v, Q x v ∂ν) := by
    filter_upwards [hQprod.prod_right_ae] with x hXi
    have hXi' : Integrable (Q x) ν := hXi
    exact weighted_Cauchy K (G x) h hh hMass.aestronglyMeasurable hXi'.aestronglyMeasurable hMass hXi'
  have hJm : AEStronglyMeasurable J μ := by
    unfold J
    exact ((hKm.comp measurable_snd).mul hGm).aestronglyMeasurable.integral_prod_right'
  have hBound : Integrable (fun x => M*(∫ v, Q x v ∂ν)) μ := hQprod.integral_prod_left.const_mul _
  have hJ : Integrable (fun x => ‖J x‖^2) μ := by
    apply hBound.mono' (hJm.norm.pow 2)
    filter_upwards [hpoint] with x hx
    change ‖‖J x‖^2‖ ≤ _
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨?_,hJ,?_⟩
  · filter_upwards [hQprod.prod_right_ae] with x hx
    exact inner_integrable K (G x) h hh
      (hKm.mul (hGm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable hMass hx
  change (∫ x, ‖J x‖^2 ∂μ) ≤ A*M^2
  calc
    _ ≤ ∫ x, M*(∫ v, Q x v ∂ν) ∂μ := integral_mono_ae hJ hBound hpoint
    _ = M*(∫ v, ∫ x, Q x v ∂μ ∂ν) := by
      rw [integral_const_mul,integral_integral_swap hQprod]
    _ ≤ M*(∫ v, A*(‖K v‖*h v) ∂ν) :=
      mul_le_mul_of_nonneg_left (integral_mono hQprod.integral_prod_right (hMass.const_mul _) hQle) hM
    _ = _ := by rw [integral_const_mul]; change M*(A*M)=A*M^2; ring

theorem convolution_sq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (K : Y → ℂ) (G : X → Y → ℂ) (h : Y → ℝ) (hh : ∀ v, 0<h v)
    (hKm : Measurable K) (hHm : Measurable h)
    (hGm : Measurable (fun p : X × Y => G p.1 p.2))
    (hMass : Integrable (fun v => ‖K v‖*h v) ν)
    {A : ℝ} (hA : 0≤A)
    (hInt : ∀ v, Integrable (fun x => ‖G x v‖^2) μ)
    (hSlice : ∀ v, (∫ x, ‖G x v‖^2 ∂μ) ≤ A*(h v)^2) :
    (∫ x, ‖∫ v, K v*G x v ∂ν‖^2 ∂μ) ≤
      A*(∫ v, ‖K v‖*h v ∂ν)^2 :=
    (convolution_sq_integrable K G h hh hKm hHm hGm hMass hA hInt hSlice).2.2

end
end GBLinnikMajorAnalyticCompactCauchy
#print axioms GBLinnikMajorAnalyticCompactCauchy.weighted_Cauchy
#print axioms GBLinnikMajorAnalyticCompactCauchy.convolution_sq
