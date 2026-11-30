import GBLinnikMajorAnalyticCompactNormalization

open MeasureTheory Filter
namespace GBLinnikMajorAnalyticCompactQuadraticCharge
open GBLinnikMajorAnalyticWindow
noncomputable section

lemma square_diff_pointwise (x y : ℂ) :
    ‖x^2-y^2‖≤‖x-y‖^2+2*‖x-y‖*‖y‖ := by
  have he : x^2-y^2=(x-y)^2+2*(x-y)*y := by ring
  rw [he]
  refine (norm_add_le _ _).trans_eq ?_
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]

/-- Exact weighted complex square replacement with manuscript's
2*√(model·error)+error normalization. -/
theorem quadratic_charge {μ : Measure ℝ} (S M w : ℝ→ℂ)
    (hw : ∀ᵐ x ∂μ, ‖w x‖≤1)
    {C W J : ℝ} (hC : 0<C)
    (hF : MemLp (fun x => ‖S x-M x‖) 2 μ)
    (hM : MemLp (fun x => ‖M x‖) 2 μ)
    (hW : (∫ x, ‖M x‖^2 ∂μ)/C≤W)
    (hJ : √((∫ x, ‖S x-M x‖^2 ∂μ)/C)≤J) :
    ‖∫ x, w x*(S x^2-M x^2) ∂μ‖/C≤2*√W*J+J^2 := by
  let f (x : ℝ) := ‖S x-M x‖
  let g (x : ℝ) := ‖M x‖
  let A := ∫ x, (g x)^2 ∂μ
  let B := ∫ x, (f x)^2 ∂μ
  have hf : MemLp f 2 μ := hF
  have hg : MemLp g 2 μ := hM
  have fa (x : ℝ) : 0≤f x := norm_nonneg _
  have ga (x : ℝ) : 0≤g x := norm_nonneg _
  have hA : 0≤A := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0≤B := integral_nonneg (fun _ => sq_nonneg _)
  have hfc : Integrable (fun x => (f x)^2) μ := by
    simpa only [Real.norm_of_nonneg (fa _)] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hcross : Integrable (fun x => f x*g x) μ := hf.integrable_mul hg
  have hPoint : ∀ᵐ x ∂μ, ‖w x*(S x^2-M x^2)‖≤(f x)^2+2*(f x*g x) := by
    filter_upwards [hw] with x hx
    rw [norm_mul]
    have hh := mul_le_of_le_one_left (norm_nonneg (S x^2-M x^2)) hx
    exact hh.trans (by unfold f g; simpa only [mul_assoc] using square_diff_pointwise (S x) (M x))
  have h0 : ‖∫ x, w x*(S x^2-M x^2) ∂μ‖≤ B+2*√B*√A := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hfc.add (hcross.const_mul 2)) hPoint
    have h2 := holder_l2_nonneg fa ga hf hg
    have he : (∫ x, (f x)^2+2*(f x*g x) ∂μ) = B+2*(∫ x, f x*g x ∂μ) := by
      rw [integral_add hfc (hcross.const_mul 2),integral_const_mul]
    apply h1.trans
    change (∫ x, (f x)^2+2*(f x*g x) ∂μ) ≤ _
    rw [he]
    exact add_le_add le_rfl (by
      have hr := mul_le_mul_of_nonneg_left h2 (show 0≤(2:ℝ) by norm_num)
      convert hr using 1 <;> unfold l2 A B <;> ring)
  have hJ' : √(B/C)≤J := hJ
  have hW' : A/C≤W := hW
  have hJ0 : 0≤J := (Real.sqrt_nonneg _).trans hJ'
  have hh1 : B/C≤J^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hJ' 2
    rwa [Real.sq_sqrt (div_nonneg hB hC.le)] at h
  have hh2 : √(A/C)≤√W := Real.sqrt_le_sqrt hW'
  have hV : (B+2*√B*√A)/C = B/C+2*√(A/C)*√(B/C) := by
    rw [Real.sqrt_div hA,Real.sqrt_div hB,add_div]
    have hs : (√C)^2=C := Real.sq_sqrt hC.le
    field_simp [(Real.sqrt_pos.2 hC).ne', hC.ne']
    rw [hs]
    ring
  apply (div_le_div_of_nonneg_right h0 hC.le).trans
  rw [hV]
  have he := mul_le_mul (mul_le_mul_of_nonneg_left hh2 (show 0≤(2:ℝ) by norm_num)) hJ'
    (Real.sqrt_nonneg _) (by positivity : 0≤2*√W)
  linarith only [hh1,he]

end
end GBLinnikMajorAnalyticCompactQuadraticCharge
#print axioms GBLinnikMajorAnalyticCompactQuadraticCharge.quadratic_charge
