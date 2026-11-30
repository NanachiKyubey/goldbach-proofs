import GBLinnikSmallRowIntegral

open MeasureTheory Real Set
noncomputable section
namespace GBLinnikSmallRowBound
open GBLinnikSmallRowIntegral GBLinnikSmallScalar GBLinnikSmallPadNumeric
open GBLinnikSmallHShape GBLinnikSmallJoint GBLinnikWeilSmallShift
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs XiZeros

def Scale (u Y : ℝ) : ℝ := √(u*cD)*√(2*π)/(2*Real.log Y)

lemma scale_step {u U Y m z k : ℝ} (hu : 0<u) (hY : 1<Y) (hm : 0<m)
    (hU : U=2*π/(u*cD^2)) (h : m*z ≤ (Real.log Y/π)*k*√U) :
    Scale u Y*z ≤ k/(m*√cD) := by
  have hc : 0<cD := by unfold cD; positivity
  have hn := normalizer hu hU
  have hL : 0<Real.log Y := Real.log_pos hY
  have hSc : 0≤Scale u Y := by unfold Scale; positivity
  have hz := (le_div_iff₀ hm).2 (by simpa [mul_comm] using h)
  apply (mul_le_mul_of_nonneg_left hz hSc).trans_eq
  calc
    _ = (√(u*cD)*√(2*π)*√U/(2*π))*k/m := by
      unfold Scale; field_simp [hm.ne',hL.ne',Real.pi_ne_zero]
    _ = _ := by rw [hn]; ring

lemma m0_nonneg {U S : ℝ} : 0≤M0 U S := integral_nonneg (fun t => H_nonneg ..)
lemma m1_nonneg {U S : ℝ} : 0≤M1 U S := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (Set.mem_Ioi.mp ht).le (H_nonneg ..)

lemma non_row_integral {U Y L : ℝ} (hU : 290≤U) (hL : 50≤L) (hY : 1<Y) :
    let S := 3*π/(9/2)
    Integrable (fun t => pad (H (delta U)) S t*Rnon Y U L t) ∧
      (∫ t, pad (H (delta U)) S t*Rnon Y U L t) ≤
        (Real.log Y/π)*(0.614*1.6+0.022)*√U := by
  intro S
  let a : ℝ := 1/2+5.7/L
  let b : ℝ := (1/U)/L
  have hS : 0≤S := by unfold S; positivity
  have hS' : S≤2.1 := by unfold S; linarith [Real.pi_lt_d6]
  have h := affine_integral hU hS a b
  have he : (fun t => pad (H (delta U)) S t*Rnon Y U L t) =
      fun t => (Real.log Y/(2*π))*(pad (H (delta U)) S t*(a+b*|t|)) := by
    ext t
    unfold Rnon a b
    ring
  rw [he]
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul,h.2]
  have hEq : (Real.log Y/(2*π))*(2*(a*M0 U S+b*M1 U S)) =
      (Real.log Y/π)*(a*M0 U S+b*M1 U S) := by ring
  rw [hEq]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity [Real.log_pos hY])
  have hB := bounds_21 hU hS hS'
  have ha : 0≤a := by unfold a; positivity
  have hA : a≤0.614 := by
    unfold a
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤5.7)
      (by norm_num : (0:ℝ)<50) hL
    norm_num at hh ⊢
    linarith
  have hbb : 0≤b := by unfold b; positivity
  have hC := mul_le_mul hA hB.1 m0_nonneg (by norm_num : (0:ℝ)≤0.614)
  have hD := mul_le_mul_of_nonneg_left hB.2 hbb
  have hDEq : b*(1.1*U*√U)= (1.1/L)*√U := by
    unfold b; field_simp [(by linarith : U≠0),(by linarith : L≠0)]
  rw [hDEq] at hD
  have hE := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1.1) (by norm_num : (0:ℝ)<50) hL)
    (Real.sqrt_nonneg U)
  linarith only [hC,hD,hE]

theorem actual_nonprincipal_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {u U Y L : ℝ} (hu : 0<u) (hu' : u≤1/250)
    (hU : U=2*π/(u*cD^2)) (hY : 1<Y) (hL : 50≤L) (hYL : L≤Real.log Y)
    (hQ : (q:ℝ)≤u*cD*√Y) :
    Summable (fun r : zeros χ => (analyticOrderNatAt χ.LFunction r.val:ℝ)*H (delta U) |r.val.im|) ∧
    Scale u Y*(∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℝ)*H (delta U) |r.val.im|)<3/4 := by
  have hU' := small_fraction_U hu hu' hU
  have hU0 : 0≤U := by linarith
  have hD := delta_pos U
  have hD' := delta_le hU0
  have hR := non_row_integral hU' hL hY
  have ht := actual_nonprincipal_transfer χ hχ hp hGRH u U Y L hu hu' hU hY hL hYL hQ
    (H (delta U)) (H_cont hD hD') ((H_antitone hD hD').antitoneOn (Ici 0))
    (fun t _ => H_nonneg _ t) hR.1
  exact ⟨ht.1, (scale_step hu hY (by norm_num) hU (ht.2.trans hR.2)).trans_lt nonprincipal_final⟩

lemma pr_row_integral {U Y a m0 m1 : ℝ} (hU : 290≤U) (hL : 50≤Real.log Y)
    (hA : (Real.log (U+4)+47/15)/Real.log Y≤a) (ha : 0≤a)
    (h0 : M0 U 8≤m0*√U) (h1 : M1 U 8≤m1*U*√U) (h1a : 0≤m1) :
    Integrable (fun t => pad (H (delta U)) 8 t*Rprin U t) ∧
      (∫ t, pad (H (delta U)) 8 t*Rprin U t) ≤
        (Real.log Y/π)*(a*m0+m1/50)*√U := by
  let A : ℝ := Real.log (U+4)+47/15
  let b : ℝ := 1/U
  have hL0 : 0<Real.log Y := by linarith
  have hU0 : 0<U := by linarith
  have h := affine_integral hU (S:=8) (by norm_num) A b
  have he : (fun t => pad (H (delta U)) 8 t*Rprin U t) =
      fun t => (1/(2*π))*(pad (H (delta U)) 8 t*(A+b*|t|)) := by
    ext t
    unfold Rprin A b
    ring
  rw [he]
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul,h.2]
  have hEq : (1/(2*π))*(2*(A*M0 U 8+b*M1 U 8)) =
      (Real.log Y/π)*((A/Real.log Y)*M0 U 8+(b/Real.log Y)*M1 U 8) := by
    field_simp [hL0.ne',Real.pi_ne_zero] <;> ring
  rw [hEq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hC := mul_le_mul hA h0 m0_nonneg ha
  have hD := mul_le_mul_of_nonneg_left h1 (show 0≤b/Real.log Y by unfold b; positivity)
  have hDEq : (b/Real.log Y)*(m1*U*√U)=(m1/Real.log Y)*√U := by
    unfold b
    field_simp [hU0.ne',hL0.ne'] <;> ring
  rw [hDEq] at hD
  have hE := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left h1a (by norm_num : (0:ℝ)<50) hL)
    (Real.sqrt_nonneg U)
  linarith only [hC,hD,hE]

theorem actual_principal_bound (hGRH : rightNonvanishing)
    {u U Y : ℝ} (hu : 0<u) (hu' : u≤1/250)
    (hU : U=2*π/(u*cD^2)) (hY : 1<Y) (hL : 50≤Real.log Y)
    (hUY : U≤(2*π/cD)*√Y) :
    Summable (fun r : NontrivialZero => (analyticOrderNatAt riemannZeta r.val:ℝ)*H (delta U) |r.val.im|) ∧
    Scale u Y*(∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℝ)*H (delta U) |r.val.im|)<3/4 := by
  have hU' := small_fraction_U hu hu' hU
  have hD := delta_pos U
  have hD' := delta_le (by linarith : 0≤U)
  have go {k : ℝ} (hi : Integrable (fun t => pad (H (delta U)) 8 t*Rprin U t))
      (hB : (∫ t, pad (H (delta U)) 8 t*Rprin U t) ≤ (Real.log Y/π)*k*√U)
      (hk : k/((5/6:ℝ)*√cD)<3/4) :
      Summable (fun r : NontrivialZero => (analyticOrderNatAt riemannZeta r.val:ℝ)*H (delta U) |r.val.im|) ∧
      Scale u Y*(∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℝ)*H (delta U) |r.val.im|)<3/4 := by
    have ht := actual_principal_transfer hGRH U (by linarith) (H (delta U)) (H_cont hD hD')
      ((H_antitone hD hD').antitoneOn (Ici 0)) (fun t _ => H_nonneg _ t) hi
    exact ⟨ht.1,(scale_step hu hY (by norm_num) hU (ht.2.trans hB)).trans_lt hk⟩
  by_cases hMid : U≤1000000
  · have hs := bounds_8_mid hU'
    have hp := pr_row_integral hU' hL (principal_const_mid hU' hMid hL) (by norm_num)
      hs.1 hs.2 (by norm_num)
    apply go hp.1 hp.2
    convert principal_mid_final using 1 <;> norm_num
  · have hs := bounds_8_far (by linarith : 1000000≤U)
    have hp := pr_row_integral hU' hL (principal_const_far hU' hY hL hUY) (by norm_num)
      hs.1 hs.2 (by norm_num)
    apply go hp.1 hp.2
    convert principal_far_final using 1 <;> norm_num

#print axioms actual_principal_bound
#print axioms actual_nonprincipal_bound
end GBLinnikSmallRowBound
