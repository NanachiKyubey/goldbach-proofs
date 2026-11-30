import GBLinnikSelbergMainMass
open Real MeasureTheory
noncomputable section
namespace GBLinnikSelbergDiagonalMass
open GBLinnikSelbergMainMass
private lemma trig_identity (x : ℝ) :
    Real.sin x^4 = 3/8 - Real.cos (2*x)/2 + Real.cos (4*x)/8 := by
  have h1 := Real.cos_two_mul x
  have h2 := Real.cos_two_mul (2*x)
  have h3 := Real.cos_sq_add_sin_sq x
  rw [show (4:ℝ)*x=2*(2*x) by ring,h2,h1]
  nlinarith only [h3, congrArg (fun z : ℝ => z*Real.cos x^2) h3,
    congrArg (fun z : ℝ => z*Real.sin x^2) h3]

private lemma cos_nat_integral (k : ℕ) (hk : 0<k) :
    (∫ x in (0:ℝ)..1, Real.cos ((k:ℝ)*(2*π)*x))=0 := by
  let a : ℝ := (k:ℝ)*(2*π)
  have ha : 0<a := by unfold a; positivity
  have hfun (x : ℝ) : HasDerivAt (fun y : ℝ => Real.sin (a*y)/a) (Real.cos (a*x)) x := by
    have h := (((hasDerivAt_id x).const_mul a).sin).div_const a
    convert h using 1 <;> simp only [id_eq,mul_one] <;> field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) (fun x _ => hfun x)
    (show IntervalIntegrable (fun x : ℝ => Real.cos (a*x)) volume 0 1 from
      (by fun_prop : Continuous (fun x : ℝ => Real.cos (a*x))).intervalIntegrable _ _)
  change (∫ x in (0:ℝ)..1, Real.cos (a*x))=0
  rw [hi,mul_one,mul_zero,Real.sin_zero,zero_div,sub_zero]
  unfold a
  have hs : Real.sin ((k:ℝ)*(2*π)) = 0 := by
    simpa only [zero_add,Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 k
  rw [hs,zero_div]

theorem taper_zero : (∫ x in (0:ℝ)..1, taper 0 x) = 3/8 := by
  have h : taper 0 = fun u =>
      (3/8:ℝ)-Real.cos ((1:ℝ)*(2*π)*u)/2+Real.cos ((2:ℝ)*(2*π)*u)/8 := by
    funext u
    rw [show taper 0 u = Real.sin (π*u)^4 by unfold taper; simp only [add_zero]; ring,
      trig_identity]
    rw [show 2*(π*u)=(1:ℝ)*(2*π)*u by ring,show 4*(π*u)=(2:ℝ)*(2*π)*u by ring]
  have H1 := cos_nat_integral 1 (by norm_num)
  have H2 := cos_nat_integral 2 (by norm_num)
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at H1 H2
  rw [h,intervalIntegral.integral_add,intervalIntegral.integral_sub,
    intervalIntegral.integral_const,intervalIntegral.integral_div,intervalIntegral.integral_div,
    H1,H2]
  · norm_num
  · exact continuous_const.intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun u : ℝ => Real.cos (1*(2*π)*u)/2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun u : ℝ => (3/8:ℝ)-Real.cos (1*(2*π)*u)/2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun u : ℝ => Real.cos (2*(2*π)*u)/8)).intervalIntegrable _ _

end GBLinnikSelbergDiagonalMass
#print axioms GBLinnikSelbergDiagonalMass.taper_zero
