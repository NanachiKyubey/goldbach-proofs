import GBLinnikQuarterArcGauss
import GBLinnikSmallPhysicalCombined
import GBLinnikMinorGaussTotal
import GBLinnikMinorNonunitLaplace

open Real Complex Finset
open scoped BigOperators ArithmeticFunction
noncomputable section
namespace GBLinnikMinorSpectralDecomposition
open GBLinnikQuarterArcAveraged
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikE2SignedGamma (Z Z_re)
open GBLinnikWeilDirichletPrime (c)
open GBLinnikMajorAnalyticContourPrincipalData (chi)
open GBLinnikMinorGaussTotal GBLinnikMinorConjugateGeneral XiZeros
open GBLinnikMinorNonunitLaplace

def primitiveFull {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n:ℂ)*Complex.exp (-(z*(n:ℂ))) *
    χ.primitiveCharacter (n : ZMod χ.conductor)

def primitiveShift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∑' n : ℕ, c χ.primitiveCharacter n*Complex.exp (-((n+1:ℕ):ℂ)*z)

def zetaResidue (z : ℂ) : ℂ :=
  ∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*K z r.val

theorem primitiveFull_eq_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) : primitiveFull χ z = primitiveShift χ z := by
  let r := Real.exp (-z.re)
  let f (n : ℕ) := (ArithmeticFunction.vonMangoldt n:ℂ)*Complex.exp (-(z*(n:ℂ))) *
    χ.primitiveCharacter (n : ZMod χ.conductor)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hf : Summable f := by
    apply hs.of_norm_bounded
    intro n
    have hE : (-(z*(n:ℂ))).re=(n:ℝ)*(-z.re) := by simp [Complex.mul_re]; ring
    simp only [f,norm_mul,Complex.norm_real,Complex.norm_exp,Real.norm_of_nonneg
      ArithmeticFunction.vonMangoldt_nonneg]
    rw [hE,Real.exp_nat_mul]
    have hn := mul_le_mul_of_nonneg_right (vonMangoldt_le_nat n) (pow_nonneg (Real.exp_nonneg (-z.re)) n)
    exact (mul_le_of_le_one_right (by positivity) (χ.primitiveCharacter.norm_le_one _)).trans hn
  change ∑' n, f n = _
  rw [hf.tsum_eq_zero_add]
  have h0 : f 0 = 0 := by simp [f]
  rw [h0,zero_add]
  apply tsum_congr
  intro n
  unfold f c
  push_cast
  ring

theorem principal_formula {q : ℕ} [NeZero q] {Y w : ℝ} (hY : 0 < Y) :
    primitiveFull (1 : DirichletCharacter ℂ q) (Z Y⁻¹ w) =
      K (Z Y⁻¹ w) 1 - zetaResidue (Z Y⁻¹ w) + GBLinnikQuarterArcAveraged.residual (1 : DirichletCharacter ℂ q) Y w := by
  rw [primitiveFull_eq_shift _ (by rw [Z_re]; positivity),GBLinnikQuarterArcAveraged.residual,if_pos rfl]
  let z := Z Y⁻¹ w
  let S := ∑' n : ℕ, c chi n * Complex.exp (-((n+1:ℕ):ℂ)*z)
  let R := zetaResidue z
  have hs : primitiveShift (1 : DirichletCharacter ℂ q) z = S := by
    unfold primitiveShift S
    apply tsum_congr
    intro n
    rw [DirichletCharacter.primitiveCharacter_one]
    have hh (d : ℕ) (hd : d=1) : c (1 : DirichletCharacter ℂ d) n = c chi n := by
      subst d
      rfl
    rw [hh _ DirichletCharacter.conductor_one]
  change primitiveShift (1 : DirichletCharacter ℂ q) z = K z 1 - R + (S - K z 1 + R)
  rw [hs]
  ring

theorem nonprincipal_formula {q : ℕ} [NeZero q] (χ : Nonprincipal q)
    {Y w : ℝ} (hY : 0 < Y) :
    primitiveFull χ.val (Z Y⁻¹ w) =
      GBLinnikQuarterArcAveraged.residual χ.val Y w - nonprincipalResidue χ Y⁻¹ w := by
  rw [primitiveFull_eq_shift _ (by rw [Z_re]; positivity),GBLinnikQuarterArcAveraged.residual,if_neg χ.property]
  have he := nonprincipalResidue_eq_primitive χ Y⁻¹ w
  rw [he]
  unfold primitiveShift actualResidue
  ring

open GBLinnikSmallPhysicalCombined

theorem normalized_decomposition {q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    {Y w : ℝ} (hY : 0 < Y) :
    let z := Z Y⁻¹ w
    let A := fun χ : DirichletCharacter ℂ q => gaussSum χ⁻¹ ψ
    (∑ χ, A χ * primitiveFull χ z)/(q.totient:ℂ) =
      (A 1/(q.totient:ℂ))*K z 1 +
      (∑ χ, A χ*GBLinnikQuarterArcAveraged.residual χ Y w)/(q.totient:ℂ) -
      (∑ χ, A χ*residueAll χ Y⁻¹ w)/(q.totient:ℂ) := by
  classical
  intro z A
  let f (χ : DirichletCharacter ℂ q) := if χ=1 then K z 1 else 0
  have h (χ : DirichletCharacter ℂ q) : primitiveFull χ z =
      f χ + GBLinnikQuarterArcAveraged.residual χ Y w - residueAll χ Y⁻¹ w := by
    by_cases hc : χ=1
    · subst χ
      rw [show primitiveFull (1 : DirichletCharacter ℂ q) z =
        K z 1-zetaResidue z+GBLinnikQuarterArcAveraged.residual (1 : DirichletCharacter ℂ q) Y w
        from principal_formula hY]
      simp only [f, ite_eq_left rfl,residueAll,dite_eq_left rfl]
      have he : principalResidue Y⁻¹ w = zetaResidue z := rfl
      rw [he,dif_pos trivial]
      ring
    · have hh := nonprincipal_formula (⟨χ,hc⟩ : Nonprincipal q) (w:=w) hY
      simp only [f,ite_eq_right hc,residueAll,dite_eq_right hc,zero_add]
      exact hh
  have hf : (∑ χ, A χ*f χ) = A 1*K z 1 := by
    unfold f
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp_rw [h,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hf]
  ring

#print axioms normalized_decomposition
end GBLinnikMinorSpectralDecomposition
