import GBLinnikMinorConjugate
import GBLinnikMajorAnalyticXiCore

open Complex
open scoped ComplexConjugate BigOperators
noncomputable section
namespace GBLinnikMinorConjugatePrincipal
open XiZeros GBLinnikMinorConjugate GBLinnikMajorAnalyticXiCore
open GBLinnikMajorAnalyticCriticalGamma (rho)
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikE2SignedGamma (Z)
open GBLinnikWeilEndpoint (joint)
open GBLinnikMajorAnalyticCompletedZeros (rightNonvanishing)

private def reflect (z : NontrivialZero) : NontrivialZero :=
  ⟨conj z.val, by rw [riemannZeta_conj,z.property.1,map_zero], by
    simpa only [Complex.conj_re] using z.property.2⟩

def zeroConj : NontrivialZero ≃ NontrivialZero where
  toFun := reflect
  invFun := reflect
  left_inv z := Subtype.ext (Complex.conj_conj z.val)
  right_inv z := Subtype.ext (Complex.conj_conj z.val)

theorem zeroConj_im (z : NontrivialZero) : (zeroConj z).val.im = -z.val.im := by
  exact Complex.conj_im z.val

private abbrev m (z : NontrivialZero) := analyticOrderNatAt riemannZeta z.val

theorem zeroConj_mult (z : NontrivialZero) : m (zeroConj z) = m z := by
  have ho := order_conj (f:=riemannXi) (g:=riemannXi) (fun x => xi_entire.analyticAt x)
    (fun x => xi_entire.analyticAt x)
    (fun x => by rw [← xi_conj, Complex.conj_conj]) z.val
  unfold m
  rw [← xi_order_eq_zeta (zeroConj z).property.2.1 (zeroConj z).property.2.2,
    ← xi_order_eq_zeta z.property.2.1 z.property.2.2]
  exact congrArg ENat.toNat ho

theorem zero_tsum_reflect (f : ℝ → ℝ) :
    (∑' z : NontrivialZero, (m z : ℝ)*f z.val.im) =
    ∑' z : NontrivialZero, (m z : ℝ)*f (-z.val.im) := by
  rw [← zeroConj.tsum_eq (f := fun z : NontrivialZero => (m z:ℝ)*f z.val.im)]
  simp only [zeroConj_im,zeroConj_mult]

/-- The principal residue has an exact two-sign majorant with no loss.
This already uses all actual analytic multiplicities. -/
theorem residue_bound (hGRH : rightNonvanishing) {lam : ℝ} (hl : 0<lam) (u : ℝ)
    (hs : Summable fun z : NontrivialZero => (m z : ℝ)*joint |z.val.im| |u|) :
    √(2*lam/Real.pi) * ‖∑' z : NontrivialZero, (m z : ℂ)*K (Z lam u) z.val‖ ≤
      ∑' z : NontrivialZero, (m z : ℝ)*joint |z.val.im| |u| := by
  let A (z : NontrivialZero) := (m z:ℝ)*normalizedResidue lam u z.val.im
  let B (z : NontrivialZero) := (m z:ℝ)*normalizedResidue lam u (-z.val.im)
  let J (z : NontrivialZero) := (m z:ℝ)*joint |z.val.im| |u|
  have hA (z) : 0≤A z := by unfold A normalizedResidue; positivity
  have hB (z) : 0≤B z := by unfold B normalizedResidue; positivity
  have hEq (z) : A z+B z=2*J z := by
    dsimp [A,B,J]
    linear_combination 2 * (m z : ℝ) * normalized_pair hl u z.val.im
  have hSA : Summable A := Summable.of_nonneg_of_le hA (fun z => by
    linarith only [hEq z,hB z]) (hs.mul_left 2)
  have hSB : Summable B := Summable.of_nonneg_of_le hB (fun z => by
    linarith only [hEq z,hA z]) (hs.mul_left 2)
  have hSum : (∑' z, A z) = ∑' z, B z := zero_tsum_reflect (normalizedResidue lam u)
  have hE : (∑' z, A z) + (∑' z, B z) = 2*(∑' z, J z) := by
    rw [← hSA.tsum_add hSB]
    simp only [hEq,tsum_mul_left]
  have hNorm (z : NontrivialZero) : A z = √(2*lam/Real.pi)*‖(m z:ℂ)*K (Z lam u) z.val‖ := by
    have hz : rho z.val.im = z.val := by
      apply Complex.ext
      · rw [GBLinnikMajorAnalyticCriticalGamma.rho_re,xi_zero_re hGRH]
      · exact GBLinnikMajorAnalyticCriticalGamma.rho_im _
    simp only [A,normalizedResidue,hz,K,norm_mul,Complex.norm_natCast]
    ring
  have hp : 0<√(2*lam/Real.pi) := by positivity
  let F (z : NontrivialZero) : ℂ := (m z:ℂ)*K (Z lam u) z.val
  have hEfun : A = (fun z => √(2*lam/Real.pi)*‖F z‖) := funext hNorm
  have hSNorm : Summable (fun z => ‖F z‖) := by
    apply (summable_mul_left_iff hp.ne').mp
    rw [← hEfun]
    exact hSA
  have h := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hSNorm) hp.le
  rw [← tsum_mul_left, ← hEfun] at h
  change _ ≤ ∑' z, J z
  change √(2*lam/Real.pi)*‖∑' z, F z‖ ≤ _
  linarith only [h, hSum, hE]

theorem residue_bound_small (hGRH : rightNonvanishing) {lam u U : ℝ} (hl : 0<lam)
    (hu : |u|≤U) (hs : Summable fun z : NontrivialZero => (m z : ℝ)*
      GBLinnikSmallHShape.H (GBLinnikSmallJoint.delta U) |z.val.im|) :
    √(2*lam/Real.pi) * ‖∑' z : NontrivialZero, (m z : ℂ)*K (Z lam u) z.val‖ ≤
      ∑' z : NontrivialZero, (m z : ℝ)*
        GBLinnikSmallHShape.H (GBLinnikSmallJoint.delta U) |z.val.im| := by
  have hle (z : NontrivialZero) : (m z : ℝ)*joint |z.val.im| |u| ≤
      (m z : ℝ)*GBLinnikSmallHShape.H (GBLinnikSmallJoint.delta U) |z.val.im| :=
    mul_le_mul_of_nonneg_left
      (GBLinnikSmallJoint.dominates_joint (abs_nonneg _) hu (abs_nonneg _)) (Nat.cast_nonneg _)
  have hS := Summable.of_nonneg_of_le (fun z : NontrivialZero => by unfold joint; positivity)
    hle hs
  exact (residue_bound hGRH hl u hS).trans (hS.tsum_le_tsum hle hs)

#print axioms zeroConj_mult
#print axioms residue_bound
#print axioms residue_bound_small
end GBLinnikMinorConjugatePrincipal
