import GBLinnikMinorConjugate

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace GBLinnikMinorConjugateGeneral
open GBLinnikMinorConjugate
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikE2SignedGamma (Z)
open GBLinnikWeilEndpoint (joint)

variable {q : ℕ} [NeZero q]

def actualResidue (χ : DirichletCharacter ℂ q) (lam u : ℝ) : ℂ :=
  ∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℂ)*K (Z lam u) z.val

def actualEnvelope (χ : DirichletCharacter ℂ q) (F : ℝ → ℝ) : ℝ :=
  ∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℝ)*F z.val.im

/-- Weighted signed pairing for any inversion-stable indexed family and
envelope dominating the joint kernel. The weights need only be invariant under
the pairing; they are not required to be primitive Gauss weights. -/
theorem family_bound {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (χ : ι → PrimitiveNonprincipal q) (hχe : ∀ i, (χ (e i)).val = (χ i).val⁻¹)
    (w : ι → ℝ) (hw : ∀ i, 0≤w i) (hwe : ∀ i, w (e i)=w i)
    (hGRH : rightNonvanishing) {lam : ℝ} (hl : 0<lam) (u : ℝ) (F : ℝ → ℝ)
    (hF : ∀ t, joint |t| |u| ≤ F t)
    (hs : ∀ i, Summable fun z : zeros (χ i).val =>
      (analyticOrderNatAt (χ i).val.LFunction z.val : ℝ) * F z.val.im) :
    (∑ i, w i * (√(2*lam/Real.pi)*‖actualResidue (χ i).val lam u‖)) ≤
      ∑ i, w i * actualEnvelope (χ i).val F := by
  refine finite_average e (fun i => √(2*lam/Real.pi)*‖actualResidue (χ i).val lam u‖)
    (fun i => actualEnvelope (χ i).val F) w hw hwe ?_
  intro i
  let X := χ i
  have hXi : X.val⁻¹ ≠ 1 := by simpa using X.property.1
  have hnn (z : zeros X.val) :
      0 ≤ (mult X.val z:ℝ)*joint |z.val.im| |u| := by unfold joint; positivity
  have hle (z : zeros X.val) : (mult X.val z:ℝ)*joint |z.val.im| |u| ≤
      (analyticOrderNatAt X.val.LFunction z.val:ℝ)*F z.val.im := by
    rw [mult_eq_actual X.val X.property.1 X.property.2 hGRH]
    exact mul_le_mul_of_nonneg_left (hF z.val.im) (Nat.cast_nonneg _)
  have hS := Summable.of_nonneg_of_le hnn hle (hs i)
  have h := residue_pair_bound X.val X.property.1 hl u hS
  rw [residueSum_eq_actual X.val X.property.1 X.property.2 hGRH,
    residueSum_eq_actual X.val⁻¹ hXi X.property.2.inv hGRH] at h
  rw [hχe i, ← mul_add]
  change √(2*lam/Real.pi)*(‖actualResidue X.val lam u‖+
    ‖actualResidue X.val⁻¹ lam u‖)/2 ≤ actualEnvelope X.val F
  exact h.trans (hS.tsum_le_tsum hle (hs i))

/-- Fix the conductor q and use the Gauss weights of the character induced to
the original modulus N. This works for the standard and shifted additive
characters alike, irrespective of conductor-induced vanishing. -/
theorem induced_gauss_bound {N : ℕ} [NeZero N] (hqN : q ∣ N)
    (ψ : AddChar (ZMod N) ℂ)
    (hGRH : rightNonvanishing) {lam : ℝ} (hl : 0<lam) (u : ℝ) (F : ℝ → ℝ)
    (hF : ∀ t, joint |t| |u| ≤ F t)
    (hs : ∀ χ : PrimitiveNonprincipal q, Summable fun z : zeros χ.val =>
      (analyticOrderNatAt χ.val.LFunction z.val : ℝ) * F z.val.im) :
    letI := Fintype.ofFinite (PrimitiveNonprincipal q)
    (∑ χ : PrimitiveNonprincipal q,
      ‖gaussSum (DirichletCharacter.changeLevel hqN χ.val) ψ‖ *
        (√(2*lam/Real.pi)*‖actualResidue χ.val lam u‖)) ≤
      ∑ χ : PrimitiveNonprincipal q,
        ‖gaussSum (DirichletCharacter.changeLevel hqN χ.val) ψ‖ * actualEnvelope χ.val F := by
  letI := Fintype.ofFinite (PrimitiveNonprincipal q)
  refine family_bound (primitiveInv q) id (fun _ => rfl)
    (fun χ => ‖gaussSum (DirichletCharacter.changeLevel hqN χ.val) ψ‖)
    (fun _ => norm_nonneg _) ?_ hGRH hl u F hF hs
  intro χ
  change ‖gaussSum (DirichletCharacter.changeLevel hqN χ.val⁻¹) ψ‖ =
    ‖gaussSum (DirichletCharacter.changeLevel hqN χ.val) ψ‖
  rw [map_inv]
  exact (DirichletCharacter.changeLevel hqN χ.val).norm_gaussSum_inv ψ

#print axioms family_bound
#print axioms induced_gauss_bound
end GBLinnikMinorConjugateGeneral
