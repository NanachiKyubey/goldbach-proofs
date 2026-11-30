import GBLinnikMinorConjugateFiber
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import GBLinnikMinorGaussScale

open Finset
open scoped BigOperators
noncomputable section
namespace GBLinnikMinorGaussTotal
open GBLinnikMinorConjugate GBLinnikMinorConjugateGeneral
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs
open GBLinnikWeilEndpoint (joint)

abbrev Nonprincipal (N : ℕ) := {χ : DirichletCharacter ℂ N // χ≠1}
abbrev Divisor (N : ℕ) := ↥(Nat.divisors N)

private theorem divisor_dvd {N : ℕ} (d : Divisor N) : d.val ∣ N :=
  (Nat.mem_divisors.mp d.property).1

private instance {N : ℕ} [NeZero N] (d : Divisor N) : NeZero d.val :=
  ⟨fun h => by simpa [h,NeZero.ne N] using divisor_dvd d⟩

private noncomputable instance {N : ℕ} (d : Divisor N) : Fintype (ConductorFiber N d.val) :=
  Fintype.ofFinite _

/-- All original-modulus nonprincipal characters partition by conductor. -/
def byConductor {N : ℕ} [NeZero N] : Nonprincipal N ≃ Σ d : Divisor N, ConductorFiber N d.val where
  toFun χ := ⟨⟨χ.val.conductor,Nat.mem_divisors.mpr ⟨χ.val.conductor_dvd_level, NeZero.ne N⟩⟩,
    ⟨χ.val,rfl,χ.property⟩⟩
  invFun x := ⟨x.2.val,x.2.property.2⟩
  left_inv _ := rfl
  right_inv := by
    intro x
    obtain ⟨⟨d,hd⟩,⟨χ,he,hχ⟩⟩ := x
    change χ.conductor = d at he
    subst d
    rfl

private def primitiveAt {N : ℕ} [NeZero N] (d : Divisor N) :
    ConductorFiber N d.val → PrimitiveNonprincipal d.val :=
  (conductorFiberEquiv (divisor_dvd d)).symm

def nonprincipalResidue {N : ℕ} [NeZero N] (χ : Nonprincipal N) (lam u : ℝ) : ℂ :=
  let x := byConductor χ
  actualResidue (primitiveAt x.1 x.2).val lam u

theorem nonprincipalResidue_eq_primitive {N : ℕ} [NeZero N]
    (χ : Nonprincipal N) (lam u : ℝ) :
    letI : NeZero χ.val.conductor :=
      ⟨fun h => by simpa [h,NeZero.ne N] using χ.val.conductor_dvd_level⟩
    nonprincipalResidue χ lam u = actualResidue χ.val.primitiveCharacter lam u := by
  dsimp only [nonprincipalResidue,primitiveAt,byConductor]
  congr 1

/-- Retain exactly the nonprincipal Gauss mass, so this bound can be
combined with the principal term before applying a single mass cap. -/
theorem nonprincipal_weighted_bound {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ)
    (hGRH : rightNonvanishing) {lam : ℝ} (hl : 0<lam) (u : ℝ) (F : ℝ → ℝ)
    (hF : ∀ t, joint |t| |u| ≤ F t) {B : ℝ}
    (hZ : ∀ d : Divisor N, ∀ χ : PrimitiveNonprincipal d.val,
      Summable (fun z : zeros χ.val => (analyticOrderNatAt χ.val.LFunction z.val : ℝ)*F z.val.im) ∧
      actualEnvelope χ.val F ≤ B) :
    letI := Fintype.ofFinite (Nonprincipal N)
    (∑ χ : Nonprincipal N, ‖gaussSum χ.val ψ‖ *
      (√(2*lam/Real.pi)*‖nonprincipalResidue χ lam u‖)) ≤
        (∑ χ : Nonprincipal N, ‖gaussSum χ.val ψ‖ * B) := by
  classical
  letI := Fintype.ofFinite (Nonprincipal N)
  let w (χ : Nonprincipal N) := ‖gaussSum χ.val ψ‖
  have hm (d : Divisor N) :
      (∑ χ : ConductorFiber N d.val, ‖gaussSum χ.val ψ‖ *
         (√(2*lam/Real.pi)*‖actualResidue (primitiveAt d χ).val lam u‖)) ≤
        ∑ χ : ConductorFiber N d.val, ‖gaussSum χ.val ψ‖ * B := by
    have h := original_modulus_fiber_bound (divisor_dvd d) ψ hGRH hl u F hF
      (fun χ => (hZ d χ).1)
    apply h.trans
    apply sum_le_sum
    intro χ _
    exact mul_le_mul_of_nonneg_left (hZ d (primitiveAt d χ)).2 (norm_nonneg _)
  have hsum :
      (∑ χ : Nonprincipal N, w χ * (√(2*lam/Real.pi)*‖nonprincipalResidue χ lam u‖)) ≤
        ∑ χ : Nonprincipal N, w χ * B := by
    rw [← byConductor.symm.sum_comp, ← byConductor.symm.sum_comp,
      Fintype.sum_sigma, Fintype.sum_sigma]
    apply sum_le_sum
    intro d _
    have hr (x : ConductorFiber N d.val) :
        nonprincipalResidue (byConductor.symm ⟨d,x⟩) lam u =
          actualResidue (primitiveAt d x).val lam u := by
      let fn (y : Σ j : Divisor N, ConductorFiber N j.val) :=
        actualResidue (primitiveAt y.1 y.2).val lam u
      unfold nonprincipalResidue
      let e := @byConductor N ‹NeZero N›
      change fn (e (e.symm ⟨d,x⟩)) = fn ⟨d,x⟩
      rw [e.apply_symm_apply]
    have hw' (x : ConductorFiber N d.val) :
        w (byConductor.symm ⟨d,x⟩) = ‖gaussSum x.val ψ‖ := rfl
    simp_rw [hr, hw']
    exact hm d
  exact hsum

/-- The full original-modulus finite average, including every induced primitive
character, normalized exactly as the additive-character expansion. -/
theorem normalized_average {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ)
    (hGauss : (∑ χ : DirichletCharacter ℂ N, ‖gaussSum χ ψ‖) ≤ (N.totient:ℝ)*√(N:ℝ))
    (hGRH : rightNonvanishing) {lam : ℝ} (hl : 0<lam) (u : ℝ) (F : ℝ → ℝ)
    (hF : ∀ t, joint |t| |u| ≤ F t) {B : ℝ} (hB : 0≤B)
    (hZ : ∀ d : Divisor N, ∀ χ : PrimitiveNonprincipal d.val,
      Summable (fun z : zeros χ.val => (analyticOrderNatAt χ.val.LFunction z.val : ℝ)*F z.val.im) ∧
      actualEnvelope χ.val F ≤ B) :
    letI := Fintype.ofFinite (Nonprincipal N)
    √(2*lam/Real.pi) *
      ‖(∑ χ : Nonprincipal N, gaussSum χ.val⁻¹ ψ * nonprincipalResidue χ lam u) /
        (N.totient:ℂ)‖ ≤ √(N:ℝ)*B := by
  classical
  letI := Fintype.ofFinite (Nonprincipal N)
  let w (χ : Nonprincipal N) := ‖gaussSum χ.val ψ‖
  have hsum : (∑ χ : Nonprincipal N, w χ * (√(2*lam/Real.pi)*‖nonprincipalResidue χ lam u‖)) ≤
      ∑ χ : Nonprincipal N, w χ * B :=
    nonprincipal_weighted_bound ψ hGRH hl u F hF hZ
  have hw : (∑ χ : Nonprincipal N, w χ) ≤ (N.totient:ℝ)*√(N:ℝ) := by
    apply le_trans _ hGauss
    let e : Nonprincipal N ↪ DirichletCharacter ℂ N := ⟨Subtype.val,Subtype.val_injective⟩
    have hh : (∑ χ : Nonprincipal N, w χ) = ∑ χ ∈ univ.map e, ‖gaussSum χ ψ‖ := by
      rw [sum_map]
      rfl
    rw [hh]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)
  have hφ : 0<(N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  rw [norm_div,Complex.norm_natCast,← mul_div_assoc]
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ ∑ χ : Nonprincipal N, w χ * (√(2*lam/Real.pi)*‖nonprincipalResidue χ lam u‖) := by
      have h := mul_le_mul_of_nonneg_left
        (norm_sum_le univ (fun χ : Nonprincipal N => gaussSum χ.val⁻¹ ψ * nonprincipalResidue χ lam u))
        (by positivity : 0≤√(2*lam/Real.pi))
      rw [mul_sum] at h
      apply h.trans_eq
      apply sum_congr rfl
      intro χ _
      rw [norm_mul,χ.val.norm_gaussSum_inv ψ]
      unfold w
      ring
    _ ≤ _ := hsum
    _ = (∑ χ : Nonprincipal N, w χ)*B := by rw [sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hw hB).trans_eq (by ring)

theorem power_scale_average {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ)
    (hGauss : (∑ χ : DirichletCharacter ℂ N, ‖gaussSum χ ψ‖) ≤ (N.totient:ℝ)*√(N:ℝ))
    (hGRH : rightNonvanishing) {Y A K B : ℝ} (hY : 1<Y) (hA : 0<A)
    (hQ : (N:ℝ)≤A*√Y) (hB : 0≤B)
    (hK : (√A*√(2*Real.pi)/(2*Real.log Y))*B≤K)
    (u : ℝ) (F : ℝ → ℝ) (hF : ∀ t, joint |t| |u|≤F t)
    (hZ : ∀ d : Divisor N, ∀ χ : PrimitiveNonprincipal d.val,
      Summable (fun z : zeros χ.val => (analyticOrderNatAt χ.val.LFunction z.val : ℝ)*F z.val.im) ∧
      actualEnvelope χ.val F≤B) :
    letI := Fintype.ofFinite (Nonprincipal N)
    ‖(∑ χ : Nonprincipal N, gaussSum χ.val⁻¹ ψ * nonprincipalResidue χ Y⁻¹ u) /
      (N.totient:ℂ)‖ ≤ K*Y^(3/4:ℝ)*Real.log Y := by
  letI := Fintype.ofFinite (Nonprincipal N)
  exact GBLinnikMinorGaussScale.scale hY hA (by positivity) hQ (norm_nonneg _) hB
    (normalized_average ψ hGauss hGRH (by positivity) u F hF hB hZ) hK

#print axioms nonprincipal_weighted_bound
#print axioms normalized_average
#print axioms power_scale_average
end GBLinnikMinorGaussTotal
