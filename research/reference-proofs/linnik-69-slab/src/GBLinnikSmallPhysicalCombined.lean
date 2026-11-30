import GBLinnikSmallPhysicalGaussian
import GBLinnikMinorGaussNorm
import GBLinnikMinorGaussTotal

open Finset
open scoped BigOperators
noncomputable section
namespace GBLinnikSmallPhysicalCombined
open GBLinnikMinorGaussTotal GBLinnikMinorConjugate GBLinnikMinorConjugateGeneral
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs
open GBLinnikWeilEndpoint (joint)
open GBLinnikSmallPhysicalParameters GBLinnikSmallPhysicalGaussian
open GBLinnikSmallRowBound GBLinnikSmallScalar
open GBLinnikSmallHShape (H)
open GBLinnikSmallJoint (delta)
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikE2SignedGamma (Z)
open XiZeros

/-- If the same row cap covers all residues, including the principal one, charge
each original-modulus Gauss coefficient once using a single mass cap. -/
theorem combined_normalized {q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    (hGRH : rightNonvanishing) {lam : ℝ} (hl : 0<lam)
    (w : ℝ) (F : ℝ → ℝ) (hF : ∀ t, joint |t| |w|≤F t)
    {B : ℝ} (hB : 0≤B) (P : ℂ) (hP : √(2*lam/Real.pi)*‖P‖≤B)
    (hZ : ∀ d : Divisor q, ∀ χ : PrimitiveNonprincipal d.val,
      letI : NeZero d.val := ⟨fun h => by
        have hv := (Nat.mem_divisors.mp d.property).1
        simpa [h,NeZero.ne q] using hv⟩
      Summable (fun z : zeros χ.val => (analyticOrderNatAt χ.val.LFunction z.val : ℝ)*F z.val.im) ∧
      actualEnvelope χ.val F≤B) :
    letI := Fintype.ofFinite (Nonprincipal q)
    √(2*lam/Real.pi)*‖(gaussSum (1 : DirichletCharacter ℂ q) ψ*P +
      (∑ χ : Nonprincipal q, gaussSum χ.val⁻¹ ψ*nonprincipalResidue χ lam w))/(q.totient:ℂ)‖
    ≤ √(q:ℝ)*B := by
  classical
  letI := Fintype.ofFinite (Nonprincipal q)
  let a : ℝ := √(2*lam/Real.pi)
  let g (χ : DirichletCharacter ℂ q) := ‖gaussSum χ ψ‖
  let R (χ : Nonprincipal q) := gaussSum χ.val⁻¹ ψ*nonprincipalResidue χ lam w
  have ha : 0≤a := by unfold a; positivity
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h0 : a*‖gaussSum (1 : DirichletCharacter ℂ q) ψ*P‖ ≤ g 1*B := by
    rw [norm_mul, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)
  have h1 : a*‖∑ χ : Nonprincipal q, R χ‖ ≤ ∑ χ : Nonprincipal q, g χ.val*B := by
    have h := mul_le_mul_of_nonneg_left (norm_sum_le univ R) ha
    rw [mul_sum] at h
    refine (h.trans_eq ?_).trans (nonprincipal_weighted_bound ψ hGRH hl w F hF hZ)
    apply sum_congr rfl
    intro χ _
    dsimp [a,R,g]
    rw [norm_mul,χ.val.norm_gaussSum_inv ψ]
    ring
  have hMass : g 1 + (∑ χ : Nonprincipal q, g χ.val) ≤ (q.totient:ℝ)*√(q:ℝ) := by
    have h := Fintype.sum_eq_add_sum_compl (1 : DirichletCharacter ℂ q) g
    let e : Nonprincipal q ↪ DirichletCharacter ℂ q := ⟨Subtype.val,Subtype.val_injective⟩
    have he : univ.map e = ({1} : Finset (DirichletCharacter ℂ q))ᶜ := by
      ext χ
      constructor
      · intro hm
        obtain ⟨c,_,hc⟩ := mem_map.mp hm
        rw [mem_compl,mem_singleton,← hc]
        exact c.property
      · intro hh
        have hc : χ≠1 := by simpa only [mem_compl,mem_singleton] using hh
        exact mem_map.mpr ⟨⟨χ,hc⟩,mem_univ _,rfl⟩
    have hg : (∑ χ : Nonprincipal q, g χ.val) =
        ∑ χ ∈ univ.map e, g χ := by rw [sum_map]; rfl
    rw [hg,he,← h]
    exact GBLinnikMinorGaussNorm.sum_norm ψ
  change a*‖(gaussSum (1 : DirichletCharacter ℂ q) ψ*P+(∑ χ, R χ))/(q.totient:ℂ)‖ ≤ _
  rw [norm_div,Complex.norm_natCast,← mul_div_assoc]
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ a*(‖gaussSum (1 : DirichletCharacter ℂ q) ψ*P‖+‖∑ χ, R χ‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) ha
    _ ≤ g 1*B+(∑ χ : Nonprincipal q, g χ.val*B) := by
      rw [mul_add]
      exact add_le_add h0 h1
    _ = (g 1+(∑ χ : Nonprincipal q, g χ.val))*B := by rw [add_mul,sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hMass hB).trans_eq (by ring)

def principalResidue (lam w : ℝ) : ℂ :=
  ∑' z : NontrivialZero, (analyticOrderNatAt riemannZeta z.val:ℂ)*K (Z lam w) z.val

/-- Physical small-fraction bound for the combined principal and nonprincipal
residue. There is one coefficient 3/4, not a sum of two coefficients. -/
theorem actual_small {N q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    (hGRH : rightNonvanishing) (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : (q:ℝ)≤(23/2500:ℝ)*√(Yof N)) {w : ℝ} (hw : |w|≤Umax q (Yof N)) :
    let Y := Yof N
    let lam := Y⁻¹
    letI := Fintype.ofFinite (Nonprincipal q)
    ‖(gaussSum (1 : DirichletCharacter ℂ q) ψ*principalResidue lam w +
      (∑ χ : Nonprincipal q, gaussSum χ.val⁻¹ ψ*nonprincipalResidue χ lam w))/(q.totient:ℂ)‖
      ≤ (3/4:ℝ)*Y^(3/4:ℝ)*Real.log Y := by
  let Y := Yof N
  let lam := Y⁻¹
  let u := qfrac q Y
  let U := Umax q Y
  letI := Fintype.ofFinite (Nonprincipal q)
  have hY : 1<Y := Yof_gt_one hN
  have hLog : 0<Real.log Y := Real.log_pos hY
  have hL : 50≤Real.log Y := lower_log hN
  have hlam : 0<lam := by unfold lam; positivity
  obtain ⟨hu,hu',hU,hQ,hUY⟩ := uparams hY hq
  have hS : 0<Scale u Y := by unfold Scale cD; positivity
  let B := (3/4:ℝ)/Scale u Y
  have hB : 0≤B := by dsimp [B]; positivity
  have hP₀ := principal_frozen_small hGRH hN hq hlam hw
  have hP : √(2*lam/Real.pi)*‖principalResidue lam w‖≤B := by
    apply (le_div_iff₀ hS).mpr
    rw [mul_comm]
    exact hP₀.le
  have hM := combined_normalized ψ hGRH hlam w
    (fun t => H (delta U) |t|) (fun t =>
      GBLinnikSmallJoint.dominates_joint (abs_nonneg w) hw (abs_nonneg t)) hB
    (principalResidue lam w) hP
  have hA : 0<u*cD := by unfold cD; positivity
  have hQ' : (q:ℝ)≤(u*cD)*√Y := hQ.le
  have hK : (√(u*cD)*√(2*Real.pi)/(2*Real.log Y))*B≤(3/4:ℝ) := by
    change Scale u Y * ((3/4:ℝ)/Scale u Y) ≤ _
    rw [mul_div_cancel₀ _ hS.ne']
  have hG := hM (fun d χ => by
    have hd := (Nat.mem_divisors.mp d.property).1
    have hdq := Nat.le_of_dvd (NeZero.pos q) hd
    letI : NeZero d.val := ⟨fun h => by
      change d.val=0 at h
      exact (NeZero.ne q) (Nat.zero_dvd.mp (h ▸ hd))⟩
    have hdQ : (d.val:ℝ) ≤ u*cD*√Y := (by exact_mod_cast hdq : (d.val:ℝ)≤q).trans hQ'
    have hh := actual_nonprincipal_bound χ.val χ.property.1 χ.property.2 hGRH hu hu'
      hU hY hL le_rfl hdQ
    refine ⟨hh.1,(le_div_iff₀ hS).mpr ?_⟩
    rw [mul_comm]
    exact hh.2.le)
  exact GBLinnikMinorGaussScale.scale hY hA (by positivity) hQ' (norm_nonneg _) hB hG hK

def residueAll {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (lam w : ℝ) : ℂ := by
  classical
  exact if h : χ=1 then principalResidue lam w else nonprincipalResidue ⟨χ,h⟩ lam w

theorem sum_all_eq_split {q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ) (lam w : ℝ) :
    letI := Fintype.ofFinite (Nonprincipal q)
    (∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ψ * residueAll χ lam w) =
      gaussSum (1 : DirichletCharacter ℂ q) ψ*principalResidue lam w +
      ∑ χ : Nonprincipal q, gaussSum χ.val⁻¹ ψ*nonprincipalResidue χ lam w := by
  classical
  letI := Fintype.ofFinite (Nonprincipal q)
  rw [Fintype.sum_eq_add_sum_compl (1 : DirichletCharacter ℂ q)]
  simp only [inv_one,residueAll,dite_eq_left rfl]
  congr 1
  let e : Nonprincipal q ↪ DirichletCharacter ℂ q := ⟨Subtype.val,Subtype.val_injective⟩
  have he : univ.map e = ({1} : Finset (DirichletCharacter ℂ q))ᶜ := by
    ext χ
    constructor
    · intro hm
      obtain ⟨c,_,hc⟩ := mem_map.mp hm
      rw [mem_compl,mem_singleton,← hc]
      exact c.property
    · intro hh
      have hc : χ≠1 := by simpa only [mem_compl,mem_singleton] using hh
      exact mem_map.mpr ⟨⟨χ,hc⟩,mem_univ _,rfl⟩
  rw [← he,sum_map]
  apply sum_congr rfl
  intro χ _
  change gaussSum χ.val⁻¹ ψ *
    (if h : χ.val=1 then principalResidue lam w else nonprincipalResidue ⟨χ.val,h⟩ lam w) = _
  rw [dite_eq_right χ.property]

theorem actual_small_all {N q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    (hGRH : rightNonvanishing) (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : (q:ℝ)≤(23/2500:ℝ)*√(Yof N)) {w : ℝ} (hw : |w|≤Umax q (Yof N)) :
    let Y := Yof N
    ‖(∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ψ * residueAll χ Y⁻¹ w) /
      (q.totient:ℂ)‖ ≤ (3/4:ℝ)*Y^(3/4:ℝ)*Real.log Y := by
  dsimp only
  rw [sum_all_eq_split ψ (Yof N)⁻¹ w]
  exact actual_small ψ hGRH hN hq hw

#print axioms combined_normalized
#print axioms actual_small
#print axioms actual_small_all
end GBLinnikSmallPhysicalCombined
