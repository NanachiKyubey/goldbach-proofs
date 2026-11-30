import GBLinnikSlackSixGateway
import GBLinnikAngularMomentQ31Caps

open Finset
noncomputable section
namespace GBLinnikExactQ31FinalLink
open GBLinnikAngularMomentHistogram GBLinnikAngularFiniteRadii
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikSlackSixGateway GBLinnikOverlaySlackSix GBLinnikRevisedBudget
open GBLinnikPolygon.Batch GBLinnikTableArithmetic GBLinnikTable GBLinnikStrictBudget
open GBLinnikOuterActual GBLinnikSlabs GBLinnikFrozenAssembly GBLinnikPaperInterface
open GBLinnikTableInterface GBLinnikDirectionReflectionGate GBLinnikRootPolygonBridge

theorem exceptional_angular_eq (N K d B : ℕ) :
    exceptionalAngular N K d B = ∑ q ∈ cutSet B, actualQ N K d q := by
  have hS : (sqOdds B).filter (1<·) = cutSet B := by
    ext q
    simp only [mem_filter,sqOdds_mem,cutSet,mem_Icc]
    constructor
    · rintro ⟨⟨hq,hB,ho,hs⟩,h1⟩
      obtain ⟨m,hm⟩ := ho
      exact ⟨⟨by omega,hB⟩,⟨m,hm⟩,hs⟩
    · rintro ⟨⟨h3,hB⟩,ho,hs⟩
      exact ⟨⟨by omega,hB,ho,hs⟩,by omega⟩
  rw [exceptionalAngular,hS]
  apply sum_congr rfl
  intro q hq
  have hu := (mem_filter.mp hq)
  have hq0 : q ≠ 0 := by have := (mem_Icc.mp hu.1).1; omega
  let _ : NeZero q := ⟨hq0⟩
  unfold denominatorMass actualQ aSet
  rw [sqfree_ratio_sq hu.2.2,sum_zmod_reduced]
  have he : ((range q).filter (fun a => a.Coprime q)) =
      (range q).filter (fun a => q.Coprime a) := by
    ext a
    simp only [mem_filter,Nat.coprime_comm]
  rw [he,one_div,mul_comm,div_eq_mul_inv]

theorem exceptional_from_q31 {N : ℕ} (i : Fin 104)
    (htrig : let r := manuscriptTable[i.val]!
      ∑ q ∈ trigSet31 r.cell.L, actualQ N r.cell.L r.degree q ≤ (trigQ31 r.cell.L r.degree:ℝ))
    (hmom : let r := manuscriptTable[i.val]!
      ∑ q ∈ momentSet31 r.cell.L, actualQ N r.cell.L r.degree q ≤ (momQ31 r.cell.L r.degree:ℝ)) :
    exceptionalSlackSix N (pairAt i) := by
  have h := hybrid_allowance31 i htrig hmom
  have hm := pairAt_match i
  unfold exceptionalSlackSix spare
  change exceptionalAngular N (pairAt i).1.cell.L (pairAt i).1.degree
    (cutFor (pairAt i).1.cell.L) ≤ ((pairAt i).1.exceptionalMajor:ℝ)
      + (((pairAt i).1.cutoff:ℝ)*(14/100)+6/1000)
  rw [hm,exceptional_angular_eq]
  have he : cutFor (manuscriptTable[i.val]!).cell.L = cutoffFor (manuscriptTable[i.val]!).cell.L := rfl
  rw [he]
  apply h.trans_eq
  ring

theorem scale_has_bound {N K : ℕ} (hN : baseN<N) (hK : slab N=K) :
    (2:ℝ)^K ≤ (101/800)*(N:ℝ) := by
  have hh := (slabEndpoints N K hK hN).1
  have h : (800:ℝ)*2^K≤101*(N:ℝ) := by exact_mod_cast hh
  linarith only [h]

set_option maxHeartbeats 2000000 in
theorem frozen_from_q31_and_representatives
    (htrig : ∀ (i : Fin 104) (N : ℕ), 10^20≤N →
      (let r := manuscriptTable[i.val]!;
        (2:ℝ)^r.cell.L≤(101/800)*(N:ℝ) →
        ∑ q ∈ trigSet31 r.cell.L, actualQ N r.cell.L r.degree q ≤ (trigQ31 r.cell.L r.degree:ℝ)))
    (hmom : ∀ (i : Fin 104) (N : ℕ), 10^20≤N →
      (let r := manuscriptTable[i.val]!;
        (2:ℝ)^r.cell.L≤(101/800)*(N:ℝ) →
        ∑ q ∈ momentSet31 r.cell.L, actualQ N r.cell.L r.degree q ≤ (momQ31 r.cell.L r.degree:ℝ)))
    (hmin : printedGRH → ∀ N c, baseN<N → Even N → slab N ∈ Finset.Icc 71 139 →
      ∀ hc : admissibleCell N c, representativeClaim N (archiveIndex c hc.1)) : frozen := by
  apply frozen_from_slack_six_and_representatives
  intro hG N c hN hEven hSl hc
  let k := archiveIndex c hc.1
  have hB : (10:ℕ)^20 ≤ N := (by decide : 10^20≤baseN).trans hN.le
  have hK : slab N=(manuscriptTable[k.val]!).cell.L :=
    hc.2.1.symm.trans (congrArg Cell.L (archiveIndex_spec c hc.1).1).symm
  have hC := scale_has_bound hN hK
  exact ⟨exceptional_from_q31 k (htrig k N hB hC) (hmom k N hB hC),
    hmin hG N c hN hEven hSl hc⟩

#print axioms exceptional_from_q31
#print axioms frozen_from_q31_and_representatives
end GBLinnikExactQ31FinalLink
