import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabOk_16
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabOk_8a
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabOk_8b
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabOk_42
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabOk_1_0
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabOk_1_2
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabOk_1_4
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajChk1
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajChk2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def momFinalOfTag : MomTag → Nat × Nat × Nat × Nat
  | .t_16_47T_0 => momFinal_16_47T_0
  | .t_16_47T_1 => momFinal_16_47T_1
  | .t_16_47T_2 => momFinal_16_47T_2
  | .t_16_47T_3 => momFinal_16_47T_3
  | .t_16_47T_4 => momFinal_16_47T_4
  | .t_8_47T_0 => momFinal_8_47T_0
  | .t_8_47T_1 => momFinal_8_47T_1
  | .t_8_47T_2 => momFinal_8_47T_2
  | .t_8_47T_3 => momFinal_8_47T_3
  | .t_8_47T_4 => momFinal_8_47T_4
  | .t_8_47F_0 => momFinal_8_47F_0
  | .t_8_47F_1 => momFinal_8_47F_1
  | .t_8_47F_2 => momFinal_8_47F_2
  | .t_8_47F_3 => momFinal_8_47F_3
  | .t_8_47F_4 => momFinal_8_47F_4
  | .t_8_19F_0 => momFinal_8_19F_0
  | .t_8_19F_2 => momFinal_8_19F_2
  | .t_8_19F_4 => momFinal_8_19F_4
  | .t_8_0F_0 => momFinal_8_0F_0
  | .t_8_0F_2 => momFinal_8_0F_2
  | .t_8_0F_4 => momFinal_8_0F_4
  | .t_4_0F_0 => momFinal_4_0F_0
  | .t_4_0F_2 => momFinal_4_0F_2
  | .t_4_0F_4 => momFinal_4_0F_4
  | .t_2_0F_0 => momFinal_2_0F_0
  | .t_2_0F_2 => momFinal_2_0F_2
  | .t_2_0F_4 => momFinal_2_0F_4
  | .t_1_0F_0 => momFinal_1_0F_0
  | .t_1_0F_2 => momFinal_1_0F_2
  | .t_1_0F_4 => momFinal_1_0F_4

def momFinalOf (si fp : Nat) (prim : Bool) (sn : Nat) : Option (Nat × Nat × Nat × Nat) :=
  (momTagOf si fp prim sn).map momFinalOfTag

theorem momTraj_eq_tag (t : MomTag) :
    let (si, fp, prim, sn) := momParamsOfTag t
    let (maxCap, bj, nBins) := momSpecOfTag t
    (do let (b0, b1, d0, d1) ← mInitRows si fp prim sn (maxCap + 1)
        mMomLoop si maxCap sn (mkMMasks (maxCap + 1)) nBins bj b0 b1 d0 d1) = some (momFinalOfTag t) := by
  cases t
  · exact momTraj_16_47T_0
  · exact momTraj_16_47T_1
  · exact momTraj_16_47T_2
  · exact momTraj_16_47T_3
  · exact momTraj_16_47T_4
  · exact momTraj_8_47T_0
  · exact momTraj_8_47T_1
  · exact momTraj_8_47T_2
  · exact momTraj_8_47T_3
  · exact momTraj_8_47T_4
  · exact momTraj_8_47F_0
  · exact momTraj_8_47F_1
  · exact momTraj_8_47F_2
  · exact momTraj_8_47F_3
  · exact momTraj_8_47F_4
  · exact momTraj_8_19F_0
  · exact momTraj_8_19F_2
  · exact momTraj_8_19F_4
  · exact momTraj_8_0F_0
  · exact momTraj_8_0F_2
  · exact momTraj_8_0F_4
  · exact momTraj_4_0F_0
  · exact momTraj_4_0F_2
  · exact momTraj_4_0F_4
  · exact momTraj_2_0F_0
  · exact momTraj_2_0F_2
  · exact momTraj_2_0F_4
  · exact momTraj_1_0F_0
  · exact momTraj_1_0F_2
  · exact momTraj_1_0F_4

theorem momTraj_eq {si fp sn maxCap bj nBins : Nat} {prim : Bool} {fin : Nat × Nat × Nat × Nat}
    (hs : momSpecOf si fp prim sn = some (maxCap, bj, nBins))
    (hf : momFinalOf si fp prim sn = some fin) :
    (do let (b0, b1, d0, d1) ← mInitRows si fp prim sn (maxCap + 1)
        mMomLoop si maxCap sn (mkMMasks (maxCap + 1)) nBins bj b0 b1 d0 d1) = some fin := by
  unfold momSpecOf at hs; unfold momFinalOf at hf
  cases ht : momTagOf si fp prim sn with
  | none => rw [ht] at hs; cases hs
  | some t =>
    rw [ht] at hs hf
    simp only [Option.map_some, Option.some.injEq] at hs hf
    have hp := momTagOf_params ht
    have htr := momTraj_eq_tag t
    rw [hp, hs, hf] at htr
    exact htr

theorem momTab_eq_tag (t : MomTag) :
    let (si, fp, prim, sn) := momParamsOfTag t
    let (maxCap, _, _) := momSpecOfTag t
    ∀ k ≤ maxCap,
      (momTabOfTag t).get k = some (momEvalPowAt si fp prim sn k (momFinalOfTag t).1 (momFinalOfTag t).2.2.1) := by
  cases t
  · exact momTabEq_16_47T_0
  · exact momTabEq_16_47T_1
  · exact momTabEq_16_47T_2
  · exact momTabEq_16_47T_3
  · exact momTabEq_16_47T_4
  · exact momTabEq_8_47T_0
  · exact momTabEq_8_47T_1
  · exact momTabEq_8_47T_2
  · exact momTabEq_8_47T_3
  · exact momTabEq_8_47T_4
  · exact momTabEq_8_47F_0
  · exact momTabEq_8_47F_1
  · exact momTabEq_8_47F_2
  · exact momTabEq_8_47F_3
  · exact momTabEq_8_47F_4
  · exact momTabEq_8_19F_0
  · exact momTabEq_8_19F_2
  · exact momTabEq_8_19F_4
  · exact momTabEq_8_0F_0
  · exact momTabEq_8_0F_2
  · exact momTabEq_8_0F_4
  · exact momTabEq_4_0F_0
  · exact momTabEq_4_0F_2
  · exact momTabEq_4_0F_4
  · exact momTabEq_2_0F_0
  · exact momTabEq_2_0F_2
  · exact momTabEq_2_0F_4
  · exact momTabEq_1_0F_0
  · exact momTabEq_1_0F_2
  · exact momTabEq_1_0F_4

theorem momSpecOfTag_props (t : MomTag) :
    let (si, fp, prim, sn) := momParamsOfTag t
    let (maxCap, bj, nBins) := momSpecOfTag t
    0 < si ∧ sn ≤ 4 ∧ maxCap < 2048 ∧ bj + nBins = (maxCap - 1) / 3 + 1 ∧
    ((fp = 0 ∧ bj = 1 ∧ maxCap ≤ (if si == 8 then 797 else if si == 4 then 634 else if si == 2 then 861 else 1812)) ∨
     (si = 16 ∧ fp = 47 ∧ prim = true ∧ bj = 63 ∧ maxCap = 290) ∨
     (si = 8 ∧ fp = 47 ∧ prim = true ∧ bj = 32 ∧ maxCap = 270) ∨
     (si = 8 ∧ fp = 47 ∧ prim = false ∧ bj = 32 ∧ maxCap = 286) ∨
     (si = 8 ∧ fp = 19 ∧ prim = false ∧ bj = 25 ∧ maxCap = 566)) := by
  cases t <;> decide

private theorem momTargetOk_sound {si fp cap sn : Nat} {prim : Bool} {tgt : SciHi × SciHi}
    (hok : momTargetOk si fp prim cap sn tgt = true) (hnz : momTargetNonzero tgt = true) :
    ∃ t : MomTag,
      momTagOf si fp prim sn = some t ∧
      1 ≤ cap ∧ cap ≤ (momSpecOfTag t).1 ∧
      (momEvalPowAt si fp prim sn cap (momFinalOfTag t).1 (momFinalOfTag t).2.2.1).1.leSciHi tgt.1 = true ∧
      (momEvalPowAt si fp prim sn cap (momFinalOfTag t).1 (momFinalOfTag t).2.2.1).2.leSciHi tgt.2 = true := by
  unfold momTargetOk at hok
  rw [hnz, ite_eq_left rfl] at hok
  cases ht : momTagOf si fp prim sn with
  | none => rw [ht] at hok; cases hok
  | some t =>
    rw [ht] at hok; dsimp only at hok
    by_cases hcap : (Nat.ble 1 cap && Nat.ble cap (momSpecOfTag t).1) = true
    · rw [ite_eq_left hcap] at hok
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcap
      have htab := momTab_eq_tag t
      rw [momTagOf_params ht] at htab
      have hget := htab cap hcap.2
      rw [hget] at hok
      simp only [Bool.and_eq_true] at hok
      exact ⟨t, rfl, hcap.1, hcap.2, hok.1, hok.2⟩
    · rw [ite_eq_right hcap] at hok; cases hok

private theorem momChunkOk_sound {ch : FiniteChunk} (h : momChunkOk ch = true) :
    ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups, ∀ sn ≤ 4,
      momTargetNonzero (swGroupMomentTarget g sn) = true →
      ∃ t : MomTag,
        momTagOf c.stepInv c.swFoldPrime c.swPrimMoments sn = some t ∧
        1 ≤ g.cap ∧ g.cap ≤ (momSpecOfTag t).1 ∧
        (momEvalPowAt c.stepInv c.swFoldPrime c.swPrimMoments sn g.cap (momFinalOfTag t).1 (momFinalOfTag t).2.2.1).1.leSciHi
          (swGroupMomentTarget g sn).1 = true ∧
        (momEvalPowAt c.stepInv c.swFoldPrime c.swPrimMoments sn g.cap (momFinalOfTag t).1 (momFinalOfTag t).2.2.1).2.leSciHi
          (swGroupMomentTarget g sn).2 = true := by
  intro c hc g hg sn hsn hnz
  unfold momChunkOk at h
  have hcert : momCertOk c = true := List.all_eq_true.mp h c hc
  unfold momCertOk at hcert
  have hgrp : momGroupOk c.stepInv c.swFoldPrime c.swPrimMoments g = true :=
    List.all_eq_true.mp hcert g hg
  unfold momGroupOk at hgrp
  simp only [Bool.and_eq_true] at hgrp
  match sn with
  | 0 => exact momTargetOk_sound hgrp.1.1.1.1 hnz
  | 1 => exact momTargetOk_sound hgrp.1.1.1.2 hnz
  | 2 => exact momTargetOk_sound hgrp.1.1.2 hnz
  | 3 => exact momTargetOk_sound hgrp.1.2 hnz
  | 4 => exact momTargetOk_sound hgrp.2 hnz
  | _ + 5 => lia

/-- The 18 certificate chunks. -/
def swMomChunks : List FiniteChunk :=
  [chunk01, chunk02, chunk03, chunk04, chunk05, chunk06, chunk07, chunk08, chunk09,
   chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18]

/-- **Moment DP audit over all 18 chunks**: for every cell `c`, switch group `g`, and active moment
    `sn ≤ 4`, the exact tilted-SWAR moment trajectory `momTraj_eq_tag` matches `momEvalPowAt`,
    which satisfies both `SciHi` upper bounds in `swGroupMomentTarget g sn`. -/
theorem momAll18_ok :
    ∀ ch ∈ swMomChunks, ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups, ∀ sn ≤ 4,
      momTargetNonzero (swGroupMomentTarget g sn) = true →
      ∃ t : MomTag,
        momTagOf c.stepInv c.swFoldPrime c.swPrimMoments sn = some t ∧
        1 ≤ g.cap ∧ g.cap ≤ (momSpecOfTag t).1 ∧
        (momEvalPowAt c.stepInv c.swFoldPrime c.swPrimMoments sn g.cap (momFinalOfTag t).1 (momFinalOfTag t).2.2.1).1.leSciHi
          (swGroupMomentTarget g sn).1 = true ∧
        (momEvalPowAt c.stepInv c.swFoldPrime c.swPrimMoments sn g.cap (momFinalOfTag t).1 (momFinalOfTag t).2.2.1).2.leSciHi
          (swGroupMomentTarget g sn).2 = true := by
  intro ch hch
  simp only [swMomChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact momChunkOk_sound momChunk01_ok
  · exact momChunkOk_sound momChunk02_ok
  · exact momChunkOk_sound momChunk03_ok
  · exact momChunkOk_sound momChunk04_ok
  · exact momChunkOk_sound momChunk05_ok
  · exact momChunkOk_sound momChunk06_ok
  · exact momChunkOk_sound momChunk07_ok
  · exact momChunkOk_sound momChunk08_ok
  · exact momChunkOk_sound momChunk09_ok
  · exact momChunkOk_sound momChunk10_ok
  · exact momChunkOk_sound momChunk11_ok
  · exact momChunkOk_sound momChunk12_ok
  · exact momChunkOk_sound momChunk13_ok
  · exact momChunkOk_sound momChunk14_ok
  · exact momChunkOk_sound momChunk15_ok
  · exact momChunkOk_sound momChunk16_ok
  · exact momChunkOk_sound momChunk17_ok
  · exact momChunkOk_sound momChunk18_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

