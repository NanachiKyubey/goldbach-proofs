import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem fixed_groups : ∀ {k f : Nat} {c : FiniteCellCert} {profs : List (RatQ × ProfOut)}
    (gs : List SwitchGroupCert) (ms : List Nat),
      checkCellFull.goGroups k f c profs gs ms = true →
      gs.all (checkGroupAllTrans k) = true →
      gs.all (checkGroupF1Only k f c profs) = true := @(shardProof% cellSmoothedF1Valid_of_all_trans goGroups_to_all_f1)

private theorem fixed_rows : ∀ {inv128 : Nat → Int} {k f : Nat} {rtQ rtL : RTable}
    (cs : List FiniteCellCert) (mpIds : List (List Nat)),
      checkCellSlice.go inv128 k f rtQ rtL cs mpIds = true →
      ∀ c ∈ cs, ∃ gMpIds : List Nat,
        checkCellFull inv128 (if c.mode == .linear then rtL else rtQ) k f c gMpIds = true := @(shardProof% checkCellSlice_mem checkCellSlice_go_mem)

private theorem fixed_full_to_f1 {inv128 : Nat → Int} {rt : RTable} {k f : Nat} {c : FiniteCellCert}
    {ms : List Nat} (h : checkCellFull inv128 rt k f c ms = true)
    (hg : checkCellGuardsF1 k c = true) (ht : checkCellAllTrans k c = true) :
    checkCellF1Full inv128 rt k f c = true := by
  unfold checkCellFull at h
  dsimp only at h
  split at h
  · exact (Bool.false_ne_true h).elim
  · rename_i hp
    have hq : (f % c.stepInv != 0) = false := by
      cases hq : (f % c.stepInv != 0)
      · rfl
      · simp [hq] at hp
    have hr : (rt.fsiR % c.stepInv != 0) = false := by
      cases hr : (rt.fsiR % c.stepInv != 0)
      · rfl
      · simp [hr] at hp
    unfold checkCellF1Full
    simp only [hg,hq,hr,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
    exact fixed_groups _ _ h ht

/-- The original table and both grid resolutions are preserved when every
    family pair in the slice passes the transitivity guard. -/
theorem checkCellF1Slice_of_fixed_trans {inv128 : Nat → Int} {k f fr : Nat} {cs : List FiniteCellCert}
    {mpIds : List (List Nat)} (h : checkCellSlice inv128 k f fr cs mpIds = true)
    (hg : cs.all (fun c => checkCellGuardsF1 k c && checkCellAllTrans k c) = true) :
    checkCellF1Slice inv128 k f fr cs = true := by
  unfold checkCellSlice at h
  unfold checkCellF1Slice
  dsimp only at h ⊢
  split at h
  · exact (Bool.false_ne_true h).elim
  · rename_i hb
    simp only [hb]
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨ms,hfull⟩ := fixed_rows cs mpIds h c hc
    obtain ⟨hguard,htrans⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hg c hc)
    exact fixed_full_to_f1 hfull hguard htrans

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
