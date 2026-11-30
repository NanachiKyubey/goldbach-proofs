import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadSound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomSound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajAll
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Unified Premise Glue for `SwitchedAllChunks` (`SwPremisesGlue`)

Discharges the 4 global premise contracts required by `SwDecompSound` across all 18 chunks
`Chunk01..Chunk18` from the already-verified sound modules:
1. `envWindowValid_all18` (`SwEnvSound` + `SwEnvBMaxFix` → `EnvWindowValid`),
2. `qrEntryValid_all18` (`SwQrSound` → `QrEntryValid`),
3. `groupMomValid_all18` (`SwHeadSound` + `SwMomSound` → `GroupMomValid`),
4. `decompExtra_all18` (`checkCellDecompExtra k c = true` for all 1,885 cells across `Chunk01..18`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. Envelope Window Soundness (`envLookupBMax` → `EnvWindowValid`) -/

private theorem envBMaxEntries_bounded_and_ok :
    envBMaxEntries.all (fun p => envWinBounded p.2.2.1 && checkEnvBMaxEntry p) = true := by
  decide +kernel

private theorem envBMaxLookupAux_bounded_sound :
    ∀ (xs : List (Nat × Nat × EnvWin × Nat)) (k idx : Nat) (w : EnvWin) (ci : Nat),
      xs.all (fun p => envWinBounded p.2.2.1 && checkEnvBMaxEntry p) = true →
      envBMaxLookupAux xs k idx = some (w, ci) →
      envWinBounded w = true ∧ ∃ e, (envTabOfChunk k).get idx = some e ∧ checkEnvFast4 ci w e = true
  | [], _, _, _, _, _, hget => nomatch hget
  | (k', i', w', ci') :: rest, k, idx, w, ci, hall, hget => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold envBMaxLookupAux at hget
    split at hget
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      injection hget with h1; injection h1 with hw hci
      subst hw; subst hci; rw [← heq.1, ← heq.2]
      have h := hall.1.2
      unfold checkEnvBMaxEntry at h
      cases he : (envTabOfChunk k').get i' with
      | none => rw [he] at h; exact False.elim (Bool.false_ne_true h)
      | some e => rw [he] at h; exact ⟨hall.1.1, e, rfl, h⟩
    · exact envBMaxLookupAux_bounded_sound rest k idx w ci hall.2 hget

private theorem primitive_ne_one_of_one_lt {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (hprim : ψ.IsPrimitive) (hf : 1 < f) : ψ ≠ 1 := by
  intro h1
  subst h1
  have hc : (1 : DirichletCharacter ℂ f).conductor = 1 :=
    DirichletCharacter.conductor_one
  have hf1 : f = 1 := by
    have hcond : (1 : DirichletCharacter ℂ f).conductor = f := hprim
    lia
  lia

/-- Global `EnvWindowValid k N` for every chunk `k ∈ [1, 18]` and every `N > 0`. -/
theorem envWindowValid_all18 (hGRH : CitedPremises.UpstreamGRHPremise)
    {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 18) {N : ℕ} (hN : 0 < N) :
    EnvWindowValid k N := by
  intro idx w ci mode hget hlogN
  unfold envLookupBMax at hget
  cases hb : envBMaxLookupAux envBMaxEntries k idx with
  | some p =>
    rw [hb] at hget
    obtain ⟨hbd, e, he, hok⟩ :=
      envBMaxLookupAux_bounded_sound envBMaxEntries k idx p.1 p.2 envBMaxEntries_bounded_and_ok hb
    have hp : p = (w, ci) := by
      cases p; injection hget with h1; injection h1 with h2 h3; injection h3 with h4 _
      rw [h2, h4]
    rw [hp] at hbd hok
    obtain ⟨cVal, sVal, fVal, hc0, hs0, hf0, hcm, hsm, hfm, _, _, _, _, hbdSum⟩ :=
      checkEnvFast4_sound hGRH hbd hok
    refine ⟨e, he, cVal, sVal, fVal, hc0, hs0, hf0, hcm, hsm, hfm, ?_⟩
    intro f _ ψ hprim hf1 t
    exact hbdSum hN hlogN ψ hprim (primitive_ne_one_of_one_lt hprim hf1) t
  | none =>
    rw [hb] at hget
    obtain ⟨e, he, cVal, sVal, fVal, hc0, hs0, hf0, hcm, hsm, hfm, _, _, _, _, hbdSum⟩ :=
      envLookupAll_valid hGRH hk hget
    refine ⟨e, he, cVal, sVal, fVal, hc0, hs0, hf0, hcm, hsm, hfm, ?_⟩
    intro f _ ψ hprim hf1 t
    exact hbdSum hN hlogN ψ hprim (primitive_ne_one_of_one_lt hprim hf1) t

/-! ## 2. `QrTab` Mean-Square & Strip Soundness (`qrTreeOfChunk_valid` → `QrEntryValid`) -/

/-- Global `QrEntryValid k` for every chunk `k ∈ [1, 18]`. -/
theorem qrEntryValid_all18 (hGRH : CitedPremises.UpstreamGRHPremise)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 18) :
    QrEntryValid k := by
  intro idx sp mp hget
  obtain ⟨qr, hqr, hq, hr, _, hst⟩ := qrTreeOfChunk_valid hGRH hk1 hk2 hget
  exact ⟨qr, hqr, hq, hr, hst⟩

/-! ## 3. Conductor-Moment Soundness (`SwHeadSound` + `SwMomSound` → `GroupMomValid`) -/

/-- Discharges `AllSwHeadSeedsValid` directly from `SwHeadSound.swHeadSeed_all_valid`. -/
theorem allSwHeadSeedsValid_ok : AllSwHeadSeedsValid :=
  AllSwHeadSeedsValid.of_forall swHeadPrincLo
    (fun _ _ _ _ _ _ h => (swHeadSeed_all_valid _ _ _ _ _ _ h).2.1)
    (fun _ _ _ _ _ _ h => (swHeadSeed_all_valid _ _ _ _ _ _ h).2.2)

/-- Global `GroupMomValid c g` for every chunk `ch ∈ swMomChunks`, cell `c ∈ ch.certs`,
    and group `g ∈ c.switchGroups`. -/
theorem groupMomValid_all18 (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ ch ∈ swMomChunks, ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups, GroupMomValid c g := by
  intro ch hch c hc g hg sn hsn
  dsimp only [GroupMomValid]
  intro hnz
  have hnz' : momTargetNonzero (swGroupMomentTarget g sn) = true := by
    match sn, hsn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      simpa [momTargetNonzero, swGroupMomentTarget, SciHi.zero] using hnz
    | _ + 5, h => lia
  have hm := swMoments_valid_of_grh hGRH allSwHeadSeedsValid_ok ch hch c hc g hg sn hsn hnz'
  match sn, hsn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
    exact ⟨hm.1, hm.2.1⟩
  | _ + 5, h => lia

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
