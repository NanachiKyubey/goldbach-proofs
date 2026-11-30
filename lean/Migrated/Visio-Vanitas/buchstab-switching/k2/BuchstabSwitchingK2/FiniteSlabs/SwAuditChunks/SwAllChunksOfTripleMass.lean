import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundStripsA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwChunkDispatch
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompSound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedAll
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointAll

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Full 18-Chunk Switched Closure Parameterized by `SwTripleMassSound` (`SwAllChunksOfTripleMass`)

Glues `SwChunkDispatch` (all 204 `SwCellCheck` shards + `SwDecompExtraAll` + `SwPremisesGlue`
+ `SwGapTrajAll` + `SwBinValidSound`) into `SwDecompSound.cell_switched_bound_of_decomp`,
using `GroupSmoothedMassHyp.mono_of_le` so `SwTripleMassSound` only needs to bound the
principal smoothed mass using the certificate upper bounds `g.volumeRatioHi / SCALE` and
`g.sieveGapHi / SCALE`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

private theorem cell_basic_and_group_extract {inv128 : ℕ → ℤ} {k N : ℕ} {c : FiniteCellCert}
    (hCell : CellCheckValid inv128 k c)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ)) :
    maxSwBinOf c.stepInv ≠ 0 ∧ 0 < c.stepInv ∧ 0 < c.bDen ∧
    2 ≤ N ∧ 0 < N ∧ c.zBin ≤ maxSwBinOf c.stepInv ∧
    2 ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) ∧
    16 * c.bNum ≤ c.bDen * 2 ^ 64 ∧ 16 * c.zBin ≤ c.stepInv * 2 ^ 64 ∧
    16 * c.zBin ≤ c.stepInv * 2 ^ 16 ∧
    harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ) ∧
    (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) ∧
    ∀ g ∈ c.switchGroups,
      c.zBin ≤ (g.cap - 1) / 3 ∧ (g.cap - 1) / 3 < c.yBin ∧
      3 * ((g.cap - 1) / 3) < g.cap ∧
      16 * ((g.cap - 1) / 3) ≤ c.stepInv * 2 ^ 64 ∧
      (g.cap - 1) / 3 ≤ maxSwBinOf c.stepInv ∧
      g.families.length % 2 = 0 ∧
      (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true ∧
      ∃ mpId : ℕ,
        checkVolumeRatioCert28 c (swBinOf c.stepInv) g (missPrimesById mpId) = true ∧
        checkMissConsec c.zBin c.stepInv (missPrimesById mpId) = true := by
  obtain ⟨fsiQ, fsiR, kStart, kEnd, gMpIds, _, _, _, _, _, _, _, hFull⟩ := hCell
  unfold checkCellFull at hFull
  dsimp only at hFull
  have hcond_f : (!checkCellBasic c || !checkCellTiling k c ||
      (fsiQ % c.stepInv != 0) ||
      ((buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)).fsiR % c.stepInv != 0)) = false := by
    cases h : (!checkCellBasic c || !checkCellTiling k c ||
        (fsiQ % c.stepInv != 0) ||
        ((buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)).fsiR % c.stepInv != 0))
    · rfl
    · simp [h] at hFull
  simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at hFull
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond_f
  have hBasic : checkCellBasic c = true := hcond_f.1.1.1
  unfold checkCellBasic at hBasic
  dsimp only at hBasic
  have hnz : (maxSwBinOf c.stepInv == 0 || c.aDen == 0 || c.bDen == 0) = false := by
    cases h : (maxSwBinOf c.stepInv == 0 || c.aDen == 0 || c.bDen == 0)
    · rfl
    · simp [h] at hBasic
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq, bltInt_eq,
    decide_eq_true_eq] at hBasic
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
  have hmax : maxSwBinOf c.stepInv ≠ 0 := hnz.1.1
  have haDen : 0 < c.aDen := Nat.pos_of_ne_zero hnz.1.2
  have hbDen : 0 < c.bDen := Nat.pos_of_ne_zero hnz.2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha42, _⟩, hb64⟩, hz64⟩, h4z⟩, _⟩, _⟩, hzmax⟩, hJ4⟩, _⟩, _⟩, _⟩, _⟩ := hBasic
  obtain ⟨hsi, hz16⟩ := swBin_zBin_bound hmax hzmax
  have ha_ge : (42 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr haDen)]
    have h42' : (4283 : ℝ) * (c.aDen : ℝ) ≤ 100 * (c.aNum : ℝ) := by exact_mod_cast ha42
    have hda : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr haDen
    linarith
  have hlogN_ge : (42 : ℝ) ≤ Real.log (N : ℝ) := ha_ge.trans hlo
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hle1 : N ≤ 1 := by lia
    have hlog0 : Real.log (N : ℝ) = 0 := by interval_cases N <;> simp
    linarith
  have hz_exp : (2 : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
    have h4 : (4 : ℝ) ≤ (c.zBin : ℝ) / (c.stepInv : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]
      exact_mod_cast h4z
    calc (2 : ℝ) ≤ (4 : ℝ) + 1 := by norm_num
      _ ≤ Real.exp 4 := Real.add_one_le_exp 4
      _ ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := Real.exp_le_exp.mpr h4
  have hH_le4 : harmonicSum c.primeLogSteps ≤ 4 := by
    unfold harmonicSum
    calc ∑ x ∈ Finset.Icc 1 c.primeLogSteps, (1 : ℝ) / (x : ℝ)
        ≤ ∑ _x ∈ Finset.Icc 1 c.primeLogSteps, (1 : ℝ) :=
          Finset.sum_le_sum fun x hx => by
            have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hx).1
            exact div_le_one_of_le₀ hx1 (by linarith)
      _ = (c.primeLogSteps : ℝ) := by simp
      _ ≤ 4 := by exact_mod_cast hJ4
  have hH_le : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ) :=
    hH_le4.trans (by linarith)
  have hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    have hJ4R : (c.primeLogSteps : ℝ) ≤ 4 := by exact_mod_cast hJ4
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hgo : ∀ (gs : List SwitchGroupCert) (ms : List ℕ),
      checkCellFull.goGroups k fsiQ c
        (evalCellProfs inv128 (buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)) c fsiQ) gs ms = true →
      ∀ g ∈ gs, ∃ mpId : ℕ,
        checkGroupFull k fsiQ c
          (evalCellProfs inv128 (buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)) c fsiQ) g mpId = true := by
    intro gs
    induction gs with
    | nil => intro _ _ _ hg; exact nomatch hg
    | cons g rest ih =>
      intro ms h g' hg'
      cases ms with
      | nil =>
        simp only [checkCellFull.goGroups, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hg' with rfl | hr
        · exact ⟨0, h.1⟩
        · exact ih [] h.2 g' hr
      | cons m ms' =>
        simp only [checkCellFull.goGroups, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hg' with rfl | hr
        · exact ⟨m, h.1⟩
        · exact ih ms' h.2 g' hr
  refine ⟨hmax, hsi, hbDen, hN2, by lia, hzmax, hz_exp, hb64, hz64, hz16, hH_le, hK, fun g hg => ?_⟩
  obtain ⟨mpId, hGrp⟩ := hgo c.switchGroups gMpIds hFull g hg
  unfold checkGroupFull at hGrp
  dsimp only at hGrp
  set okG := (decide (1 ≤ g.cap) && decide (c.zBin ≤ (g.cap - 1) / 3) &&
    decide ((g.cap - 1) / 3 < c.yBin) && decide (3 * ((g.cap - 1) / 3) < g.cap) &&
    decide (16 * ((g.cap - 1) / 3) ≤ c.stepInv * 2 ^ 64) && decide ((g.cap - 1) / 3 ≤ maxSwBinOf c.stepInv) &&
    bleInt 0 g.sieveGapHi && bleInt 0 g.smoothedMassHi &&
    bleInt 0 g.volumeRatioHi && bleInt 0 g.endHi &&
    (g.families.length % 2 == 0))
  have hokG : okG = true := by
    cases h : okG
    · simp [h] at hGrp
    · rfl
  simp only [hokG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hGrp
  set mp := missPrimesById mpId
  have h3c : (!checkEndFeeCert c g || !checkVolumeRatioCert28 c (swBinOf c.stepInv) g mp ||
      !checkMissConsec c.zBin c.stepInv mp) = false := by
    cases h : (!checkEndFeeCert c g || !checkVolumeRatioCert28 c (swBinOf c.stepInv) g mp ||
        !checkMissConsec c.zBin c.stepInv mp)
    · rfl
    · simp [h] at hGrp
  simp only [h3c, Bool.false_eq_true, ↓reduceIte] at hGrp
  have hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true := by
    cases h : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2)
    · simp [h] at hGrp
    · rfl
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq, bleInt_eq, beq_iff_eq] at hokG
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h3c
  exact ⟨hokG.1.1.1.1.1.1.1.1.1.2, hokG.1.1.1.1.1.1.1.1.2, hokG.1.1.1.1.1.1.1.2,
    hokG.1.1.1.1.1.1.2, hokG.1.1.1.1.1.2, hokG.2, hpairs, mpId, h3c.1.2, h3c.2⟩

private theorem mkFullBundle (hGRH : CitedPremises.UpstreamGRHPremise)
    (ch : FiniteChunk) (k : ℕ)
    (hk1 : 1 ≤ k) (hk18 : k ≤ 18)
    (henvEq : ch.envTab = envTabOfChunk k)
    (hqrEq : ch.qrTab = chunkQrTabOf k)
    (hmemMom : ch ∈ swMomChunks) (hmemGap : ch ∈ swGapChunks)
    (hCell : ∀ c ∈ ch.certs, CellCheckValid inv128Val k c)
    (hExtra : ∀ c ∈ ch.certs, checkCellDecompExtra k c = true)
    (hF1 : ∀ c ∈ ch.certs, CellSmoothedF1RoundedValid inv128Val k c)
    (hDisj : ∀ c ∈ ch.certs, checkCellDisjointAndBnd k c = true) :
    SwChunkWitnessBundle hGRH ch k ∧
    (∀ c ∈ ch.certs, CellSmoothedF1RoundedValid inv128Val k c) ∧
    (∀ c ∈ ch.certs, checkCellDisjointAndBnd k c = true) :=
  ⟨{ hk1 := hk1
     hk18 := hk18
     henvEq := henvEq
     hqrEq := hqrEq
     hCellValid := hCell
     hDecompExtra := hExtra
     hEnvValid := fun _ hN => envWindowValid_all18 hGRH ⟨hk1, hk18⟩ hN
     hQrValid := qrEntryValid_all18 hGRH hk1 hk18
     hMomValid := fun c hc g hg => groupMomValid_all18 hGRH ch hmemMom c hc g hg
     hGapValid := fun c hc g hg => gapAll18_ok ch hmemGap c hc g hg },
   hF1, hDisj⟩

private theorem allChunksTo3685_full_bundle (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ ch ∈ allChunksTo3685, ∃ k : ℕ,
      SwChunkWitnessBundle hGRH ch k ∧
      (∀ c ∈ ch.certs, CellSmoothedF1RoundedValid inv128Val k c) ∧
      (∀ c ∈ ch.certs, checkCellDisjointAndBnd k c = true) := by
  intro ch hch
  rcases mem_allChunksTo3685_iff.mp hch with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,  mkFullBundle hGRH _ 1  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_01_ok decompExtra_01_ok swF1Rounded_01_ok groupDisjoint_01_ok⟩
  · exact ⟨2,  mkFullBundle hGRH _ 2  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_02_ok decompExtra_02_ok swF1Rounded_02_ok groupDisjoint_02_ok⟩
  · exact ⟨3,  mkFullBundle hGRH _ 3  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_03_ok decompExtra_03_ok swF1Rounded_03_ok groupDisjoint_03_ok⟩
  · exact ⟨4,  mkFullBundle hGRH _ 4  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_04_ok decompExtra_04_ok swF1Rounded_04_ok groupDisjoint_04_ok⟩
  · exact ⟨5,  mkFullBundle hGRH _ 5  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_05_ok decompExtra_05_ok swF1Rounded_05_ok groupDisjoint_05_ok⟩
  · exact ⟨6,  mkFullBundle hGRH _ 6  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_06_ok decompExtra_06_ok swF1Rounded_06_ok groupDisjoint_06_ok⟩
  · exact ⟨7,  mkFullBundle hGRH _ 7  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_07_ok decompExtra_07_ok swF1Rounded_07_ok groupDisjoint_07_ok⟩
  · exact ⟨8,  mkFullBundle hGRH _ 8  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_08_ok decompExtra_08_ok swF1Rounded_08_ok groupDisjoint_08_ok⟩
  · exact ⟨9,  mkFullBundle hGRH _ 9  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_09_ok decompExtra_09_ok swF1Rounded_09_ok groupDisjoint_09_ok⟩
  · exact ⟨10, mkFullBundle hGRH _ 10 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_10_ok decompExtra_10_ok swF1Rounded_10_ok groupDisjoint_10_ok⟩
  · exact ⟨11, mkFullBundle hGRH _ 11 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_11_ok decompExtra_11_ok swF1Rounded_11_ok groupDisjoint_11_ok⟩
  · exact ⟨12, mkFullBundle hGRH _ 12 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_12_ok decompExtra_12_ok swF1Rounded_12_ok groupDisjoint_12_ok⟩
  · exact ⟨13, mkFullBundle hGRH _ 13 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_13_ok decompExtra_13_ok swF1Rounded_13_ok groupDisjoint_13_ok⟩
  · exact ⟨14, mkFullBundle hGRH _ 14 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_14_ok decompExtra_14_ok swF1Rounded_14_ok groupDisjoint_14_ok⟩
  · exact ⟨15, mkFullBundle hGRH _ 15 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_15_ok decompExtra_15_ok swF1Rounded_15_ok groupDisjoint_15_ok⟩
  · exact ⟨16, mkFullBundle hGRH _ 16 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_16_ok decompExtra_16_ok swF1Rounded_16_ok groupDisjoint_16_ok⟩
  · exact ⟨17, mkFullBundle hGRH _ 17 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_17_ok decompExtra_17_ok swF1Rounded_17_ok groupDisjoint_17_ok⟩
  · exact ⟨18, mkFullBundle hGRH _ 18 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_18_ok decompExtra_18_ok swF1Rounded_18_ok groupDisjoint_18_ok⟩

/-- **Complete 18-chunk switched closure parameterized ONLY by the per-cell `SwTripleMassSound` theorem**:
    supplies `CellCheckValid`, `CellSmoothedF1RoundedValid` (`SwF1RoundedAll`), `checkCellDecompExtra`,
    and `checkCellDisjointAndBnd` (`SwGroupDisjointAll`), consumes
    `GroupSmoothedMassHyp k c g N (g.volumeRatioHi / SCALE) (g.sieveGapHi / SCALE)`, and outputs
    the exact `SwitchedAll18BoundHyp` signature required by
    `OrdinaryAllChunks.finite_slab_4e18_to_1e1600_of_switched` and `AllEvenAssembly`. -/
theorem switched_all18_bound_of_tripleMass
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hTM : ∀ (k : ℕ) (c : FiniteCellCert) (N : ℕ),
      1 ≤ k → k ≤ 18 →
      CellCheckValid inv128Val k c →
      CellSmoothedF1RoundedValid inv128Val k c →
      checkCellDecompExtra k c = true →
      checkCellDisjointAndBnd k c = true →
      Even N →
      (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
      Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
      ∀ g ∈ c.switchGroups,
        GroupSmoothedMassHyp k c g N
          ((g.volumeRatioHi : ℝ) / (SCALE : ℝ))
          ((g.sieveGapHi : ℝ) / (SCALE : ℝ))) :
    ∀ ch ∈ allChunksTo3685, ∀ c ∈ ch.certs,
      checkCellCert sharedGridsExt sharedHeads ch.dpTab ch.envTab ch.qrTab c = true →
      ∀ totMainHi totRemHi totEndHi : ℤ,
        foldSwitchGroups sharedGridsExt ch.envTab ch.qrTab c c.switchGroups 0 0 0 =
          some (totMainHi, totRemHi, totEndHi) →
        ∀ N : ℕ, Even N →
          (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
          Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
          let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
          let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
          switchedTripleSum c.mode N Z Y ≤
            (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) *
              (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  intro ch hch c hc _hchk totMainHi totRemHi totEndHi hFold N heven hlo hhi
  obtain ⟨k, hb, hF1All, hDisjAll⟩ := allChunksTo3685_full_bundle hGRH ch hch
  have hCell := hb.hCellValid c hc
  have hExtra := hb.hDecompExtra c hc
  have hF1 := hF1All c hc
  have hDisj := hDisjAll c hc
  have hFold' : foldSwitchGroups sharedGridsExt (envTabOfChunk k) (chunkQrTabOf k)
      c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi) := by
    rw [← hb.henvEq, ← hb.hqrEq]; exact hFold
  obtain ⟨hmax, hsi, _hbDen, hN2, hN_pos, hzmax, hz_exp, hb64, hz64, hz16, hH_le, hK, hGrpAll⟩ :=
    cell_basic_and_group_extract hCell hlo
  have hEx := hExtra
  unfold checkCellDecompExtra at hEx
  simp only [Bool.and_eq_true] at hEx
  have hh_le : headBinsFor c.stepInv c.swFoldPrime ≤ c.zBin := Nat.ble_eq.mp hEx.1.1
  have hbins_valid : ∀ j ∈ Finset.Icc 1 (maxSwBinOf c.stepInv),
      SwBin18Valid c.stepInv j (swBinOf c.stepInv j) :=
    fun j hj => (swBinOf_valid_of_maxSwBinOf hGRH hmax (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).binValid
  refine cell_switched_bound_of_decomp hGRH heven hlo hhi hFold' hCell hExtra
    (hb.hEnvValid N hN_pos) hb.hQrValid (hb.hMomValid c hc)
    (fun g hg => ⟨gapValOf c.stepInv g.cap, hb.hGapValid c hc g hg⟩) (fun g hg => ?_)
  obtain ⟨hz_le_cut, hcut_lt_y, hcap3, hcut64, hcut_le, hlen, hpairs, mpId, hVolRat, hMiss⟩ := hGrpAll g hg
  have hExtra_g : checkGroupDecompExtra k c g = true := List.all_eq_true.mp hEx.2 g hg
  have hTM_g := hTM k c N hb.hk1 hb.hk18 hCell hF1 hExtra hDisj heven hlo hhi g hg
  set Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
  set zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
  have hvr0 : 0 ≤ sieveVolume N zs / sieveVolume N Z :=
    div_nonneg (sieveVolume_pos_of_even heven zs).le (sieveVolume_pos_of_even heven Z).le
  have hvr_le : sieveVolume N zs / sieveVolume N Z ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) :=
    checkVolumeRatioCert28_sound hVolRat heven hN_pos hz_exp hhi hb64 hcut64 hz64
      (fun j hj => hbins_valid j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; lia,
        (Finset.mem_Icc.mp hj).2.trans hcut_le⟩))
      (checkMissConsec_sound hsi hz16 hMiss)
  obtain ⟨_, _, _, _, _, hpr_all, _, _, _, _⟩ :=
    sw_sieve_TH_and_allPrimes hGRH heven hmax hcut_le hh_le hz_le_cut hcap3
  have hgap_nn : 0 ≤ (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1))
      (swDecompAllPrimes c.stepInv ((g.cap - 1) / 3))).1 g.cap :=
    (rosserExpectedGap_nonneg _ fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hpr_all q hq).2
      refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]; linarith).1 g.cap
  have hgap_le : (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1))
      (swDecompAllPrimes c.stepInv ((g.cap - 1) / 3))).1 g.cap ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ) := by
    obtain ⟨hrun, hceil⟩ := hb.hGapValid c hc g hg
    have hrun_le := runSwGapDp28_sound hsi hcap3
      (fun j hj => hbins_valid j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans hcut_le⟩)) hrun
    have hsw : (SW28 : ℝ) = (SW18 : ℝ) * (SCALE : ℝ) := by norm_num [SW28, SW18, SCALE]
    have hsc_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
    have hc1 : (gapValOf c.stepInv g.cap : ℝ) / (SW28 : ℝ) ≤
        (ceilDiv (gapValOf c.stepInv g.cap) SW18 : ℝ) / (SCALE : ℝ) := by
      rw [hsw, ← div_div]
      exact div_le_div_of_nonneg_right (tm_div_le_ceilDiv _ (by norm_num [SW18])) hsc_pos.le
    have hc2 : (ceilDiv (gapValOf c.stepInv g.cap) SW18 : ℝ) / (SCALE : ℝ) ≤
        (g.sieveGapHi : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hceil) hsc_pos.le
    exact hrun_le.trans (hc1.trans hc2)
  exact GroupSmoothedMassHyp.mono_of_le heven hN2 hsi hcut_lt_y hH_le hK hlen hpairs hExtra_g
    hTM_g hvr0 hvr_le (by linarith) hgap_le

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
