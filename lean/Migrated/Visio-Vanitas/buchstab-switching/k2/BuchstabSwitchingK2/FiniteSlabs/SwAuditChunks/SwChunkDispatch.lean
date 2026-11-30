import BuchstabSwitchingK2.FiniteSlabs.CoverBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckAll
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompExtraAll
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwPremisesGlue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Unified 18-Chunk Dispatch Bundle (`SwChunkDispatch`)

Bundles every already-verified switched witness across `allChunksTo3685` (`Chunk01..Chunk18`):
- `SwCellCheckAll` (`swCellCheck_01_ok .. swCellCheck_18_ok`, `kernelMoments_ok`),
- `SwDecompExtraAll` (`decompExtra_01_ok .. decompExtra_18_ok`),
- `SwPremisesGlue` (`envWindowValid_all18`, `qrEntryValid_all18`, `groupMomValid_all18`),
- `SwGapTrajAll` (`gapAll18_ok`),
- `SwBinValidSound` (`swBinOf_valid` lifted cleanly via `maxSwBinOf`),

so `SwitchedAllChunks.lean` only needs to snap in `SwDecompSound` and `SwTripleMassSound`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-- Lift `swBinOf_valid` directly from `1 ≤ j` and `j ≤ maxSwBinOf si` (matching `checkCellBasic` / `checkGroupFull`). -/
theorem swBinOf_valid_of_maxSwBin (hGRH : CitedPremises.UpstreamGRHPremise)
    {si j : ℕ} (hj1 : 1 ≤ j) (hjMax : j ≤ maxSwBinOf si) :
    SwBinFullValid si j (swBinOf si j) := by
  have hdom : (si = 16 ∧ j ≤ 282) ∨ (si = 8 ∧ j ≤ 600) ∨ (si = 4 ∧ j ≤ 455) ∨
      (si = 2 ∧ j ≤ 587) ∨ (si = 1 ∧ j ≤ 1199) := by
    by_cases h16 : si = 16
    · left; subst h16; exact ⟨rfl, hjMax⟩
    · by_cases h8 : si = 8
      · right; left; subst h8; exact ⟨rfl, hjMax⟩
      · by_cases h4 : si = 4
        · right; right; left; subst h4; exact ⟨rfl, hjMax⟩
        · by_cases h2 : si = 2
          · right; right; right; left; subst h2; exact ⟨rfl, hjMax⟩
          · by_cases h1 : si = 1
            · right; right; right; right; subst h1; exact ⟨rfl, hjMax⟩
            · have h0 : maxSwBinOf si = 0 := by
                match si with
                | 16 => exact absurd rfl h16
                | 8 => exact absurd rfl h8
                | 4 => exact absurd rfl h4
                | 2 => exact absurd rfl h2
                | 1 => exact absurd rfl h1
                | 0 => rfl
                | 3 => rfl
                | 5 => rfl
                | 6 => rfl
                | 7 => rfl
                | 9 => rfl
                | 10 => rfl
                | 11 => rfl
                | 12 => rfl
                | 13 => rfl
                | 14 => rfl
                | 15 => rfl
                | _ + 17 => rfl
              lia
  exact swBinOf_valid hGRH hj1 hdom

/-- Unfold `ch ∈ allChunksTo3685` into the 18 concrete chunks `chunk01 .. chunk18`. -/
theorem mem_allChunksTo3685_iff {ch : FiniteChunk} :
    ch ∈ allChunksTo3685 ↔
      ch = chunk01 ∨ ch = chunk02 ∨ ch = chunk03 ∨ ch = chunk04 ∨
      ch = chunk05 ∨ ch = chunk06 ∨ ch = chunk07 ∨ ch = chunk08 ∨
      ch = chunk09 ∨ ch = chunk10 ∨ ch = chunk11 ∨ ch = chunk12 ∨
      ch = chunk13 ∨ ch = chunk14 ∨ ch = chunk15 ∨ ch = chunk16 ∨
      ch = chunk17 ∨ ch = chunk18 := by
  simp only [allChunksTo3685, extChunks, allChunks,
    chunksFrom01, chunksFrom02, chunksFrom03, chunksFrom04, chunksFrom05,
    chunksFrom06, chunksFrom07, chunksFrom08, chunksFrom09, chunksFrom10,
    chunksFrom11, chunksFrom12, chunksFrom13, chunksFrom14, chunksFrom15, chunksFrom16,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- Master per-chunk bundle uniting all already-verified switched premises across `allChunksTo3685`. -/
structure SwChunkWitnessBundle (hGRH : CitedPremises.UpstreamGRHPremise)
    (ch : FiniteChunk) (k : ℕ) : Prop where
  hk1 : 1 ≤ k
  hk18 : k ≤ 18
  henvEq : ch.envTab = envTabOfChunk k
  hqrEq : ch.qrTab = chunkQrTabOf k
  hCellValid : ∀ c ∈ ch.certs, CellCheckValid inv128Val k c
  hDecompExtra : ∀ c ∈ ch.certs, checkCellDecompExtra k c = true
  hEnvValid : ∀ N : ℕ, 0 < N → EnvWindowValid k N
  hQrValid : QrEntryValid k
  hMomValid : ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups, GroupMomValid c g
  hGapValid : ∀ c ∈ ch.certs, ∀ g ∈ c.switchGroups,
    runSwGapDp28 (swBinOf c.stepInv) ((g.cap - 1) / 3) g.cap = some (gapValOf c.stepInv g.cap) ∧
    ceilDiv (gapValOf c.stepInv g.cap) SW18 ≤ g.sieveGapHi

private theorem mkBundle (hGRH : CitedPremises.UpstreamGRHPremise)
    (ch : FiniteChunk) (k : ℕ)
    (hk1 : 1 ≤ k) (hk18 : k ≤ 18)
    (henvEq : ch.envTab = envTabOfChunk k)
    (hqrEq : ch.qrTab = chunkQrTabOf k)
    (hmemMom : ch ∈ swMomChunks) (hmemGap : ch ∈ swGapChunks)
    (hCell : ∀ c ∈ ch.certs, CellCheckValid inv128Val k c)
    (hExtra : ∀ c ∈ ch.certs, checkCellDecompExtra k c = true) :
    SwChunkWitnessBundle hGRH ch k :=
  { hk1 := hk1
    hk18 := hk18
    henvEq := henvEq
    hqrEq := hqrEq
    hCellValid := hCell
    hDecompExtra := hExtra
    hEnvValid := fun _ hN => envWindowValid_all18 hGRH ⟨hk1, hk18⟩ hN
    hQrValid := qrEntryValid_all18 hGRH hk1 hk18
    hMomValid := fun c hc g hg => groupMomValid_all18 hGRH ch hmemMom c hc g hg
    hGapValid := fun c hc g hg => gapAll18_ok ch hmemGap c hc g hg }

/-- Every chunk `ch ∈ allChunksTo3685` carries its complete certified witness bundle `SwChunkWitnessBundle`. -/
theorem allChunksTo3685_witness_bundle (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ ch ∈ allChunksTo3685, ∃ k : ℕ, SwChunkWitnessBundle hGRH ch k := by
  intro ch hch
  rcases mem_allChunksTo3685_iff.mp hch with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,  mkBundle hGRH _ 1  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_01_ok decompExtra_01_ok⟩
  · exact ⟨2,  mkBundle hGRH _ 2  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_02_ok decompExtra_02_ok⟩
  · exact ⟨3,  mkBundle hGRH _ 3  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_03_ok decompExtra_03_ok⟩
  · exact ⟨4,  mkBundle hGRH _ 4  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_04_ok decompExtra_04_ok⟩
  · exact ⟨5,  mkBundle hGRH _ 5  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_05_ok decompExtra_05_ok⟩
  · exact ⟨6,  mkBundle hGRH _ 6  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_06_ok decompExtra_06_ok⟩
  · exact ⟨7,  mkBundle hGRH _ 7  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_07_ok decompExtra_07_ok⟩
  · exact ⟨8,  mkBundle hGRH _ 8  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_08_ok decompExtra_08_ok⟩
  · exact ⟨9,  mkBundle hGRH _ 9  (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_09_ok decompExtra_09_ok⟩
  · exact ⟨10, mkBundle hGRH _ 10 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_10_ok decompExtra_10_ok⟩
  · exact ⟨11, mkBundle hGRH _ 11 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_11_ok decompExtra_11_ok⟩
  · exact ⟨12, mkBundle hGRH _ 12 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_12_ok decompExtra_12_ok⟩
  · exact ⟨13, mkBundle hGRH _ 13 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_13_ok decompExtra_13_ok⟩
  · exact ⟨14, mkBundle hGRH _ 14 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_14_ok decompExtra_14_ok⟩
  · exact ⟨15, mkBundle hGRH _ 15 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_15_ok decompExtra_15_ok⟩
  · exact ⟨16, mkBundle hGRH _ 16 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_16_ok decompExtra_16_ok⟩
  · exact ⟨17, mkBundle hGRH _ 17 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_17_ok decompExtra_17_ok⟩
  · exact ⟨18, mkBundle hGRH _ 18 (by decide) (by decide) rfl rfl (by simp [swMomChunks]) (by simp [swGapChunks]) swCellCheck_18_ok decompExtra_18_ok⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
