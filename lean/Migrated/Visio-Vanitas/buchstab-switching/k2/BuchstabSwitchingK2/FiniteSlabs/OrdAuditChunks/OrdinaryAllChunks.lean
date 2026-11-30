import BuchstabSwitchingK2.FiniteSlabs.CoverBridge
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertAudit
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TreeMaxLogData
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdAll18

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Complete Ordinary-Side 18-Chunk Soundness Bridge (`OrdinaryAllChunks.lean`)

Combines:
- `PureGRHSchoenfeld` + `PrimeGridMidSound` (discharging ALL 5 `PrimeGridValid` grids
  directly from `hGRH : CitedPremises.UpstreamGRHPremise`),
- `GlobalAuditCerts` (kernel moments, `betaZeroTab`, `quadBins`, `treeMetaTab_bound`,
  `noPruned_ch03..18`, and all per-cell structural & cap invariants across `Chunk01..Chunk18`),
- `OrdAuditChunks.TreeMaxLogData` + `OrdAuditChunks.OrdAll18` (pure-kernel `decide +kernel`
  ordinary DP, scalar, pruned-row, and tree-cap certificates across all `1,885` cells),
- `OrdinaryCertAudit.build_primeGridHyp` + `build_progressionBoundHyp` + `CoverBridge`,

to export:
1. `ordinary_all18_hyp`: builds BOTH `PrimeGridHyp` and `ProgressionBoundHyp` for every cell `c`
   in `allChunksTo3685` (`Chunk01..Chunk18` on `[4283/100, 3685]`).
2. `finite_slab_4e18_to_1e1600_of_switched`: snaps directly onto any switched-side triple-sum
   bound over `allChunksTo3685` to prove `∀ N ∈ [4 * 10^18, 10^1600], Even N → ∃ p m, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped ArithmeticFunction.Omega

/-- Validity of the `10^(-18)`-scaled prime-bin tables (`PrimeBins18Data.bins18For`) on the
    exact `zBin` ranges used across `Chunk01..Chunk18`. -/
def Bins18ValidHyp : Prop :=
  (∀ j, 1 ≤ j → j ≤ 76 → PrimeBin18Valid 16 j (bins18For 16 j)) ∧
  (∀ j, 1 ≤ j → j ≤ 174 → PrimeBin18Valid 8 j (bins18For 8 j)) ∧
  (∀ j, 1 ≤ j → j ≤ 132 → PrimeBin18Valid 4 j (bins18For 4 j)) ∧
  (∀ j, 1 ≤ j → j ≤ 170 → PrimeBin18Valid 2 j (bins18For 2 j)) ∧
  (∀ j, 1 ≤ j → j ≤ 348 → PrimeBin18Valid 1 j (bins18For 1 j))

/-- Validity of the `10^(-18)`-scaled folded head profiles (`PrimeBins18Data.headProf18`) for
    the 3 folded configurations `(16, 47)`, `(8, 47)`, `(8, 19)` used across `Chunk01..Chunk12`. -/
def FoldedHeadProf18Hyp : Prop :=
  (∀ cap, HeadProfValid 16 47 false cap (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2) ∧
  (∀ cap, HeadProfValid 16 47 true cap (headProf18 16 47 true).2.1 (headProf18 16 47 true).2.2) ∧
  (∀ cap, HeadProfValid 8 47 false cap (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2) ∧
  (∀ cap, HeadProfValid 8 47 true cap (headProf18 8 47 true).2.1 (headProf18 8 47 true).2.2) ∧
  (∀ cap, HeadProfValid 8 19 false cap (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2) ∧
  (∀ cap, HeadProfValid 8 19 true cap (headProf18 8 19 true).2.1 (headProf18 8 19 true).2.2)

/-! ## 1. Pure-Kernel `zBin` & Zero-Rest Auxiliaries -/

private def maxZFor (stepInv : Nat) : Nat :=
  if stepInv == 16 then 76
  else if stepInv == 8 then 174
  else if stepInv == 4 then 132
  else if stepInv == 2 then 170
  else if stepInv == 1 then 348
  else 0

private def checkCellOrdRange (c : FiniteCellCert) : Bool :=
  Nat.ble c.zBin (maxZFor c.stepInv) &&
  (!(c.ordFoldPrime != 0) ||
    ((c.stepInv == 16 && c.ordFoldPrime == 47) ||
     (c.stepInv == 8 && (c.ordFoldPrime == 47 || c.ordFoldPrime == 19))))

private theorem ordRange_all18 :
    allChunksTo3685.all (fun ch => ch.certs.all checkCellOrdRange) = true := by
  decide +kernel

private def bins18ZeroRest (si zMax : Nat) : Bool :=
  (List.range zMax).all (fun i => (bins18For si (i + 1)).restCountHi == SciHi18.zero)

private theorem bins18_16_zeroRest : bins18ZeroRest 16 76 = true := by decide +kernel
private theorem bins18_8_zeroRest : bins18ZeroRest 8 44 = true := by decide +kernel

private theorem ch01_pruned_z_bound :
    chunk01.certs.all (fun c =>
      (c.stepInv == 16 && Nat.ble c.zBin 76) || (c.stepInv == 8 && Nat.ble c.zBin 44)) = true := by
  decide +kernel

private theorem ch02_pruned_z_bound :
    chunk02.certs.all (fun c => c.stepInv == 8 && Nat.ble c.zBin 44) = true := by
  decide +kernel

/-! ## 2. `checkCellTreeCap` Soundness (`htreeCap_le`) -/

private lemma tokenListLen_eq_foldl_aux (toks : List ℕ) (acc : ℕ) :
    toks.foldl (fun a tok => a + tok % 512) acc = acc + tokenListLen toks := by
  induction toks generalizing acc with
  | nil => simp [tokenListLen]
  | cons tok rest ih =>
    simp only [List.foldl_cons, tokenListLen]
    rw [ih (acc + tok % 512), Nat.add_assoc]

private lemma checkRunLoopTreeCap_sound {dpTab : DpRowTab} {treeMaxLog18 : ℕ → ℤ}
    {c : FiniteCellCert} {pPower : ℕ} :
    ∀ (rem j₀ rowIdx₀ step j rowIdx : ℕ),
      checkRunLoopTreeCap dpTab treeMaxLog18 c pPower rem j₀ rowIdx₀ step = true →
      InRunLoop rem j₀ rowIdx₀ step j rowIdx →
      checkTreeCapRowAt dpTab treeMaxLog18 c pPower j rowIdx = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ ⟨_, hk, _⟩; exact absurd hk (Nat.not_lt_zero _)
  | succ rem ih =>
    intro j₀ rowIdx₀ step j rowIdx hchk ⟨k, hk, hj, hr⟩
    unfold checkRunLoopTreeCap at hchk
    simp only [Bool.and_eq_true] at hchk
    cases k with
    | zero =>
      simp only [Nat.add_zero, Nat.zero_mul] at hj hr
      rw [hj, hr]; exact hchk.1
    | succ k' =>
      refine ih (j₀ + 1) (rowIdx₀ + step) step j rowIdx hchk.2 ⟨k', Nat.lt_of_succ_lt_succ hk, ?_, ?_⟩
      · lia
      · rw [hr, Nat.succ_mul]; lia

private lemma checkTokenListTreeCap_sound {dpTab : DpRowTab} {treeMaxLog18 : ℕ → ℤ}
    {c : FiniteCellCert} {pPower : ℕ} :
    ∀ (j₀ : ℕ) (toks : List ℕ) (j rowIdx : ℕ),
      checkTokenListTreeCap dpTab treeMaxLog18 c pPower j₀ toks = true →
      InTokenList j₀ toks j rowIdx →
      checkTreeCapRowAt dpTab treeMaxLog18 c pPower j rowIdx = true := by
  intro j₀ toks
  induction toks generalizing j₀ with
  | nil => intro _ _ _ h; exact False.elim h
  | cons tok rest ih =>
    intro j rowIdx hchk hin
    unfold checkTokenListTreeCap at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hin with h1 | h2
    · exact checkRunLoopTreeCap_sound _ _ _ _ j rowIdx hchk.1 h1
    · exact ih (j₀ + tok % 512) j rowIdx hchk.2 h2

private lemma checkWitRunTreeCap_sound {dpTab : DpRowTab} {treeMaxLog18 : ℕ → ℤ}
    {c : FiniteCellCert} {pPower : ℕ} :
    ∀ (j₀ : ℕ) (tr : WitRunTree) (jEnd : ℕ),
      checkWitRunTreeCap dpTab treeMaxLog18 c pPower j₀ tr = some jEnd →
      jEnd = j₀ + witRunTreeLen tr ∧
      ∀ j rowIdx, InWitRunTree j₀ tr j rowIdx →
        checkTreeCapRowAt dpTab treeMaxLog18 c pPower j rowIdx = true := by
  intro j₀ tr
  induction tr generalizing j₀ with
  | empty =>
    intro jEnd h
    simp only [checkWitRunTreeCap, Option.some.injEq] at h
    exact ⟨by simp [witRunTreeLen, h], fun _ _ hin => False.elim hin⟩
  | leaf toks =>
    intro jEnd h
    unfold checkWitRunTreeCap at h
    by_cases htok : checkTokenListTreeCap dpTab treeMaxLog18 c pPower j₀ toks = true
    · simp only [htok, ↓reduceIte, Option.some.injEq] at h
      refine ⟨by rw [← h, tokenListLen_eq_foldl_aux]; simp [witRunTreeLen], fun j rowIdx hin => ?_⟩
      exact checkTokenListTreeCap_sound j₀ toks j rowIdx htok hin
    · simp only [htok, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | branch l r ihl ihr =>
    intro jEnd h
    unfold checkWitRunTreeCap at h
    cases hl : checkWitRunTreeCap dpTab treeMaxLog18 c pPower j₀ l with
    | none => simp [hl] at h
    | some jMid =>
      simp only [hl] at h
      obtain ⟨hmid, hlin⟩ := ihl j₀ jMid hl
      obtain ⟨hend, hrin⟩ := ihr jMid jEnd h
      refine ⟨by simp [witRunTreeLen, hend, hmid, Nat.add_assoc], fun j rowIdx hin => ?_⟩
      rcases hin with h1 | h2
      · exact hlin j rowIdx h1
      · exact hrin j rowIdx (hmid ▸ h2)

theorem checkCellTreeCap_sound {dpTab : DpRowTab} {c : FiniteCellCert} {np : ℕ}
    (hsi : 0 < c.stepInv) (haDen : 0 < c.aDen)
    (hpr : checkCellPrunedRows sharedGridsExt dpTab sharedTreeMaxLogTab.get c np = true)
    (htc : checkCellTreeCap dpTab sharedTreeMaxLogTab.get c = true) :
    ∀ pPower j rowIdx md treeIdx totNoExtraHi,
      CellUsesRow c pPower j rowIdx →
      dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi) →
      ((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) +
        ((computeTreeMoments18 (sharedTreeEntries.getD treeIdx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2 : ℝ) /
          (OrdS18 : ℝ) ≤
        (c.aNum : ℝ) / (c.aDen : ℝ) := by
  intro pPower j rowIdx md treeIdx totNoExtraHi huse hrow
  -- First get `treeIdx < sharedTreeEntries.length` from `checkCellPrunedRows` + `treeMetaTab_bound`
  have hprRow := checkCellPrunedRows_sound hpr huse
  unfold checkPrunedRowAt at hprRow
  rw [hrow] at hprRow
  have htm_exists : ∃ tm, sharedGridsExt.treeMetaTab.get treeIdx = some tm := by
    cases htm : sharedGridsExt.treeMetaTab.get treeIdx with
    | none => simp [htm] at hprRow
    | some tm => exact ⟨tm, rfl⟩
  rcases htm_exists with ⟨tm, htm⟩
  have hlt_ent : treeIdx < sharedTreeEntries.length := treeMetaTab_bound treeIdx tm htm
  have htLog_eq : sharedTreeMaxLogTab.get treeIdx =
      (computeTreeMoments18 (sharedTreeEntries.getD treeIdx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2 :=
    sharedTreeMaxLogTab_eq treeIdx hlt_ent
  -- Extract `checkTreeCapRowAt = true`
  unfold checkCellTreeCap at htc
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at htc
  rcases htc with ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩
  have hcapRow : checkTreeCapRowAt dpTab sharedTreeMaxLogTab.get c pPower j rowIdx = true := by
    rcases huse with ⟨rfl, hin⟩ | ⟨rfl, hin⟩
    · exact (checkWitRunTreeCap_sound _ _ _ h1).2 j rowIdx hin
    · exact (checkWitRunTreeCap_sound _ _ _ h2).2 j rowIdx hin
  unfold checkTreeCapRowAt at hcapRow
  rw [hrow] at hcapRow
  dsimp only at hcapRow
  set tLog18 : ℤ := sharedTreeMaxLogTab.get treeIdx
  simp only [bltInt_eq, bleInt_eq, decide_eq_true_eq] at hcapRow
  have hnn : 0 ≤ tLog18 := by
    by_contra hneg
    have hlt : tLog18 < 0 := by lia
    simp [hlt] at hcapRow
  have hnot_lt : ¬ tLog18 < 0 := by lia
  simp only [hnot_lt, ↓reduceIte] at hcapRow
  have hle_int : ((pPower * j * OrdS18.toNat + tLog18.toNat * c.stepInv : ℕ) : ℤ) * (c.aDen : ℤ) ≤
      (c.aNum : ℤ) * ((c.stepInv * OrdS18.toNat : ℕ) : ℤ) := of_decide_eq_true hcapRow
  have htNat : (tLog18.toNat : ℝ) = (tLog18 : ℝ) := by
    have : (tLog18.toNat : ℤ) = tLog18 := Int.toNat_of_nonneg hnn
    exact_mod_cast this
  have hS18_pos : (0 : ℝ) < (OrdS18 : ℝ) := by norm_num [OrdS18]
  have hS18_nat : (OrdS18.toNat : ℝ) = (OrdS18 : ℝ) := by norm_num [OrdS18]
  have hsiR : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have haDenR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr haDen
  have hle_R : (((pPower * j : ℕ) : ℝ) * (OrdS18 : ℝ) + (tLog18 : ℝ) * (c.stepInv : ℝ)) * (c.aDen : ℝ) ≤
      (c.aNum : ℝ) * ((c.stepInv : ℝ) * (OrdS18 : ℝ)) := by
    have h1 : (((pPower * j * OrdS18.toNat + tLog18.toNat * c.stepInv : ℕ) : ℤ) : ℝ) * ((c.aDen : ℤ) : ℝ) ≤
        ((c.aNum : ℤ) : ℝ) * (((c.stepInv * OrdS18.toNat : ℕ) : ℤ) : ℝ) := by exact_mod_cast hle_int
    push_cast at h1 ⊢
    rw [hS18_nat, htNat] at h1
    linarith
  rw [← htLog_eq]
  have hdenom_pos : (0 : ℝ) < (c.stepInv : ℝ) * (OrdS18 : ℝ) * (c.aDen : ℝ) := by positivity
  have hmul :
      (((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) + (tLog18 : ℝ) / (OrdS18 : ℝ)) *
        ((c.stepInv : ℝ) * (OrdS18 : ℝ) * (c.aDen : ℝ)) ≤
      ((c.aNum : ℝ) / (c.aDen : ℝ)) * ((c.stepInv : ℝ) * (OrdS18 : ℝ) * (c.aDen : ℝ)) := by
    have hL :
        (((pPower * j : ℕ) : ℝ) / (c.stepInv : ℝ) + (tLog18 : ℝ) / (OrdS18 : ℝ)) *
          ((c.stepInv : ℝ) * (OrdS18 : ℝ) * (c.aDen : ℝ)) =
        (((pPower * j : ℕ) : ℝ) * (OrdS18 : ℝ) + (tLog18 : ℝ) * (c.stepInv : ℝ)) * (c.aDen : ℝ) := by
      field_simp [hsiR.ne', hS18_pos.ne']
    have hR :
        ((c.aNum : ℝ) / (c.aDen : ℝ)) * ((c.stepInv : ℝ) * (OrdS18 : ℝ) * (c.aDen : ℝ)) =
        (c.aNum : ℝ) * ((c.stepInv : ℝ) * (OrdS18 : ℝ)) := by
      field_simp [haDenR.ne']
    rw [hL, hR]
    exact hle_R
  exact le_of_mul_le_mul_right hmul hdenom_pos

/-! ## 3. Exact Prime Count Bridge for `Chunk01..Chunk02` (`restCountHi = 0`) -/

private theorem card_oddPrimesInBin_eq_smallPrimes_len {si j : ℕ}
    (hv : PrimeBin18Valid si j (bins18For si j))
    (hz : (bins18For si j).restCountHi = SciHi18.zero) :
    (oddPrimesInBin (binLo si j) (binHi si j)).card = (bins18For si j).smallPrimes.length := by
  have hrc := hv.hRestCount
  rw [hz] at hrc
  have hzero : SciHi18.zero.val = 0 := by
    simp [SciHi18.val, SciHi18.zero]
  have hcard0 : (oddPrimesInBin (binLo si j) (binHi si j) \ (bins18For si j).smallPrimes.toFinset).card = 0 := by
    have hle : ((oddPrimesInBin (binLo si j) (binHi si j) \
        (bins18For si j).smallPrimes.toFinset).card : ℝ) ≤ 0 := by
      have h2 := hrc.2
      rwa [hzero] at h2
    have hnat : (oddPrimesInBin (binLo si j) (binHi si j) \
        (bins18For si j).smallPrimes.toFinset).card ≤ 0 := by exact_mod_cast hle
    exact Nat.eq_zero_of_le_zero hnat
  have hsdiff_empty : oddPrimesInBin (binLo si j) (binHi si j) \
      (bins18For si j).smallPrimes.toFinset = ∅ :=
    Finset.card_eq_zero.mp hcard0
  have hsub1 : oddPrimesInBin (binLo si j) (binHi si j) ⊆ (bins18For si j).smallPrimes.toFinset :=
    Finset.sdiff_eq_empty_iff_subset.mp hsdiff_empty
  have hsub2 : (bins18For si j).smallPrimes.toFinset ⊆ oddPrimesInBin (binLo si j) (binHi si j) := by
    intro p hp
    exact hv.hSmallSub p (List.mem_toFinset.mp hp)
  have heq : oddPrimesInBin (binLo si j) (binHi si j) = (bins18For si j).smallPrimes.toFinset :=
    Finset.Subset.antisymm hsub1 hsub2
  rw [heq, List.toFinset_card_of_nodup hv.hSmallNodup]

private theorem countPrimesFromBins18_go_eq (si : ℕ) :
    ∀ (rem start acc : ℕ),
      countPrimesFromBins18.go (bins18For si) rem start acc =
        acc + (List.range rem).foldl (fun a i => a + (bins18For si (start + i)).smallPrimes.length) 0
  | 0, _, acc => by simp [countPrimesFromBins18.go]
  | rem + 1, start, acc => by
    simp only [countPrimesFromBins18.go, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
      Nat.add_zero, Nat.zero_add]
    rw [countPrimesFromBins18_go_eq si rem (start + 1)]
    have hfold : ∀ (l : List ℕ) (a b : ℕ),
        l.foldl (fun x i => x + (bins18For si (start + (i + 1))).smallPrimes.length) (a + b) =
        a + l.foldl (fun x i => x + (bins18For si (start + 1 + i)).smallPrimes.length) b := by
      intro l
      induction l with
      | nil => intro a b; rfl
      | cons hd tl ih =>
        intro a b
        simp only [List.foldl_cons]
        have hidx : start + (hd + 1) = start + 1 + hd := by lia
        rw [hidx, Nat.add_assoc, ih]
    rw [← Nat.add_zero ((bins18For si start).smallPrimes.length)]
    rw [hfold (List.range rem) ((bins18For si start).smallPrimes.length) 0]
    lia

private theorem countPrimesFromBins18_succ (si n : ℕ) :
    countPrimesFromBins18 si (n + 1) =
      countPrimesFromBins18 si n + (bins18For si (n + 1)).smallPrimes.length := by
  unfold countPrimesFromBins18
  rw [countPrimesFromBins18_go_eq, countPrimesFromBins18_go_eq, Nat.zero_add, Nat.zero_add,
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have : 1 + n = n + 1 := Nat.add_comm 1 n
  rw [this]

private theorem countPrimesFromBins18_eq_allPrimesOfBins_len {si zBin : ℕ}
    (hv : ∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid si j (bins18For si j))
    (hz : ∀ j, 1 ≤ j → j ≤ zBin → (bins18For si j).restCountHi = SciHi18.zero) :
    countPrimesFromBins18 si zBin = (allPrimesOfBins si zBin).length := by
  induction zBin with
  | zero => rfl
  | succ n ih =>
    rw [countPrimesFromBins18_succ, allPrimesOfBins, List.length_append,
        ih (fun j h1 hn => hv j h1 (Nat.le_succ_of_le hn))
           (fun j h1 hn => hz j h1 (Nat.le_succ_of_le hn))]
    have hcard : (binPrimeList si (n + 1)).length = (bins18For si (n + 1)).smallPrimes.length := by
      have hlen : (binPrimeList si (n + 1)).length =
          (oddPrimesInBin (binLo si (n + 1)) (binHi si (n + 1))).card := by
        simp [binPrimeList]
      rw [hlen]
      exact card_oddPrimesInBin_eq_smallPrimes_len
        (hv (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) le_rfl)
        (hz (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) le_rfl)
    rw [hcard, Nat.add_comm]

/-! ## 4. Quadratic-Bin & All-5-Grids Soundness from `UpstreamGRHPremise` -/

theorem sharedGrid16_quadBins_valid :
    ∀ j box, SharedDataInternal.sharedGrid16.bins.get j = some box → 1 ≤ j →
      PrimeBinQuadValid SharedDataInternal.sharedGrid16.stepInv j box := by
  intro j box hget hj1
  have hjlt : j < 286 := BinTab.allIdxLt_sound binTab_maxIdx_g16 j box hget
  obtain ⟨box', hget', hqv⟩ := checkGridQuadBinsRange_sound quadBins_g16_valid j hj1 (by lia)
  have hEq : box' = box := Option.some.inj (hget'.symm.trans hget)
  exact hEq ▸ hqv

theorem sharedGrid8_quadBins_valid :
    ∀ j box, SharedDataInternal.sharedGrid8.bins.get j = some box → 1 ≤ j →
      PrimeBinQuadValid SharedDataInternal.sharedGrid8.stepInv j box := by
  intro j box hget hj1
  have hjlt : j < 604 := BinTab.allIdxLt_sound binTab_maxIdx_g8 j box hget
  obtain ⟨box', hget', hqv⟩ := checkGridQuadBinsRange_sound quadBins_g8_valid j hj1 (by lia)
  have hEq : box' = box := Option.some.inj (hget'.symm.trans hget)
  exact hEq ▸ hqv

theorem all5_grids_valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValid SharedDataInternal.sharedGrid16 285 ∧
    PrimeGridValid SharedDataInternal.sharedGrid8 603 ∧
    PrimeGridValid SharedDataInternal.sharedGrid4 458 ∧
    PrimeGridValid SharedDataInternal.sharedGrid2 590 ∧
    PrimeGridValid sharedGridExt1 1201 := by
  have hPsi : PsiSchoenfeldBound19 := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  exact ⟨sharedGrid16_all_valid,
         sharedGrid8_all_valid_of_psi hPsi,
         sharedGrid4_all_valid_of_psi hPsi,
         sharedGrid2_all_valid_of_psi hPsi hGRH,
         sharedGridExt1_all_valid_of_psi hPsi hGRH⟩

/-! ## 5. Complete Ordinary-Side Builder Across All `1,885` Cells (`Chunk01..Chunk18`) -/

theorem ordinary_all18_hyp
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hBins18 : Bins18ValidHyp)
    (hHeads : FoldedHeadProf18Hyp)
    (hTreeTab : checkTreeMetaTab sharedTreeEntries sharedGridsExt.treeMetaTab = true) :
    ∀ ch ∈ allChunksTo3685, ∀ c ∈ ch.certs,
      checkCellCert sharedGridsExt sharedHeads ch.dpTab ch.envTab ch.qrTab c = true →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ grid : SharedPrimeGrid,
          findPrimeGrid sharedGridsExt c.stepInv = some grid ∧
          ∃ hGrid : PrimeGridHyp sharedGridsExt grid ch.dpTab c N,
            Nonempty (ProgressionBoundHyp sharedGridsExt grid ch.dpTab c N hGrid) := by
  obtain ⟨hg16, hg8, hg4, hg2, hg1⟩ := all5_grids_valid_of_grh hGRH
  intro ch hch c hc hchk N heven haN hNb
  obtain ⟨d⟩ := checkCellCert_extract hchk
  have hgp : checkCellGlobalProps c = true := globalProps_all18 ch hch c hc
  have hrange : checkCellOrdRange c = true :=
    List.all_eq_true.mp (List.all_eq_true.mp ordRange_all18 ch hch) c hc
  have hord : OrdCellCertOK sharedGridsExt ch.dpTab sharedTreeMaxLogTab.get c :=
    ordAll18_valid ch hch c hc
  rcases hord with ⟨grid, cap, hfg, h2z, hloCap, hordCap, hdp, hscal, hpr_cnt, htc⟩
  -- Unpack `checkCellGlobalProps`
  unfold checkCellGlobalProps at hgp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, bne_iff_ne, Nat.ble_eq] at hgp
  rcases hgp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi_cases, hZ1⟩, _⟩, hmaxBin⟩, hmaxBin14_raw⟩, ha42_nat⟩,
    hloCap_nat⟩, hordCap_nat⟩, hlm2_raw⟩, hfold_raw⟩, hbeta_raw⟩, _⟩, _⟩, _⟩, _⟩
  -- Unpack `checkCellOrdRange`
  unfold checkCellOrdRange at hrange
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, Nat.ble_eq] at hrange
  rcases hrange with ⟨hz_le_max, hfp_cases⟩
  -- Match `grid` and discharge `hstep_eq`, `hgrid`, `hbins18_c`, `hquadBins`, `hbetaTab`
  have hsi_mem : c.stepInv = 16 ∨ c.stepInv = 8 ∨ c.stepInv = 4 ∨ c.stepInv = 2 ∨ c.stepInv = 1 := by
    rcases hsi_cases with (((h | h) | h) | h) | h <;> simp [h]
  have hgrid_all : grid.stepInv = c.stepInv ∧ PrimeGridValid grid (gridMaxBinFor c.stepInv) ∧
      (∀ j, 1 ≤ j → j ≤ c.zBin → PrimeBin18Valid c.stepInv j (bins18For c.stepInv j)) := by
    rcases hsi_mem with h16 | h8 | h4 | h2 | h1
    · have hfg' : findPrimeGrid sharedGridsExt 16 = some SharedDataInternal.sharedGrid16 := by decide
      rw [h16] at hfg hz_le_max ⊢
      have hge : grid = SharedDataInternal.sharedGrid16 := Option.some.inj (hfg.symm.trans hfg')
      subst hge
      refine ⟨rfl, hg16, fun j hj1 hjz => hBins18.1 j hj1 (Nat.le_trans hjz hz_le_max)⟩
    · have hfg' : findPrimeGrid sharedGridsExt 8 = some SharedDataInternal.sharedGrid8 := by decide
      rw [h8] at hfg hz_le_max ⊢
      have hge : grid = SharedDataInternal.sharedGrid8 := Option.some.inj (hfg.symm.trans hfg')
      subst hge
      refine ⟨rfl, hg8, fun j hj1 hjz => hBins18.2.1 j hj1 (Nat.le_trans hjz hz_le_max)⟩
    · have hfg' : findPrimeGrid sharedGridsExt 4 = some SharedDataInternal.sharedGrid4 := by decide
      rw [h4] at hfg hz_le_max ⊢
      have hge : grid = SharedDataInternal.sharedGrid4 := Option.some.inj (hfg.symm.trans hfg')
      subst hge
      refine ⟨rfl, hg4, fun j hj1 hjz => hBins18.2.2.1 j hj1 (Nat.le_trans hjz hz_le_max)⟩
    · have hfg' : findPrimeGrid sharedGridsExt 2 = some SharedDataInternal.sharedGrid2 := by decide
      rw [h2] at hfg hz_le_max ⊢
      have hge : grid = SharedDataInternal.sharedGrid2 := Option.some.inj (hfg.symm.trans hfg')
      subst hge
      refine ⟨rfl, hg2, fun j hj1 hjz => hBins18.2.2.2.1 j hj1 (Nat.le_trans hjz hz_le_max)⟩
    · have hfg' : findPrimeGrid sharedGridsExt 1 = some sharedGridExt1 := by decide
      rw [h1] at hfg hz_le_max ⊢
      have hge : grid = sharedGridExt1 := Option.some.inj (hfg.symm.trans hfg')
      subst hge
      refine ⟨rfl, hg1, fun j hj1 hjz => hBins18.2.2.2.2 j hj1 (Nat.le_trans hjz hz_le_max)⟩
  rcases hgrid_all with ⟨hstep_eq, hgrid_valid, hbins18_c⟩
  -- Discharge `hmaxBin14`
  have hmaxBin14 : c.ordCap / 2 < 13 * c.stepInv → 14 * c.stepInv ≤ gridMaxBinFor c.stepInv := by
    intro hlt
    rcases hmaxBin14_raw with hnot | hle
    · exact absurd (Nat.blt_eq.mpr hlt) (by simp [hnot])
    · exact hle
  -- Real rational bounds from `Nat` bounds
  have haDenR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr d.haDen
  have hsiR : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr d.hstepInv
  have ha42R : (4283 / 100 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) haDenR]
    exact_mod_cast (Nat.mul_comm 100 c.aNum ▸ ha42_nat)
  have hloCapR : (c.lowerCap : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [div_le_div_iff₀ hsiR haDenR]; exact_mod_cast hloCap_nat
  have hordCapR : (c.ordCap : ℝ) / (c.stepInv : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [div_le_div_iff₀ hsiR haDenR]; exact_mod_cast hordCap_nat
  -- Discharge `htreeCap_le` from `checkCellTreeCap_sound`!
  have htreeCap_le := checkCellTreeCap_sound d.hstepInv d.haDen hpr_cnt htc
  -- Discharge `hlm2_fold` & `hfold_cfg`
  have hlm2_fold : c.lowerMode = 2 → c.ordFoldPrime ≠ 0 := by
    intro h2
    rcases hlm2_raw with hnot | hne
    · exact absurd h2 (by simpa using hnot)
    · exact hne
  have hfold_cfg : c.ordFoldPrime ≠ 0 →
      (c.stepInv = 16 ∨ c.stepInv = 8) ∧
      (ordFoldBlock c.stepInv c.ordFoldPrime).1 ≤ c.zBin ∧
      HeadProfValid c.stepInv c.ordFoldPrime false cap
        (headProf18 c.stepInv c.ordFoldPrime false).2.1
        (headProf18 c.stepInv c.ordFoldPrime false).2.2 ∧
      (c.mode = .quad → HeadProfValid c.stepInv c.ordFoldPrime true cap
        (headProf18 c.stepInv c.ordFoldPrime true).2.1
        (headProf18 c.stepInv c.ordFoldPrime true).2.2) := by
    intro hfp
    have hfp_b : (c.ordFoldPrime != 0) = true := bne_iff_ne.mpr hfp
    have hfr : (c.stepInv = 16 ∨ c.stepInv = 8) ∧ (ordFoldBlock c.stepInv c.ordFoldPrime).1 ≤ c.zBin := by
      rcases hfold_raw with hnot | hok
      · exact absurd hfp_b (by simp [hnot])
      · exact hok
    have hfpc : (c.stepInv = 16 ∧ c.ordFoldPrime = 47) ∨
        (c.stepInv = 8 ∧ (c.ordFoldPrime = 47 ∨ c.ordFoldPrime = 19)) := by
      rcases hfp_cases with hnot | hok
      · exact absurd hfp_b (by simp [hnot])
      · exact hok
    refine ⟨hfr.1, hfr.2, ?_, ?_⟩
    · rcases hfpc with ⟨hsi16, hfp47⟩ | ⟨hsi8, hfp47 | hfp19⟩
      · rw [hsi16, hfp47]; exact hHeads.1 cap
      · rw [hsi8, hfp47]; exact hHeads.2.2.1 cap
      · rw [hsi8, hfp19]; exact hHeads.2.2.2.2.1 cap
    · intro _
      rcases hfpc with ⟨hsi16, hfp47⟩ | ⟨hsi8, hfp47 | hfp19⟩
      · rw [hsi16, hfp47]; exact hHeads.2.1 cap
      · rw [hsi8, hfp47]; exact hHeads.2.2.2.1 cap
      · rw [hsi8, hfp19]; exact hHeads.2.2.2.2.2 cap
  -- Discharge `hquadBins` & `hbetaTab`
  have hbeta_ok : c.mode = .quad →
      (c.stepInv = 16 ∧ max c.lowerCap c.ordCap ≤ 461) ∨
      (c.stepInv = 8 ∧ max c.lowerCap c.ordCap ≤ 457) := by
    intro hq
    rcases hbeta_raw with hnot | hok
    · exact absurd hq (by simpa using hnot)
    · exact hok
  have hquadBins : c.mode = .quad → ∀ j box, grid.bins.get j = some box → 1 ≤ j →
      PrimeBinQuadValid grid.stepInv j box := by
    intro hq
    rcases hbeta_ok hq with ⟨h16, _⟩ | ⟨h8, _⟩
    · have hfg' : findPrimeGrid sharedGridsExt 16 = some SharedDataInternal.sharedGrid16 := by decide
      rw [h16] at hfg
      have hge : grid = SharedDataInternal.sharedGrid16 := Option.some.inj (hfg.symm.trans hfg')
      rw [hge]; exact sharedGrid16_quadBins_valid
    · have hfg' : findPrimeGrid sharedGridsExt 8 = some SharedDataInternal.sharedGrid8 := by decide
      rw [h8] at hfg
      have hge : grid = SharedDataInternal.sharedGrid8 := Option.some.inj (hfg.symm.trans hfg')
      rw [hge]; exact sharedGrid8_quadBins_valid
  have hbetaTab : c.mode = .quad → checkBetaZeroTabRange grid (max c.lowerCap c.ordCap) = true := by
    intro hq
    rcases hbeta_ok hq with ⟨h16, hle⟩ | ⟨h8, hle⟩
    · have hfg' : findPrimeGrid sharedGridsExt 16 = some SharedDataInternal.sharedGrid16 := by decide
      rw [h16] at hfg
      have hge : grid = SharedDataInternal.sharedGrid16 := Option.some.inj (hfg.symm.trans hfg')
      rw [hge]; exact checkBetaZeroTabRange_mono hle betaZeroTab_g16_valid
    · have hfg' : findPrimeGrid sharedGridsExt 8 = some SharedDataInternal.sharedGrid8 := by decide
      rw [h8] at hfg
      have hge : grid = SharedDataInternal.sharedGrid8 := Option.some.inj (hfg.symm.trans hfg')
      rw [hge]; exact checkBetaZeroTabRange_mono hle betaZeroTab_g8_valid
  -- Discharge `hpruned` with true `computeTreeMoments18` and `(allPrimesOfBins c.stepInv c.zBin).length`!
  have hpr_tml : checkCellPrunedRows sharedGridsExt ch.dpTab
      (fun idx => (computeTreeMoments18 (sharedTreeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (countPrimesFromBins18 c.stepInv c.zBin) = true := by
    rw [← checkCellPrunedRows_congr (fun idx tm htm => sharedTreeMaxLogTab_eq idx (treeMetaTab_bound idx tm htm))]
    exact hpr_cnt
  have hpruned : checkCellPrunedRows sharedGridsExt ch.dpTab
      (fun idx => (computeTreeMoments18 (sharedTreeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2)
      c (allPrimesOfBins c.stepInv c.zBin).length = true := by
    have hch_mem : ch = chunk01 ∨ ch = chunk02 ∨ ch = chunk03 ∨ ch = chunk04 ∨
        ch = chunk05 ∨ ch = chunk06 ∨ ch = chunk07 ∨ ch = chunk08 ∨
        ch = chunk09 ∨ ch = chunk10 ∨ ch = chunk11 ∨ ch = chunk12 ∨
        ch = chunk13 ∨ ch = chunk14 ∨ ch = chunk15 ∨ ch = chunk16 ∨
        ch = chunk17 ∨ ch = chunk18 := by
      simpa [allChunksTo3685, extChunks, allChunks, chunksFrom01, chunksFrom02, chunksFrom03,
        chunksFrom04, chunksFrom05, chunksFrom06, chunksFrom07, chunksFrom08, chunksFrom09,
        chunksFrom10, chunksFrom11, chunksFrom12, chunksFrom13, chunksFrom14, chunksFrom15,
        chunksFrom16] using hch
    have hzero_rest_of_le : ∀ {si zMax : ℕ}, bins18ZeroRest si zMax = true →
        ∀ j, 1 ≤ j → j ≤ zMax → (bins18For si j).restCountHi = SciHi18.zero := by
      intro si zMax hzr j hj1 hjle
      have hmem : j - 1 ∈ List.range zMax := List.mem_range.mpr (by lia)
      have hall := List.all_eq_true.mp hzr (j - 1) hmem
      have hj_eq : j - 1 + 1 = j := by lia
      rw [hj_eq] at hall
      exact beq_iff_eq.mp hall
    rcases hch_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hzb := List.all_eq_true.mp ch01_pruned_z_bound c hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hzb
      have hlen_eq : countPrimesFromBins18 c.stepInv c.zBin = (allPrimesOfBins c.stepInv c.zBin).length := by
        rcases hzb with ⟨h16, hz76⟩ | ⟨h8, hz44⟩
        · rw [h16] at hbins18_c ⊢
          exact countPrimesFromBins18_eq_allPrimesOfBins_len hbins18_c
            (fun j hj1 hjz => hzero_rest_of_le bins18_16_zeroRest j hj1 (Nat.le_trans hjz hz76))
        · rw [h8] at hbins18_c ⊢
          exact countPrimesFromBins18_eq_allPrimesOfBins_len hbins18_c
            (fun j hj1 hjz => hzero_rest_of_le bins18_8_zeroRest j hj1 (Nat.le_trans hjz hz44))
      rw [← hlen_eq]; exact hpr_tml
    · have hzb := List.all_eq_true.mp ch02_pruned_z_bound c hc
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hzb
      have hlen_eq : countPrimesFromBins18 c.stepInv c.zBin = (allPrimesOfBins c.stepInv c.zBin).length := by
        rw [hzb.1] at hbins18_c ⊢
        exact countPrimesFromBins18_eq_allPrimesOfBins_len hbins18_c
          (fun j hj1 hjz => hzero_rest_of_le bins18_8_zeroRest j hj1 (Nat.le_trans hjz hzb.2))
      rw [← hlen_eq]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch03 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch04 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch05 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch06 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch07 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch08 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch09 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch10 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch11 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch12 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch13 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch14 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch15 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch16 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch17 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
    · rw [checkCellPrunedRows_of_noPruned noPruned_ch18 _ _ c _ (countPrimesFromBins18 c.stepInv c.zBin)]; exact hpr_tml
  -- Assemble `build_primeGridHyp` + `build_progressionBoundHyp`!
  refine ⟨grid, hfg,
    build_primeGridHyp heven hstep_eq hgrid_valid hmaxBin hmaxBin14 h2z hloCap hbins18_c
      hTreeTab treeMetaTab_bound hdp hscal hpruned,
    ⟨build_progressionBoundHyp hGRH heven hstep_eq hgrid_valid hmaxBin hmaxBin14 hZ1 h2z hloCap
      hbins18_c ha42R haN hNb hloCapR hordCapR htreeCap_le hlm2_fold hfold_cfg
      hquadBins hbetaTab hTreeTab treeMetaTab_bound hdp hscal hpruned⟩⟩

/-! ## 6. Complete `[4 * 10^18, 10^1600]` Slab Theorem Parameterized by Switched Bound -/

theorem finite_slab_4e18_to_1e1600_of_switched
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hBins18 : Bins18ValidHyp)
    (hHeads : FoldedHeadProf18Hyp)
    (hTreeTab : checkTreeMetaTab sharedTreeEntries sharedGridsExt.treeMetaTab = true)
    (hSwitched : ∀ ch ∈ allChunksTo3685, ∀ c ∈ ch.certs,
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
              (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 1600 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  refine finite_slab_4e18_to_1e1600_of_cell_sound ?_
  intro ch hch c hc hchk _ N heven haN hNb
  obtain ⟨d⟩ := checkCellCert_extract hchk
  obtain ⟨grid, hfg, hGrid, ⟨hProg⟩⟩ :=
    ordinary_all18_hyp hGRH hBins18 hHeads hTreeTab ch hch c hc hchk N heven haN hNb
  have hswB := hSwitched ch hch c hc hchk d.totMainHi d.totRemHi d.totEndHi d.hSwitch N heven haN hNb
  obtain ⟨p, m, hp, hpm, hm2, _, hsemiprime⟩ :=
    cell_chen_1p2_of_ordinary_and_switched hchk hfg d.hSwitch heven haN hNb hGrid hProg hswB
  have hOmega : Ω m ≤ 2 := by
    rcases hsemiprime with hmP | ⟨q, r, hq, hr, rfl⟩
    · rw [ArithmeticFunction.cardFactors_apply_prime hmP]; decide
    · rw [ArithmeticFunction.cardFactors_mul hq.ne_zero hr.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hq,
          ArithmeticFunction.cardFactors_apply_prime hr]
  exact ⟨p, m, hp, by lia, hpm.symm, hOmega⟩

end BuchstabSwitchingK2.FiniteSlabs
