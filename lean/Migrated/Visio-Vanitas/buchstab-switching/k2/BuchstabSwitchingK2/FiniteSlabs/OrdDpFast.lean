import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck
import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Checkpointed Shared-Trajectory Ordinary DP Composition & Independence Lemmas (`OrdDpFast.lean`)

Pure-`Init` (zero Mathlib) lemmas enabling:
1. Checkpointed trajectory chaining for `runGapDp18`, `runCountDp18`, and `runFoldedDp18`
   (`runGapDp18_go_add`, `runCountDp18_go_add`, `runFoldedDp18_go_add`), so all 18 chunks
   share 5 gap/count trajectories + 6 folded trajectories verified in small `< 1.5 GB` kernel steps.
2. Exact irrelevance lemmas (`checkDpTabForCfg_ignore_fold`, `checkDpTabForCfg_ignore_prim`,
   `checkCellOrdScalars_ignore_fold`, `checkCellPrunedRows_of_noPruned`) so linear / non-folded /
   non-pruned chunks never touch unused folded DP tables or stopping trees.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. Checkpointed DP Trajectory Composition -/

theorem runGapDp18_go_add (bins18 : Nat → PrimeBin18) (cap : Nat) :
    ∀ (a b j : Nat) (st : List Int × List Int),
      runGapDp18.go bins18 cap (a + b) j st =
        runGapDp18.go bins18 cap b (j + a) (runGapDp18.go bins18 cap a j st)
  | 0, b, j, st => by
    simp only [Nat.zero_add, Nat.add_zero]
    rfl
  | a + 1, b, j, st => by
    rw [Nat.succ_add]
    simp only [runGapDp18.go]
    split
    · rw [runGapDp18_go_add bins18 cap a b (j + 1) st]
      have hja : j + 1 + a = j + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
      rw [hja]
    · rw [runGapDp18_go_add bins18 cap a b (j + 1) _]
      have hja : j + 1 + a = j + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
      rw [hja]

theorem runCountDp18_go_add (bins18 : Nat → PrimeBin18) :
    ∀ (a b j : Nat) (st : List SciHi18 × List SciHi18),
      runCountDp18.go bins18 (a + b) j st =
        runCountDp18.go bins18 b (j + a) (runCountDp18.go bins18 a j st)
  | 0, b, j, st => by
    simp only [Nat.zero_add, Nat.add_zero]
    rfl
  | a + 1, b, j, st => by
    rw [Nat.succ_add]
    simp only [runCountDp18.go]
    rw [runCountDp18_go_add bins18 a b (j + 1) _]
    have hja : j + 1 + a = j + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
    rw [hja]

theorem runFoldedDp18_go_add (bins18 : Nat → PrimeBin18) (trackDeg : Bool) :
    ∀ (a b j : Nat) (curB curD : List SciHi18 × List SciHi18),
      runFoldedDp18.go bins18 trackDeg (a + b) j curB curD =
        let mid := runFoldedDp18.go bins18 trackDeg a j curB curD
        runFoldedDp18.go bins18 trackDeg b (j + a) mid.1 mid.2
  | 0, b, j, curB, curD => by
    simp only [Nat.zero_add, Nat.add_zero]
    rfl
  | a + 1, b, j, curB, curD => by
    rw [Nat.succ_add]
    simp only [runFoldedDp18.go]
    rw [runFoldedDp18_go_add bins18 trackDeg a b (j + 1) _ _]
    have hja : j + 1 + a = j + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
    rw [hja]

theorem runGapDp18_eq_go (bins18 : Nat → PrimeBin18) (zBin cap : Nat) :
    runGapDp18 bins18 zBin cap =
      runGapDp18.go bins18 cap zBin 1
        (List.replicate (cap + 1) (0 : Int), List.replicate (cap + 1) (0 : Int)) :=
  rfl

theorem runCountDp18_eq_go (bins18 : Nat → PrimeBin18) (zBin cap : Nat) :
    runCountDp18 bins18 zBin cap =
      runCountDp18.go bins18 zBin 1
        (List.replicate (cap + 1) SciHi18.one, List.replicate (cap + 1) SciHi18.one) :=
  rfl

theorem runFoldedDp18_eq_go (bins18 : Nat → PrimeBin18) (headBins zBin cap : Nat)
    (headProf0 headProf1 : List (Int × Int)) (profExp : Int) (trackDeg : Bool) :
    runFoldedDp18 bins18 headBins zBin cap headProf0 headProf1 profExp trackDeg =
      let s0 := seedFromHeadProfile headProf0 profExp cap
      let s1 := seedFromHeadProfile headProf1 profExp cap
      runFoldedDp18.go bins18 trackDeg
        (if zBin ≥ headBins then zBin - headBins else 0) (headBins + 1)
        (s0.1, s1.1) (s0.2, s1.2) :=
  rfl

/-! ## 2. Irrelevance of Unused Folded Tables & Non-Pruned Rows -/

theorem checkDpTabForCfg_ignore_fold (dpCfgId : Nat) (gUp : List Int) (cUp : List SciHi18)
    (fb0 fd0 fbp fdp : List SciHi18) (hasPlain : Bool) :
    ∀ t : DpRowTab,
      checkDpTabForCfg dpCfgId gUp cUp fb0 fd0 fbp fdp hasPlain false false t =
      checkDpTabForCfg dpCfgId gUp cUp [] [] [] [] hasPlain false false t
  | .empty => rfl
  | .node row ev od => by
    simp only [checkDpTabForCfg]
    rw [checkDpTabForCfg_ignore_fold dpCfgId gUp cUp fb0 fd0 fbp fdp hasPlain ev,
        checkDpTabForCfg_ignore_fold dpCfgId gUp cUp fb0 fd0 fbp fdp hasPlain od]
    cases row <;> simp

theorem checkDpTabForCfg_ignore_prim (dpCfgId : Nat) (gUp : List Int) (cUp : List SciHi18)
    (fb0 fd0 fbp fdp : List SciHi18) (hasPlain hasFold : Bool) :
    ∀ t : DpRowTab,
      checkDpTabForCfg dpCfgId gUp cUp fb0 fd0 fbp fdp hasPlain hasFold false t =
      checkDpTabForCfg dpCfgId gUp cUp fb0 fd0 [] [] hasPlain hasFold false t
  | .empty => rfl
  | .node row ev od => by
    simp only [checkDpTabForCfg]
    rw [checkDpTabForCfg_ignore_prim dpCfgId gUp cUp fb0 fd0 fbp fdp hasPlain hasFold ev,
        checkDpTabForCfg_ignore_prim dpCfgId gUp cUp fb0 fd0 fbp fdp hasPlain hasFold od]
    cases row with
    | plain _ _ _ _ => rfl
    | pruned _ _ _ => rfl
    | folded id k md gapHi fCountSci fDegSci =>
      by_cases hid : (id != dpCfgId) = true
      · simp [hid]
      · by_cases hf : (!hasFold) = true
        · simp [hid, hf]
        · by_cases h2 : (md == 2) = true
          · simp [hid, hf, h2]
          · by_cases h1 : (md == 1) = true <;> simp [hid, hf, h2, h1]

theorem checkCellOrdScalars_ignore_fold (grid : SharedPrimeGrid) (bins18 : Nat → PrimeBin18)
    (c : FiniteCellCert) (gLo : Int) (cLo fCnt fDeg : SciHi18)
    (hne2 : c.lowerMode ≠ 2) :
    checkCellOrdScalars grid bins18 c gLo cLo fCnt fDeg =
    checkCellOrdScalars grid bins18 c gLo cLo SciHi18.zero SciHi18.zero := by
  have hbeq : (c.lowerMode == 2) = false := beq_false_of_ne hne2
  unfold checkCellOrdScalars
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

theorem checkPrunedRowAt_of_noPruned {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    (hnp : dpTab.noPruned = true) (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert)
    (np₁ np₂ pPower j rowIdx : Nat) :
    checkPrunedRowAt grids dpTab tml₁ c np₁ pPower j rowIdx =
    checkPrunedRowAt grids dpTab tml₂ c np₂ pPower j rowIdx := by
  unfold checkPrunedRowAt
  cases hget : dpTab.get rowIdx with
  | none => rfl
  | some row =>
    cases row with
    | plain _ _ _ _ => rfl
    | folded _ _ _ _ _ _ => rfl
    | pruned md tid tot => exact absurd hget (DpRowTab.noPruned_sound hnp rowIdx md tid tot)

theorem checkRunLoopPruned_of_noPruned {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    (hnp : dpTab.noPruned = true) (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert)
    (np₁ np₂ pPower : Nat) :
    ∀ rem j rowIdx step,
      checkRunLoopPruned grids dpTab tml₁ c np₁ pPower rem j rowIdx step =
      checkRunLoopPruned grids dpTab tml₂ c np₂ pPower rem j rowIdx step
  | 0, _, _, _ => rfl
  | rem + 1, j, rowIdx, step => by
    simp only [checkRunLoopPruned]
    rw [checkPrunedRowAt_of_noPruned hnp tml₁ tml₂ c np₁ np₂ pPower j rowIdx,
        checkRunLoopPruned_of_noPruned hnp tml₁ tml₂ c np₁ np₂ pPower rem (j + 1) (rowIdx + step) step]

theorem checkTokenListPruned_of_noPruned {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    (hnp : dpTab.noPruned = true) (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert)
    (np₁ np₂ pPower : Nat) :
    ∀ j toks,
      checkTokenListPruned grids dpTab tml₁ c np₁ pPower j toks =
      checkTokenListPruned grids dpTab tml₂ c np₂ pPower j toks
  | _, [] => rfl
  | j, tok :: rest => by
    simp only [checkTokenListPruned]
    rw [checkRunLoopPruned_of_noPruned hnp tml₁ tml₂ c np₁ np₂ pPower _ j _ _,
        checkTokenListPruned_of_noPruned hnp tml₁ tml₂ c np₁ np₂ pPower _ rest]

theorem checkWitRunTreePruned_of_noPruned {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    (hnp : dpTab.noPruned = true) (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert)
    (np₁ np₂ pPower : Nat) :
    ∀ j tree,
      checkWitRunTreePruned grids dpTab tml₁ c np₁ pPower j tree =
      checkWitRunTreePruned grids dpTab tml₂ c np₂ pPower j tree
  | _, .empty => rfl
  | j, .leaf toks => by
    simp only [checkWitRunTreePruned]
    rw [checkTokenListPruned_of_noPruned hnp tml₁ tml₂ c np₁ np₂ pPower j toks]
  | j, .branch l r => by
    simp only [checkWitRunTreePruned]
    rw [checkWitRunTreePruned_of_noPruned hnp tml₁ tml₂ c np₁ np₂ pPower j l]
    cases checkWitRunTreePruned grids dpTab tml₂ c np₂ pPower j l with
    | none => rfl
    | some jm => exact checkWitRunTreePruned_of_noPruned hnp tml₁ tml₂ c np₁ np₂ pPower jm r

theorem checkCellPrunedRows_of_noPruned {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    (hnp : dpTab.noPruned = true) (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert)
    (np₁ np₂ : Nat) :
    checkCellPrunedRows grids dpTab tml₁ c np₁ =
    checkCellPrunedRows grids dpTab tml₂ c np₂ := by
  unfold checkCellPrunedRows
  rw [checkWitRunTreePruned_of_noPruned hnp tml₁ tml₂ c np₁ np₂ 1 (c.zBin + 1) c.firstWits,
      checkWitRunTreePruned_of_noPruned hnp tml₁ tml₂ c np₁ np₂ 2 (c.zBin + 1) c.squareWits]

/-! ## 3. Fast `CondTrie`-Free `treeMaxLog18` Equivalence & `checkCellPrunedRows` Congruence -/

mutual
def fastTreeMaxLogEven (logD acc : Int) : OddStoppingTree → Int
  | .evenNode accepted =>
    fastTreeMaxLogAcc logD (max acc logD) accepted

def fastTreeMaxLogAcc (logD acc : Int) : List (Nat × List OddStoppingTree) → Int
  | [] => acc
  | (j, subs) :: rest =>
    let logOdd := logD + logOddPrimes52Hi18.getD j 0
    let accAfterSubs := fastTreeMaxLogSubs logOdd 0 (max acc logOdd) subs
    fastTreeMaxLogAcc logD accAfterSubs rest

def fastTreeMaxLogSubs (logOdd : Int) (k : Nat) (acc : Int) : List OddStoppingTree → Int
  | [] => acc
  | sub :: rest =>
    let logEven := logOdd + logOddPrimes52Hi18.getD k 0
    let acc1 := fastTreeMaxLogEven logEven acc sub
    fastTreeMaxLogSubs logOdd (k + 1) acc1 rest
end

def fastTreeMaxLog18 (T : OddStoppingTree) : Int :=
  fastTreeMaxLogEven 0 0 T

mutual
theorem visitTreeEven_maxLog_eq (divs : List DivRec) (phiD : Nat) (logD : Int)
    (st : Nat × Int × CondTrie) :
    ∀ T : OddStoppingTree,
      (visitTreeEven divs phiD logD st T).2.1 = fastTreeMaxLogEven logD st.2.1 T
  | .evenNode accepted => by
    simp only [visitTreeEven, fastTreeMaxLogEven]
    exact visitTreeAcc_maxLog_eq divs phiD logD (st.1 + 1, max st.2.1 logD, emitDivs 1 phiD divs st.2.2) accepted

theorem visitTreeAcc_maxLog_eq (divs : List DivRec) (phiD : Nat) (logD : Int)
    (st : Nat × Int × CondTrie) :
    ∀ accepted : List (Nat × List OddStoppingTree),
      (visitTreeAcc divs phiD logD st accepted).2.1 = fastTreeMaxLogAcc logD st.2.1 accepted
  | [] => rfl
  | (j, subs) :: rest => by
    simp only [visitTreeAcc, fastTreeMaxLogAcc]
    let pj := oddPrimes52.getD j 3
    let lpj := logOddPrimes52Hi18.getD j 0
    let divsOdd := extendDivs j pj lpj divs
    let phiOdd := phiD * (pj - 1)
    let logOdd := logD + lpj
    let stOdd : Nat × Int × CondTrie :=
      (st.1 + 1, max st.2.1 logOdd, emitDivs (-1) phiOdd divsOdd st.2.2)
    let stAfter := visitTreeSubs divsOdd phiOdd logOdd 0 stOdd subs
    have h1 := visitTreeAcc_maxLog_eq divs phiD logD stAfter rest
    have h2 := visitTreeSubs_maxLog_eq divsOdd phiOdd logOdd 0 stOdd subs
    rw [h1, h2]

theorem visitTreeSubs_maxLog_eq (divsOdd : List DivRec) (phiOdd : Nat) (logOdd : Int) (k : Nat)
    (st : Nat × Int × CondTrie) :
    ∀ subs : List OddStoppingTree,
      (visitTreeSubs divsOdd phiOdd logOdd k st subs).2.1 = fastTreeMaxLogSubs logOdd k st.2.1 subs
  | [] => rfl
  | sub :: rest => by
    simp only [visitTreeSubs, fastTreeMaxLogSubs]
    let pk := oddPrimes52.getD k 3
    let lpk := logOddPrimes52Hi18.getD k 0
    let divsEven := extendDivs k pk lpk divsOdd
    let phiEven := phiOdd * (pk - 1)
    let logEven := logOdd + lpk
    let st1 := visitTreeEven divsEven phiEven logEven st sub
    have h1 := visitTreeSubs_maxLog_eq divsOdd phiOdd logOdd (k + 1) st1 rest
    have h2 := visitTreeEven_maxLog_eq divsEven phiEven logEven st sub
    rw [h1, h2]
end

theorem computeTreeMoments18_maxLog_eq_fast (T : OddStoppingTree) :
    (computeTreeMoments18 T).2.2.2.2 = fastTreeMaxLog18 T := by
  unfold computeTreeMoments18 fastTreeMaxLog18
  exact visitTreeEven_maxLog_eq [(0, 1, 0, 1)] 1 0 (0, 0, .empty) T

/-! ### Shift-Invariant DAG-Memoizable `treeMaxLogRel` -/

private theorem int_max_eq_left {a b : Int} (h : b ≤ a) : max a b = a := by
  change (if a ≤ b then b else a) = a
  split
  · exact Int.le_antisymm h (by assumption)
  · rfl

private theorem int_max_eq_right {a b : Int} (h : a ≤ b) : max a b = b := by
  change (if a ≤ b then b else a) = b
  split
  · rfl
  · rename_i hn; exact absurd h hn

private theorem int_le_max_left (a b : Int) : a ≤ max a b := by
  change a ≤ (if a ≤ b then b else a)
  split
  · assumption
  · exact Int.le_refl a

private theorem int_le_max_right (a b : Int) : b ≤ max a b := by
  change b ≤ (if a ≤ b then b else a)
  split
  · exact Int.le_refl b
  · rename_i hn
    cases Int.le_total a b with
    | inl h => exact absurd h hn
    | inr h => exact h

private theorem int_max_le {a b c : Int} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  cases Int.le_total a b with
  | inl h => rw [int_max_eq_right h]; exact hb
  | inr h => rw [int_max_eq_left h]; exact ha

private theorem int_max_assoc (a b c : Int) : max (max a b) c = max a (max b c) :=
  Int.le_antisymm
    (int_max_le
      (int_max_le (int_le_max_left _ _) (Int.le_trans (int_le_max_left _ _) (int_le_max_right _ _)))
      (Int.le_trans (int_le_max_right _ _) (int_le_max_right _ _)))
    (int_max_le
      (Int.le_trans (int_le_max_left _ _) (int_le_max_left _ _))
      (int_max_le (Int.le_trans (int_le_max_right _ _) (int_le_max_left _ _)) (int_le_max_right _ _)))

private theorem int_add_max_left (c a b : Int) : c + max a b = max (c + a) (c + b) := by
  cases Int.le_total a b with
  | inl h => rw [int_max_eq_right h, int_max_eq_right (Int.add_le_add_left h c)]
  | inr h => rw [int_max_eq_left h, int_max_eq_left (Int.add_le_add_left h c)]

private theorem list_getD_nonneg : ∀ (l : List Int) (k : Nat),
    l.all (fun x => decide (0 ≤ x)) = true → 0 ≤ l.getD k 0
  | [], _, _ => Int.le_refl 0
  | x :: rest, 0, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simpa [List.getD] using of_decide_eq_true h.1
  | _ :: rest, k + 1, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simpa [List.getD] using list_getD_nonneg rest k h.2

theorem logOddPrimes52Hi18_nonneg (k : Nat) : 0 ≤ logOddPrimes52Hi18.getD k 0 :=
  list_getD_nonneg logOddPrimes52Hi18 k (by decide +kernel)

mutual
def treeMaxLogRel : OddStoppingTree → Int
  | .evenNode accepted => treeMaxLogAccRel accepted

def treeMaxLogAccRel : List (Nat × List OddStoppingTree) → Int
  | [] => 0
  | (j, subs) :: rest =>
    max (logOddPrimes52Hi18.getD j 0 + treeMaxLogSubsRel 0 subs) (treeMaxLogAccRel rest)

def treeMaxLogSubsRel (k : Nat) : List OddStoppingTree → Int
  | [] => 0
  | sub :: rest =>
    max (logOddPrimes52Hi18.getD k 0 + treeMaxLogRel sub) (treeMaxLogSubsRel (k + 1) rest)
end

mutual
theorem treeMaxLogRel_nonneg : ∀ T : OddStoppingTree, 0 ≤ treeMaxLogRel T
  | .evenNode accepted => treeMaxLogAccRel_nonneg accepted

theorem treeMaxLogAccRel_nonneg : ∀ acc : List (Nat × List OddStoppingTree), 0 ≤ treeMaxLogAccRel acc
  | [] => Int.le_refl 0
  | (_, _) :: rest => Int.le_trans (treeMaxLogAccRel_nonneg rest) (int_le_max_right _ _)

theorem treeMaxLogSubsRel_nonneg (k : Nat) : ∀ subs : List OddStoppingTree, 0 ≤ treeMaxLogSubsRel k subs
  | [] => Int.le_refl 0
  | _ :: rest => Int.le_trans (treeMaxLogSubsRel_nonneg (k + 1) rest) (int_le_max_right _ _)
end

mutual
theorem fastTreeMaxLogEven_eq_rel (logD acc : Int) :
    ∀ T : OddStoppingTree,
      fastTreeMaxLogEven logD acc T = max acc (logD + treeMaxLogRel T)
  | .evenNode accepted => by
    simp only [fastTreeMaxLogEven, treeMaxLogRel]
    rw [fastTreeMaxLogAcc_eq_rel logD (max acc logD) (int_le_max_right acc logD) accepted,
        int_max_assoc]
    have hle : logD ≤ logD + treeMaxLogAccRel accepted := by
      have h0 := treeMaxLogAccRel_nonneg accepted
      have h1 := Int.add_le_add_left h0 logD
      simpa using h1
    rw [int_max_eq_right hle]

theorem fastTreeMaxLogAcc_eq_rel (logD acc : Int) (hle : logD ≤ acc) :
    ∀ accepted : List (Nat × List OddStoppingTree),
      fastTreeMaxLogAcc logD acc accepted = max acc (logD + treeMaxLogAccRel accepted)
  | [] => by
    simp only [fastTreeMaxLogAcc, treeMaxLogAccRel, Int.add_zero]
    exact (int_max_eq_left hle).symm
  | (j, subs) :: rest => by
    simp only [fastTreeMaxLogAcc, treeMaxLogAccRel]
    let lpj := logOddPrimes52Hi18.getD j 0
    let logOdd := logD + lpj
    have hsubs := fastTreeMaxLogSubs_eq_rel logOdd 0 (max acc logOdd) (int_le_max_right acc logOdd) subs
    rw [hsubs, int_max_assoc]
    have hodd_le : logOdd ≤ logOdd + treeMaxLogSubsRel 0 subs := by
      have h1 := Int.add_le_add_left (treeMaxLogSubsRel_nonneg 0 subs) logOdd
      simpa using h1
    rw [int_max_eq_right hodd_le]
    have hle' : logD ≤ max acc (logOdd + treeMaxLogSubsRel 0 subs) :=
      Int.le_trans hle (int_le_max_left _ _)
    rw [fastTreeMaxLogAcc_eq_rel logD _ hle' rest, int_max_assoc]
    have hassoc : logOdd + treeMaxLogSubsRel 0 subs = logD + (lpj + treeMaxLogSubsRel 0 subs) :=
      Int.add_assoc logD lpj (treeMaxLogSubsRel 0 subs)
    rw [hassoc, ← int_add_max_left]

theorem fastTreeMaxLogSubs_eq_rel (logOdd : Int) (k : Nat) (acc : Int) (hle : logOdd ≤ acc) :
    ∀ subs : List OddStoppingTree,
      fastTreeMaxLogSubs logOdd k acc subs = max acc (logOdd + treeMaxLogSubsRel k subs)
  | [] => by
    simp only [fastTreeMaxLogSubs, treeMaxLogSubsRel, Int.add_zero]
    exact (int_max_eq_left hle).symm
  | sub :: rest => by
    simp only [fastTreeMaxLogSubs, treeMaxLogSubsRel]
    let lpk := logOddPrimes52Hi18.getD k 0
    rw [fastTreeMaxLogEven_eq_rel (logOdd + lpk) acc sub]
    have hle' : logOdd ≤ max acc (logOdd + lpk + treeMaxLogRel sub) :=
      Int.le_trans hle (int_le_max_left _ _)
    rw [fastTreeMaxLogSubs_eq_rel logOdd (k + 1) _ hle' rest, int_max_assoc]
    have hassoc : logOdd + lpk + treeMaxLogRel sub = logOdd + (lpk + treeMaxLogRel sub) :=
      Int.add_assoc logOdd lpk (treeMaxLogRel sub)
    rw [hassoc, ← int_add_max_left]
end

theorem fastTreeMaxLog18_eq_rel (T : OddStoppingTree) :
    fastTreeMaxLog18 T = treeMaxLogRel T := by
  unfold fastTreeMaxLog18
  rw [fastTreeMaxLogEven_eq_rel 0 0 T, Int.zero_add]
  exact int_max_eq_right (treeMaxLogRel_nonneg T)

def evalTreeMaxLogSubs (k : Nat) : List Int → Int
  | [] => 0
  | v :: rest => max (logOddPrimes52Hi18.getD k 0 + v) (evalTreeMaxLogSubs (k + 1) rest)

def evalTreeMaxLogAcc : List (Nat × List Int) → Int
  | [] => 0
  | (j, vs) :: rest =>
    max (logOddPrimes52Hi18.getD j 0 + evalTreeMaxLogSubs 0 vs) (evalTreeMaxLogAcc rest)

theorem treeMaxLogSubsRel_eq_eval (k : Nat) :
    ∀ ts : List OddStoppingTree,
      treeMaxLogSubsRel k ts = evalTreeMaxLogSubs k (ts.map treeMaxLogRel)
  | [] => rfl
  | sub :: rest => by
    simp only [treeMaxLogSubsRel, List.map_cons, evalTreeMaxLogSubs]
    rw [treeMaxLogSubsRel_eq_eval (k + 1) rest]

theorem treeMaxLogAccRel_eq_eval :
    ∀ acc : List (Nat × List OddStoppingTree),
      treeMaxLogAccRel acc = evalTreeMaxLogAcc (acc.map fun p => (p.1, p.2.map treeMaxLogRel))
  | [] => rfl
  | (j, subs) :: rest => by
    simp only [treeMaxLogAccRel, List.map_cons, evalTreeMaxLogAcc]
    rw [treeMaxLogSubsRel_eq_eval 0 subs, treeMaxLogAccRel_eq_eval rest]

theorem treeMaxLogRel_evenNode_eq_eval (acc : List (Nat × List OddStoppingTree)) :
    treeMaxLogRel (.evenNode acc) = evalTreeMaxLogAcc (acc.map fun p => (p.1, p.2.map treeMaxLogRel)) :=
  treeMaxLogAccRel_eq_eval acc

/-- Congruence for `checkCellPrunedRows` whenever `tml₁` and `tml₂` agree on every valid `treeIdx`. -/
theorem checkPrunedRowAt_congr {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {tml₁ tml₂ : Nat → Int}
    (heq : ∀ idx tm, grids.treeMetaTab.get idx = some tm → tml₁ idx = tml₂ idx)
    (c : FiniteCellCert) (np pPower j rowIdx : Nat) :
    checkPrunedRowAt grids dpTab tml₁ c np pPower j rowIdx =
    checkPrunedRowAt grids dpTab tml₂ c np pPower j rowIdx := by
  unfold checkPrunedRowAt
  cases dpTab.get rowIdx with
  | none => rfl
  | some row =>
    cases row with
    | plain _ _ _ _ => rfl
    | folded _ _ _ _ _ _ => rfl
    | pruned md treeIdx tot =>
      dsimp only
      cases htm : grids.treeMetaTab.get treeIdx with
      | none => rfl
      | some tm =>
        dsimp only
        rw [heq treeIdx tm htm]

theorem checkRunLoopPruned_congr {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {tml₁ tml₂ : Nat → Int}
    (heq : ∀ idx tm, grids.treeMetaTab.get idx = some tm → tml₁ idx = tml₂ idx)
    (c : FiniteCellCert) (np pPower : Nat) :
    ∀ rem j rowIdx step,
      checkRunLoopPruned grids dpTab tml₁ c np pPower rem j rowIdx step =
      checkRunLoopPruned grids dpTab tml₂ c np pPower rem j rowIdx step
  | 0, _, _, _ => rfl
  | rem + 1, j, rowIdx, step => by
    simp only [checkRunLoopPruned]
    rw [checkPrunedRowAt_congr heq c np pPower j rowIdx,
        checkRunLoopPruned_congr heq c np pPower rem (j + 1) (rowIdx + step) step]

theorem checkTokenListPruned_congr {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {tml₁ tml₂ : Nat → Int}
    (heq : ∀ idx tm, grids.treeMetaTab.get idx = some tm → tml₁ idx = tml₂ idx)
    (c : FiniteCellCert) (np pPower : Nat) :
    ∀ j toks,
      checkTokenListPruned grids dpTab tml₁ c np pPower j toks =
      checkTokenListPruned grids dpTab tml₂ c np pPower j toks
  | _, [] => rfl
  | j, tok :: rest => by
    simp only [checkTokenListPruned]
    rw [checkRunLoopPruned_congr heq c np pPower _ j _ _,
        checkTokenListPruned_congr heq c np pPower _ rest]

theorem checkWitRunTreePruned_congr {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {tml₁ tml₂ : Nat → Int}
    (heq : ∀ idx tm, grids.treeMetaTab.get idx = some tm → tml₁ idx = tml₂ idx)
    (c : FiniteCellCert) (np pPower : Nat) :
    ∀ j tree,
      checkWitRunTreePruned grids dpTab tml₁ c np pPower j tree =
      checkWitRunTreePruned grids dpTab tml₂ c np pPower j tree
  | _, .empty => rfl
  | j, .leaf toks => by
    simp only [checkWitRunTreePruned]
    rw [checkTokenListPruned_congr heq c np pPower j toks]
  | j, .branch l r => by
    simp only [checkWitRunTreePruned]
    rw [checkWitRunTreePruned_congr heq c np pPower j l]
    cases checkWitRunTreePruned grids dpTab tml₂ c np pPower j l with
    | none => rfl
    | some jm => exact checkWitRunTreePruned_congr heq c np pPower jm r

theorem checkCellPrunedRows_congr {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    {tml₁ tml₂ : Nat → Int}
    (heq : ∀ idx tm, grids.treeMetaTab.get idx = some tm → tml₁ idx = tml₂ idx)
    (c : FiniteCellCert) (np : Nat) :
    checkCellPrunedRows grids dpTab tml₁ c np =
    checkCellPrunedRows grids dpTab tml₂ c np := by
  unfold checkCellPrunedRows
  rw [checkWitRunTreePruned_congr heq c np 1 (c.zBin + 1) c.firstWits,
      checkWitRunTreePruned_congr heq c np 2 (c.zBin + 1) c.squareWits]

/-! ## 4. Tree-Cap Checker (`checkCellTreeCap`) & `TreeMaxLogTab` -/

def checkTreeCapRowAt (dpTab : DpRowTab) (treeMaxLog18 : Nat → Int) (c : FiniteCellCert)
    (pPower j rowIdx : Nat) : Bool :=
  match dpTab.get rowIdx with
  | some (.pruned _ treeIdx _) =>
    let tLog18 := treeMaxLog18 treeIdx
    if bltInt tLog18 0 then false
    else
      let lhs := ((pPower * j * OrdS18.toNat + tLog18.toNat * c.stepInv : Nat) : Int) * (c.aDen : Int)
      let rhs := (c.aNum : Int) * ((c.stepInv * OrdS18.toNat : Nat) : Int)
      bleInt lhs rhs
  | _ => true

def checkRunLoopTreeCap (dpTab : DpRowTab) (treeMaxLog18 : Nat → Int) (c : FiniteCellCert)
    (pPower : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, j, rowIdx, step =>
    checkTreeCapRowAt dpTab treeMaxLog18 c pPower j rowIdx &&
    checkRunLoopTreeCap dpTab treeMaxLog18 c pPower rem (j + 1) (rowIdx + step) step

def checkTokenListTreeCap (dpTab : DpRowTab) (treeMaxLog18 : Nat → Int) (c : FiniteCellCert)
    (pPower : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, tok :: rest =>
    let runLen := tok % 512
    let rem := tok / 512
    let step := rem % 2
    let rowIdx := rem / 2
    checkRunLoopTreeCap dpTab treeMaxLog18 c pPower runLen j rowIdx step &&
    checkTokenListTreeCap dpTab treeMaxLog18 c pPower (j + runLen) rest

def checkWitRunTreeCap (dpTab : DpRowTab) (treeMaxLog18 : Nat → Int) (c : FiniteCellCert)
    (pPower : Nat) : Nat → WitRunTree → Option Nat
  | j, .empty => some j
  | j, .leaf toks =>
    if checkTokenListTreeCap dpTab treeMaxLog18 c pPower j toks then
      some (j + toks.foldl (fun a tok => a + tok % 512) 0)
    else none
  | j, .branch l r =>
    match checkWitRunTreeCap dpTab treeMaxLog18 c pPower j l with
    | none => none
    | some jMid => checkWitRunTreeCap dpTab treeMaxLog18 c pPower jMid r

def checkCellTreeCap (dpTab : DpRowTab) (treeMaxLog18 : Nat → Int) (c : FiniteCellCert) : Bool :=
  (checkWitRunTreeCap dpTab treeMaxLog18 c 1 (c.zBin + 1) c.firstWits).isSome &&
  (checkWitRunTreeCap dpTab treeMaxLog18 c 2 (c.zBin + 1) c.squareWits).isSome

theorem checkTreeCapRowAt_of_noPruned {dpTab : DpRowTab} (hnp : dpTab.noPruned = true)
    (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert) (pPower j rowIdx : Nat) :
    checkTreeCapRowAt dpTab tml₁ c pPower j rowIdx =
    checkTreeCapRowAt dpTab tml₂ c pPower j rowIdx := by
  unfold checkTreeCapRowAt
  cases hget : dpTab.get rowIdx with
  | none => rfl
  | some row =>
    cases row with
    | plain _ _ _ _ => rfl
    | folded _ _ _ _ _ _ => rfl
    | pruned md tid tot => exact absurd hget (DpRowTab.noPruned_sound hnp rowIdx md tid tot)

theorem checkRunLoopTreeCap_of_noPruned {dpTab : DpRowTab} (hnp : dpTab.noPruned = true)
    (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert) (pPower : Nat) :
    ∀ rem j rowIdx step,
      checkRunLoopTreeCap dpTab tml₁ c pPower rem j rowIdx step =
      checkRunLoopTreeCap dpTab tml₂ c pPower rem j rowIdx step
  | 0, _, _, _ => rfl
  | rem + 1, j, rowIdx, step => by
    simp only [checkRunLoopTreeCap]
    rw [checkTreeCapRowAt_of_noPruned hnp tml₁ tml₂ c pPower j rowIdx,
        checkRunLoopTreeCap_of_noPruned hnp tml₁ tml₂ c pPower rem (j + 1) (rowIdx + step) step]

theorem checkTokenListTreeCap_of_noPruned {dpTab : DpRowTab} (hnp : dpTab.noPruned = true)
    (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert) (pPower : Nat) :
    ∀ j toks,
      checkTokenListTreeCap dpTab tml₁ c pPower j toks =
      checkTokenListTreeCap dpTab tml₂ c pPower j toks
  | _, [] => rfl
  | j, tok :: rest => by
    simp only [checkTokenListTreeCap]
    rw [checkRunLoopTreeCap_of_noPruned hnp tml₁ tml₂ c pPower _ j _ _,
        checkTokenListTreeCap_of_noPruned hnp tml₁ tml₂ c pPower _ rest]

theorem checkWitRunTreeCap_of_noPruned {dpTab : DpRowTab} (hnp : dpTab.noPruned = true)
    (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert) (pPower : Nat) :
    ∀ j tree,
      checkWitRunTreeCap dpTab tml₁ c pPower j tree =
      checkWitRunTreeCap dpTab tml₂ c pPower j tree
  | _, .empty => rfl
  | j, .leaf toks => by
    simp only [checkWitRunTreeCap]
    rw [checkTokenListTreeCap_of_noPruned hnp tml₁ tml₂ c pPower j toks]
  | j, .branch l r => by
    simp only [checkWitRunTreeCap]
    rw [checkWitRunTreeCap_of_noPruned hnp tml₁ tml₂ c pPower j l]
    cases checkWitRunTreeCap dpTab tml₂ c pPower j l with
    | none => rfl
    | some jm => exact checkWitRunTreeCap_of_noPruned hnp tml₁ tml₂ c pPower jm r

theorem checkCellTreeCap_of_noPruned {dpTab : DpRowTab} (hnp : dpTab.noPruned = true)
    (tml₁ tml₂ : Nat → Int) (c : FiniteCellCert) :
    checkCellTreeCap dpTab tml₁ c = checkCellTreeCap dpTab tml₂ c := by
  unfold checkCellTreeCap
  rw [checkWitRunTreeCap_of_noPruned hnp tml₁ tml₂ c 1 (c.zBin + 1) c.firstWits,
      checkWitRunTreeCap_of_noPruned hnp tml₁ tml₂ c 2 (c.zBin + 1) c.squareWits]

def countPrimesFromBins18 (stepInv zBin : Nat) : Nat :=
  let bins := bins18For stepInv
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | rem + 1, j, acc => go rem (j + 1) (acc + (bins j).smallPrimes.length)
  go zBin 1 0

def checkTreeMaxLogAux (tab : ZTab) : Nat → List TreeCertEntry → Bool
  | _, [] => true
  | idx, e :: rest =>
    (tab.get idx == fastTreeMaxLog18 e.tree) &&
    checkTreeMaxLogAux tab (idx + 1) rest

theorem checkTreeMaxLogAux_append {tab : ZTab} {idx : Nat} {xs ys : List TreeCertEntry}
    (h₁ : checkTreeMaxLogAux tab idx xs = true)
    (h₂ : checkTreeMaxLogAux tab (idx + xs.length) ys = true) :
    checkTreeMaxLogAux tab idx (xs ++ ys) = true := by
  induction xs generalizing idx with
  | nil =>
    simp only [List.nil_append]
    simp only [List.length_nil, Nat.add_zero] at h₂
    exact h₂
  | cons e tl ih =>
    simp only [checkTreeMaxLogAux, List.cons_append, Bool.and_eq_true] at h₁ ⊢
    refine ⟨h₁.1, ih h₁.2 ?_⟩
    have ha : idx + 1 + tl.length = idx + (tl.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 tl.length]
    rw [ha]
    exact h₂

theorem checkTreeMaxLogAux_get {tab : ZTab} {entries : List TreeCertEntry} {start : Nat}
    (h : checkTreeMaxLogAux tab start entries = true) :
    ∀ k, k < entries.length →
      tab.get (start + k) = fastTreeMaxLog18 (entries.getD k ⟨0, 0, .evenNode []⟩).tree := by
  induction entries generalizing start with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons e tl ih =>
    simp only [checkTreeMaxLogAux, Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    cases k with
    | zero => simpa [List.getD] using h.1
    | succ k' =>
      have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
      have hrec := ih h.2 k' hk'
      have ha : start + 1 + k' = start + (k' + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 k']
      rw [ha] at hrec
      simpa [List.getD] using hrec

/-! ## 5. Unified Per-Cell Ordinary Witness Predicate & Table-Backed Constructors -/

/-- Complete pure-`Init` ordinary certificate witness for cell `c` in `dpTab`
    against `sharedGridsExt`, `bins18For`, `headProf18`, and `treeMaxLog18`. -/
def OrdCellCertOK (grids : SharedPrimeGrids) (dpTab : DpRowTab)
    (treeMaxLog18 : Nat → Int) (c : FiniteCellCert) : Prop :=
  ∃ grid cap,
    findPrimeGrid grids c.stepInv = some grid ∧
    2 * c.zBin ≤ cap ∧
    c.lowerCap ≤ cap ∧
    c.ordCap ≤ cap ∧
    let bins18 := bins18For c.stepInv
    let hb := (ordFoldBlock c.stepInv c.ordFoldPrime).1
    let hp0 := headProf18 c.stepInv c.ordFoldPrime false
    let hpP := headProf18 c.stepInv c.ordFoldPrime true
    let fold0 := runFoldedDp18 bins18 hb c.zBin cap hp0.2.1 hp0.2.2 (-18) (c.mode == .quad)
    let foldP := runFoldedDp18 bins18 hb c.zBin cap hpP.2.1 hpP.2.2 (-18) true
    checkDpTabForCfg c.dpCfgId (runGapDp18 bins18 c.zBin cap).1 (runCountDp18 bins18 c.zBin cap).1
      fold0.1.1 fold0.2.1 foldP.1.1 foldP.2.1 true
      (c.ordFoldPrime != 0) (c.ordFoldPrime != 0 && c.mode == .quad) dpTab = true ∧
    checkCellOrdScalars grid bins18 c
      ((runGapDp18 bins18 c.zBin cap).2.getD c.lowerCap (-1))
      ((runCountDp18 bins18 c.zBin cap).2.getD c.lowerCap SciHi18.zero)
      (foldP.1.2.getD c.lowerCap SciHi18.zero) (foldP.2.2.getD c.lowerCap SciHi18.zero) = true ∧
    checkCellPrunedRows grids dpTab treeMaxLog18 c (countPrimesFromBins18 c.stepInv c.zBin) = true ∧
    checkCellTreeCap dpTab treeMaxLog18 c = true

/-- Helper checking a single cell `c` against pre-verified ground-literal DP tables at `(si, z, fp, md, dpId, cap)`. -/
def checkCellWithTables (grids : SharedPrimeGrids) (grid : SharedPrimeGrid) (dpTab : DpRowTab)
    (treeMaxLog18 : Nat → Int) (si z fp : Nat) (md : WeightMode) (dpId cap : Nat)
    (gLo : List Int) (cLo fLoP dLoP : List SciHi18) (np : Nat) (c : FiniteCellCert) : Bool :=
  (c.stepInv == si) && (c.zBin == z) && (c.ordFoldPrime == fp) &&
  (c.mode == md) && (c.dpCfgId == dpId) &&
  Nat.ble (2 * c.zBin) cap && Nat.ble c.lowerCap cap && Nat.ble c.ordCap cap &&
  checkCellOrdScalars grid (bins18For si) c
    (gLo.getD c.lowerCap (-1)) (cLo.getD c.lowerCap SciHi18.zero)
    (fLoP.getD c.lowerCap SciHi18.zero) (dLoP.getD c.lowerCap SciHi18.zero) &&
  checkCellPrunedRows grids dpTab treeMaxLog18 c np &&
  checkCellTreeCap dpTab treeMaxLog18 c

/-- Soundness for folded `.quad` cells (`fp ≠ 0`, `md = .quad`, both `fold0` and `foldP` active). -/
theorem ordCellCertOK_of_tables_quadFold
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {treeMaxLog18 : Nat → Int} {si z fp dpId cap : Nat}
    {gUp gLo : List Int} {cUp cLo fb0 fd0 fbP flP fdP dlP : List SciHi18} {c : FiniteCellCert}
    (hfg : findPrimeGrid grids si = some grid)
    (hGap : runGapDp18 (bins18For si) z cap = (gUp, gLo))
    (hCnt : runCountDp18 (bins18For si) z cap = (cUp, cLo))
    (hF0 :
      let hb := (ordFoldBlock si fp).1
      let hp0 := headProf18 si fp false
      (runFoldedDp18 (bins18For si) hb z cap hp0.2.1 hp0.2.2 (-18) true).1.1 = fb0 ∧
      (runFoldedDp18 (bins18For si) hb z cap hp0.2.1 hp0.2.2 (-18) true).2.1 = fd0)
    (hFP :
      let hb := (ordFoldBlock si fp).1
      let hpP := headProf18 si fp true
      runFoldedDp18 (bins18For si) hb z cap hpP.2.1 hpP.2.2 (-18) true = ((fbP, flP), (fdP, dlP)))
    (hDp : checkDpTabForCfg dpId gUp cUp fb0 fd0 fbP fdP true (fp != 0) (fp != 0) dpTab = true)
    (hCell : checkCellWithTables grids grid dpTab treeMaxLog18 si z fp .quad dpId cap gLo cLo flP dlP
      (countPrimesFromBins18 si z) c = true) :
    OrdCellCertOK grids dpTab treeMaxLog18 c := by
  unfold checkCellWithTables at hCell
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCell
  rcases hCell with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi, hz⟩, hfp⟩, hmd⟩, hid⟩, h2z⟩, hlo⟩, hord⟩, hsc⟩, hpr⟩, htc⟩
  subst hsi; subst hz; subst hfp; subst hid
  refine ⟨grid, cap, hfg, h2z, hlo, hord, ?_, ?_, hpr, htc⟩
  · rw [hmd, hGap, hCnt]
    simp only [beq_self_eq_true, Bool.and_true]
    rw [hF0.1, hF0.2, hFP]
    exact hDp
  · rw [hGap, hCnt, hFP]
    exact hsc

/-- Soundness for folded `.linear` cells (`fp ≠ 0`, `md = .linear`, `fold0` with `trackDeg = false`, `hasPrim = false`, `lowerMode ≠ 2`). -/
theorem ordCellCertOK_of_tables_linFold
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {treeMaxLog18 : Nat → Int} {si z fp dpId cap : Nat}
    {gUp gLo : List Int} {cUp cLo fb0 fd0 : List SciHi18} {c : FiniteCellCert}
    (hfg : findPrimeGrid grids si = some grid)
    (hnp : dpTab.noPruned = true)
    (hlm : c.lowerMode ≠ 2)
    (hGap : runGapDp18 (bins18For si) z cap = (gUp, gLo))
    (hCnt : runCountDp18 (bins18For si) z cap = (cUp, cLo))
    (hF0 :
      let hb := (ordFoldBlock si fp).1
      let hp0 := headProf18 si fp false
      (runFoldedDp18 (bins18For si) hb z cap hp0.2.1 hp0.2.2 (-18) false).1.1 = fb0 ∧
      (runFoldedDp18 (bins18For si) hb z cap hp0.2.1 hp0.2.2 (-18) false).2.1 = fd0)
    (hDp : checkDpTabForCfg dpId gUp cUp fb0 fd0 [] [] true (fp != 0) false dpTab = true)
    (hCell : checkCellWithTables grids grid dpTab (fun _ => 0) si z fp .linear dpId cap gLo cLo [] [] 0 c = true) :
    OrdCellCertOK grids dpTab treeMaxLog18 c := by
  unfold checkCellWithTables at hCell
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCell
  rcases hCell with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi, hz⟩, hfp⟩, hmd⟩, hid⟩, h2z⟩, hlo⟩, hord⟩, hsc⟩, hpr⟩, htc⟩
  subst hsi; subst hz; subst hfp; subst hid
  refine ⟨grid, cap, hfg, h2z, hlo, hord, ?_, ?_, ?_, ?_⟩
  · rw [hmd, hGap, hCnt]
    have hqF : (WeightMode.linear == WeightMode.quad) = false := rfl
    simp only [hqF, Bool.and_false]
    rw [hF0.1, hF0.2, checkDpTabForCfg_ignore_prim]
    exact hDp
  · rw [hGap, hCnt, checkCellOrdScalars_ignore_fold _ _ _ _ _ _ _ hlm]
    simpa [List.getD] using hsc
  · rw [checkCellPrunedRows_of_noPruned hnp treeMaxLog18 (fun _ => 0) c (countPrimesFromBins18 c.stepInv c.zBin) 0]
    exact hpr
  · exact checkCellTreeCap_of_noPruned hnp treeMaxLog18 (fun _ => 0) c ▸ htc

/-- Soundness for plain non-folded cells (`fp = 0`, `dpTab.noPruned = true`, `lowerMode ≠ 2`). -/
theorem ordCellCertOK_of_tables_plain
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {treeMaxLog18 : Nat → Int} {si z dpId cap : Nat} {md : WeightMode}
    {gUp gLo : List Int} {cUp cLo : List SciHi18} {c : FiniteCellCert}
    (hfg : findPrimeGrid grids si = some grid)
    (hnp : dpTab.noPruned = true)
    (hlm : c.lowerMode ≠ 2)
    (hGap : runGapDp18 (bins18For si) z cap = (gUp, gLo))
    (hCnt : runCountDp18 (bins18For si) z cap = (cUp, cLo))
    (hDp : checkDpTabForCfg dpId gUp cUp [] [] [] [] true false false dpTab = true)
    (hCell : checkCellWithTables grids grid dpTab (fun _ => 0) si z 0 md dpId cap gLo cLo [] [] 0 c = true) :
    OrdCellCertOK grids dpTab treeMaxLog18 c := by
  unfold checkCellWithTables at hCell
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCell
  rcases hCell with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi, hz⟩, hfp⟩, hmd⟩, hid⟩, h2z⟩, hlo⟩, hord⟩, hsc⟩, hpr⟩, htc⟩
  subst hsi; subst hz; subst hmd; subst hid
  refine ⟨grid, cap, hfg, h2z, hlo, hord, ?_, ?_, ?_, ?_⟩
  · rw [hfp, hGap, hCnt]
    have h0 : ((0 : Nat) != 0) = false := rfl
    simp only [h0, Bool.false_and]
    rw [checkDpTabForCfg_ignore_fold]
    exact hDp
  · rw [hGap, hCnt, checkCellOrdScalars_ignore_fold _ _ _ _ _ _ _ hlm]
    simpa [List.getD] using hsc
  · rw [checkCellPrunedRows_of_noPruned hnp treeMaxLog18 (fun _ => 0) c (countPrimesFromBins18 c.stepInv c.zBin) 0]
    exact hpr
  · exact checkCellTreeCap_of_noPruned hnp treeMaxLog18 (fun _ => 0) c ▸ htc

/-- Change `treeMaxLog18` freely on any non-pruned chunk (`dpTab.noPruned = true`). -/
theorem ordCellCertOK_congr_noPruned {grids : SharedPrimeGrids} {dpTab : DpRowTab}
    (hnp : dpTab.noPruned = true) {tml₁ tml₂ : Nat → Int} {c : FiniteCellCert}
    (h : OrdCellCertOK grids dpTab tml₁ c) :
    OrdCellCertOK grids dpTab tml₂ c := by
  rcases h with ⟨grid, cap, hfg, h2z, hlo, hord, hdp, hsc, hpr, htc⟩
  refine ⟨grid, cap, hfg, h2z, hlo, hord, hdp, hsc, ?_, ?_⟩
  · rw [checkCellPrunedRows_of_noPruned hnp tml₂ tml₁ c (countPrimesFromBins18 c.stepInv c.zBin)
      (countPrimesFromBins18 c.stepInv c.zBin)]
    exact hpr
  · rw [checkCellTreeCap_of_noPruned hnp tml₂ tml₁ c]
    exact htc

/-! ## 6. Incremental Multi-`zBin` Sweep Checkers Operating Directly on `chunk.certs` -/

/-- Match predicate for a cell `c` belonging to sweep `(si, fp, md)` and key `(nextZ, dpId)`. -/
def cellMatchesKey (si fp : Nat) (md : WeightMode) (nextZ dpId : Nat) (c : FiniteCellCert) : Bool :=
  (c.stepInv == si) && (c.zBin == nextZ) && (c.ordFoldPrime == fp) &&
  (c.mode == md) && (c.dpCfgId == dpId)

/-- Incremental sweep for plain non-folded cells (`fp = 0`, `dpTab.noPruned = true`) indexed by
    increasing `(nextZ, dpId)` keys starting from a checkpoint `(curZ, gSt, cSt)`! -/
def checkPlainSweepCerts (grids : SharedPrimeGrids) (grid : SharedPrimeGrid) (dpTab : DpRowTab)
    (si cap : Nat) (md : WeightMode) (certs : List FiniteCellCert) :
    Nat → List Int × List Int → List SciHi18 × List SciHi18 →
    List (Nat × Nat) → Bool
  | _, _, _, [] => true
  | curZ, gSt, cSt, (nextZ, dpId) :: rest =>
    if Nat.blt nextZ curZ then false
    else
      let d := nextZ - curZ
      match runGapDp18.go (bins18For si) cap d (curZ + 1) gSt,
            runCountDp18.go (bins18For si) d (curZ + 1) cSt with
      | gSt', cSt' =>
        checkDpTabForCfg dpId gSt'.1 cSt'.1 [] [] [] [] true false false dpTab &&
        certs.all (fun c =>
          if cellMatchesKey si 0 md nextZ dpId c then
            (c.lowerMode != 2) &&
            checkCellWithTables grids grid dpTab (fun _ => 0) si nextZ 0 md dpId cap
              gSt'.2 cSt'.2 [] [] 0 c
          else true) &&
        checkPlainSweepCerts grids grid dpTab si cap md certs nextZ gSt' cSt' rest

theorem checkPlainSweepCerts_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {treeMaxLog18 : Nat → Int} {si cap : Nat} {md : WeightMode}
    {certs : List FiniteCellCert}
    (hfg : findPrimeGrid grids si = some grid)
    (hnp : dpTab.noPruned = true) :
    ∀ (curZ : Nat) (gSt : List Int × List Int) (cSt : List SciHi18 × List SciHi18)
      (keys : List (Nat × Nat)),
      runGapDp18 (bins18For si) curZ cap = gSt →
      runCountDp18 (bins18For si) curZ cap = cSt →
      checkPlainSweepCerts grids grid dpTab si cap md certs curZ gSt cSt keys = true →
      ∀ c ∈ certs, keys.any (fun k => cellMatchesKey si 0 md k.1 k.2 c) = true →
        OrdCellCertOK grids dpTab treeMaxLog18 c
  | _, _, _, [], _, _, _, _, _, hkey => by
    simp at hkey
  | curZ, gSt, cSt, (nextZ, dpId) :: rest, hg, hc, hsw, c, hcmem, hkey => by
    unfold checkPlainSweepCerts at hsw
    by_cases hlt : Nat.blt nextZ curZ = true
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at hsw
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsw
      have hle : curZ ≤ nextZ := Nat.le_of_not_lt fun h => hlt (Nat.blt_eq.mpr h)
      have hadd : curZ + (nextZ - curZ) = nextZ := Nat.add_sub_of_le hle
      have hg' : runGapDp18 (bins18For si) nextZ cap =
          runGapDp18.go (bins18For si) cap (nextZ - curZ) (curZ + 1) gSt := by
        calc runGapDp18 (bins18For si) nextZ cap
            = runGapDp18 (bins18For si) (curZ + (nextZ - curZ)) cap := by rw [hadd]
          _ = runGapDp18.go (bins18For si) cap (nextZ - curZ) (1 + curZ)
                (runGapDp18 (bins18For si) curZ cap) := by
              rw [runGapDp18_eq_go, runGapDp18_go_add, ← runGapDp18_eq_go]
          _ = runGapDp18.go (bins18For si) cap (nextZ - curZ) (curZ + 1) gSt := by
              rw [hg, Nat.add_comm 1 curZ]
      have hc' : runCountDp18 (bins18For si) nextZ cap =
          runCountDp18.go (bins18For si) (nextZ - curZ) (curZ + 1) cSt := by
        calc runCountDp18 (bins18For si) nextZ cap
            = runCountDp18 (bins18For si) (curZ + (nextZ - curZ)) cap := by rw [hadd]
          _ = runCountDp18.go (bins18For si) (nextZ - curZ) (1 + curZ)
                (runCountDp18 (bins18For si) curZ cap) := by
              rw [runCountDp18_eq_go, runCountDp18_go_add, ← runCountDp18_eq_go]
          _ = runCountDp18.go (bins18For si) (nextZ - curZ) (curZ + 1) cSt := by
              rw [hc, Nat.add_comm 1 curZ]
      simp only [List.any_cons, Bool.or_eq_true] at hkey
      rcases hkey with hmatch | hrest
      · have hcell := List.all_eq_true.mp hsw.1.2 c hcmem
        simp only [hmatch, ↓reduceIte, Bool.and_eq_true] at hcell
        have hlm : c.lowerMode ≠ 2 := fun h2 => by
          have := hcell.1; rw [h2] at this; exact Bool.false_ne_true this
        exact ordCellCertOK_of_tables_plain hfg hnp hlm hg' hc' hsw.1.1 hcell.2
      · exact checkPlainSweepCerts_sound hfg hnp nextZ _ _ rest hg' hc' hsw.2 c hcmem hrest

/-- Incremental sweep for folded `.quad` cells (`fp ≠ 0`, `md = .quad`, both `fold0` & `foldP`)! -/
def checkQuadFoldSweepCerts (grids : SharedPrimeGrids) (grid : SharedPrimeGrid) (dpTab : DpRowTab)
    (treeMaxLog18 : Nat → Int) (si fp cap : Nat) (certs : List FiniteCellCert) :
    Nat → List Int × List Int → List SciHi18 × List SciHi18 →
    ((List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18)) →
    ((List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18)) →
    List (Nat × Nat) → Bool
  | _, _, _, _, _, [] => true
  | curZ, gSt, cSt, f0St, fPSt, (nextZ, dpId) :: rest =>
    if Nat.blt nextZ curZ then false
    else
      let d := nextZ - curZ
      match runGapDp18.go (bins18For si) cap d (curZ + 1) gSt,
            runCountDp18.go (bins18For si) d (curZ + 1) cSt,
            runFoldedDp18.go (bins18For si) true d (curZ + 1) f0St.1 f0St.2,
            runFoldedDp18.go (bins18For si) true d (curZ + 1) fPSt.1 fPSt.2 with
      | gSt', cSt', f0St', fPSt' =>
        let np := countPrimesFromBins18 si nextZ
        checkDpTabForCfg dpId gSt'.1 cSt'.1 f0St'.1.1 f0St'.2.1 fPSt'.1.1 fPSt'.2.1
          true (fp != 0) (fp != 0) dpTab &&
        certs.all (fun c =>
          if cellMatchesKey si fp .quad nextZ dpId c then
            checkCellWithTables grids grid dpTab treeMaxLog18 si nextZ fp .quad dpId cap
              gSt'.2 cSt'.2 fPSt'.1.2 fPSt'.2.2 np c
          else true) &&
        checkQuadFoldSweepCerts grids grid dpTab treeMaxLog18 si fp cap certs nextZ gSt' cSt' f0St' fPSt' rest

theorem checkQuadFoldSweepCerts_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {treeMaxLog18 : Nat → Int} {si fp cap : Nat}
    {certs : List FiniteCellCert}
    (hfg : findPrimeGrid grids si = some grid) :
    ∀ (curZ : Nat) (gSt : List Int × List Int) (cSt : List SciHi18 × List SciHi18)
      (f0St fPSt : (List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18))
      (keys : List (Nat × Nat)),
      (ordFoldBlock si fp).1 ≤ curZ →
      runGapDp18 (bins18For si) curZ cap = gSt →
      runCountDp18 (bins18For si) curZ cap = cSt →
      runFoldedDp18 (bins18For si) (ordFoldBlock si fp).1 curZ cap
        (headProf18 si fp false).2.1 (headProf18 si fp false).2.2 (-18) true = f0St →
      runFoldedDp18 (bins18For si) (ordFoldBlock si fp).1 curZ cap
        (headProf18 si fp true).2.1 (headProf18 si fp true).2.2 (-18) true = fPSt →
      checkQuadFoldSweepCerts grids grid dpTab treeMaxLog18 si fp cap certs curZ gSt cSt f0St fPSt keys = true →
      ∀ c ∈ certs, keys.any (fun k => cellMatchesKey si fp .quad k.1 k.2 c) = true →
        OrdCellCertOK grids dpTab treeMaxLog18 c
  | _, _, _, _, _, [], _, _, _, _, _, _, _, _, hkey => by
    simp at hkey
  | curZ, gSt, cSt, f0St, fPSt, (nextZ, dpId) :: rest, hhb, hg, hc, hf0, hfP, hsw, c, hcmem, hkey => by
    unfold checkQuadFoldSweepCerts at hsw
    by_cases hlt : Nat.blt nextZ curZ = true
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at hsw
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsw
      have hle : curZ ≤ nextZ := Nat.le_of_not_lt fun h => hlt (Nat.blt_eq.mpr h)
      have hhb' : (ordFoldBlock si fp).1 ≤ nextZ := Nat.le_trans hhb hle
      have hadd : curZ + (nextZ - curZ) = nextZ := Nat.add_sub_of_le hle
      have hsub : (nextZ - (ordFoldBlock si fp).1) = (curZ - (ordFoldBlock si fp).1) + (nextZ - curZ) := by
        have h1 := Nat.add_sub_of_le hhb
        have h2 := Nat.add_sub_of_le hhb'
        have h3 : (ordFoldBlock si fp).1 + ((curZ - (ordFoldBlock si fp).1) + (nextZ - curZ)) =
            (ordFoldBlock si fp).1 + (nextZ - (ordFoldBlock si fp).1) := by
          rw [← Nat.add_assoc, h1, hadd, h2]
        exact (Nat.add_left_cancel h3).symm
      have hjf : (ordFoldBlock si fp).1 + 1 + (curZ - (ordFoldBlock si fp).1) = curZ + 1 := by
        have h1 := Nat.add_sub_of_le hhb
        calc (ordFoldBlock si fp).1 + 1 + (curZ - (ordFoldBlock si fp).1)
            = (ordFoldBlock si fp).1 + (curZ - (ordFoldBlock si fp).1) + 1 := by
              rw [Nat.add_assoc, Nat.add_comm 1 _, ← Nat.add_assoc]
          _ = curZ + 1 := by rw [h1]
      have hg' : runGapDp18 (bins18For si) nextZ cap =
          runGapDp18.go (bins18For si) cap (nextZ - curZ) (curZ + 1) gSt := by
        calc runGapDp18 (bins18For si) nextZ cap
            = runGapDp18 (bins18For si) (curZ + (nextZ - curZ)) cap := by rw [hadd]
          _ = runGapDp18.go (bins18For si) cap (nextZ - curZ) (1 + curZ)
                (runGapDp18 (bins18For si) curZ cap) := by
              rw [runGapDp18_eq_go, runGapDp18_go_add, ← runGapDp18_eq_go]
          _ = runGapDp18.go (bins18For si) cap (nextZ - curZ) (curZ + 1) gSt := by
              rw [hg, Nat.add_comm 1 curZ]
      have hc' : runCountDp18 (bins18For si) nextZ cap =
          runCountDp18.go (bins18For si) (nextZ - curZ) (curZ + 1) cSt := by
        calc runCountDp18 (bins18For si) nextZ cap
            = runCountDp18 (bins18For si) (curZ + (nextZ - curZ)) cap := by rw [hadd]
          _ = runCountDp18.go (bins18For si) (nextZ - curZ) (1 + curZ)
                (runCountDp18 (bins18For si) curZ cap) := by
              rw [runCountDp18_eq_go, runCountDp18_go_add, ← runCountDp18_eq_go]
          _ = runCountDp18.go (bins18For si) (nextZ - curZ) (curZ + 1) cSt := by
              rw [hc, Nat.add_comm 1 curZ]
      have hf0' : runFoldedDp18 (bins18For si) (ordFoldBlock si fp).1 nextZ cap
          (headProf18 si fp false).2.1 (headProf18 si fp false).2.2 (-18) true =
          runFoldedDp18.go (bins18For si) true (nextZ - curZ) (curZ + 1) f0St.1 f0St.2 := by
        rw [runFoldedDp18_eq_go]
        simp only [hhb', ↓reduceIte, hsub]
        rw [runFoldedDp18_go_add, hjf]
        have hf0_u : runFoldedDp18.go (bins18For si) true (curZ - (ordFoldBlock si fp).1)
            ((ordFoldBlock si fp).1 + 1)
            ((seedFromHeadProfile (headProf18 si fp false).2.1 (-18) cap).1,
             (seedFromHeadProfile (headProf18 si fp false).2.2 (-18) cap).1)
            ((seedFromHeadProfile (headProf18 si fp false).2.1 (-18) cap).2,
             (seedFromHeadProfile (headProf18 si fp false).2.2 (-18) cap).2) = f0St := by
          simpa [runFoldedDp18_eq_go, hhb] using hf0
        rw [hf0_u]
      have hfP' : runFoldedDp18 (bins18For si) (ordFoldBlock si fp).1 nextZ cap
          (headProf18 si fp true).2.1 (headProf18 si fp true).2.2 (-18) true =
          runFoldedDp18.go (bins18For si) true (nextZ - curZ) (curZ + 1) fPSt.1 fPSt.2 := by
        rw [runFoldedDp18_eq_go]
        simp only [hhb', ↓reduceIte, hsub]
        rw [runFoldedDp18_go_add, hjf]
        have hfP_u : runFoldedDp18.go (bins18For si) true (curZ - (ordFoldBlock si fp).1)
            ((ordFoldBlock si fp).1 + 1)
            ((seedFromHeadProfile (headProf18 si fp true).2.1 (-18) cap).1,
             (seedFromHeadProfile (headProf18 si fp true).2.2 (-18) cap).1)
            ((seedFromHeadProfile (headProf18 si fp true).2.1 (-18) cap).2,
             (seedFromHeadProfile (headProf18 si fp true).2.2 (-18) cap).2) = fPSt := by
          simpa [runFoldedDp18_eq_go, hhb] using hfP
        rw [hfP_u]
      simp only [List.any_cons, Bool.or_eq_true] at hkey
      rcases hkey with hmatch | hrest
      · have hcell := List.all_eq_true.mp hsw.1.2 c hcmem
        simp only [hmatch, ↓reduceIte] at hcell
        exact ordCellCertOK_of_tables_quadFold hfg hg' hc' ⟨by rw [hf0'], by rw [hf0']⟩ hfP' hsw.1.1 hcell
      · exact checkQuadFoldSweepCerts_sound hfg nextZ _ _ _ _ rest hhb' hg' hc' hf0' hfP' hsw.2 c hcmem hrest

/-- Incremental sweep for folded `.linear` cells (`fp ≠ 0`, `md = .linear`, `dpTab.noPruned = true`)! -/
def checkLinFoldSweepCerts (grids : SharedPrimeGrids) (grid : SharedPrimeGrid) (dpTab : DpRowTab)
    (si fp cap : Nat) (certs : List FiniteCellCert) :
    Nat → List Int × List Int → List SciHi18 × List SciHi18 →
    ((List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18)) →
    List (Nat × Nat) → Bool
  | _, _, _, _, [] => true
  | curZ, gSt, cSt, f0St, (nextZ, dpId) :: rest =>
    if Nat.blt nextZ curZ then false
    else
      let d := nextZ - curZ
      match runGapDp18.go (bins18For si) cap d (curZ + 1) gSt,
            runCountDp18.go (bins18For si) d (curZ + 1) cSt,
            runFoldedDp18.go (bins18For si) false d (curZ + 1) f0St.1 f0St.2 with
      | gSt', cSt', f0St' =>
        checkDpTabForCfg dpId gSt'.1 cSt'.1 f0St'.1.1 f0St'.2.1 [] []
          true (fp != 0) false dpTab &&
        certs.all (fun c =>
          if cellMatchesKey si fp .linear nextZ dpId c then
            (c.lowerMode != 2) &&
            checkCellWithTables grids grid dpTab (fun _ => 0) si nextZ fp .linear dpId cap
              gSt'.2 cSt'.2 [] [] 0 c
          else true) &&
        checkLinFoldSweepCerts grids grid dpTab si fp cap certs nextZ gSt' cSt' f0St' rest

theorem checkLinFoldSweepCerts_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab}
    {treeMaxLog18 : Nat → Int} {si fp cap : Nat}
    {certs : List FiniteCellCert}
    (hfg : findPrimeGrid grids si = some grid)
    (hnp : dpTab.noPruned = true) :
    ∀ (curZ : Nat) (gSt : List Int × List Int) (cSt : List SciHi18 × List SciHi18)
      (f0St : (List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18))
      (keys : List (Nat × Nat)),
      (ordFoldBlock si fp).1 ≤ curZ →
      runGapDp18 (bins18For si) curZ cap = gSt →
      runCountDp18 (bins18For si) curZ cap = cSt →
      runFoldedDp18 (bins18For si) (ordFoldBlock si fp).1 curZ cap
        (headProf18 si fp false).2.1 (headProf18 si fp false).2.2 (-18) false = f0St →
      checkLinFoldSweepCerts grids grid dpTab si fp cap certs curZ gSt cSt f0St keys = true →
      ∀ c ∈ certs, keys.any (fun k => cellMatchesKey si fp .linear k.1 k.2 c) = true →
        OrdCellCertOK grids dpTab treeMaxLog18 c
  | _, _, _, _, [], _, _, _, _, _, _, _, hkey => by
    simp at hkey
  | curZ, gSt, cSt, f0St, (nextZ, dpId) :: rest, hhb, hg, hc, hf0, hsw, c, hcmem, hkey => by
    unfold checkLinFoldSweepCerts at hsw
    by_cases hlt : Nat.blt nextZ curZ = true
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at hsw
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsw
      have hle : curZ ≤ nextZ := Nat.le_of_not_lt fun h => hlt (Nat.blt_eq.mpr h)
      have hhb' : (ordFoldBlock si fp).1 ≤ nextZ := Nat.le_trans hhb hle
      have hadd : curZ + (nextZ - curZ) = nextZ := Nat.add_sub_of_le hle
      have hsub : (nextZ - (ordFoldBlock si fp).1) = (curZ - (ordFoldBlock si fp).1) + (nextZ - curZ) := by
        have h1 := Nat.add_sub_of_le hhb
        have h2 := Nat.add_sub_of_le hhb'
        have h3 : (ordFoldBlock si fp).1 + ((curZ - (ordFoldBlock si fp).1) + (nextZ - curZ)) =
            (ordFoldBlock si fp).1 + (nextZ - (ordFoldBlock si fp).1) := by
          rw [← Nat.add_assoc, h1, hadd, h2]
        exact (Nat.add_left_cancel h3).symm
      have hjf : (ordFoldBlock si fp).1 + 1 + (curZ - (ordFoldBlock si fp).1) = curZ + 1 := by
        have h1 := Nat.add_sub_of_le hhb
        calc (ordFoldBlock si fp).1 + 1 + (curZ - (ordFoldBlock si fp).1)
            = (ordFoldBlock si fp).1 + (curZ - (ordFoldBlock si fp).1) + 1 := by
              rw [Nat.add_assoc, Nat.add_comm 1 _, ← Nat.add_assoc]
          _ = curZ + 1 := by rw [h1]
      have hg' : runGapDp18 (bins18For si) nextZ cap =
          runGapDp18.go (bins18For si) cap (nextZ - curZ) (curZ + 1) gSt := by
        calc runGapDp18 (bins18For si) nextZ cap
            = runGapDp18 (bins18For si) (curZ + (nextZ - curZ)) cap := by rw [hadd]
          _ = runGapDp18.go (bins18For si) cap (nextZ - curZ) (1 + curZ)
                (runGapDp18 (bins18For si) curZ cap) := by
              rw [runGapDp18_eq_go, runGapDp18_go_add, ← runGapDp18_eq_go]
          _ = runGapDp18.go (bins18For si) cap (nextZ - curZ) (curZ + 1) gSt := by
              rw [hg, Nat.add_comm 1 curZ]
      have hc' : runCountDp18 (bins18For si) nextZ cap =
          runCountDp18.go (bins18For si) (nextZ - curZ) (curZ + 1) cSt := by
        calc runCountDp18 (bins18For si) nextZ cap
            = runCountDp18 (bins18For si) (curZ + (nextZ - curZ)) cap := by rw [hadd]
          _ = runCountDp18.go (bins18For si) (nextZ - curZ) (1 + curZ)
                (runCountDp18 (bins18For si) curZ cap) := by
              rw [runCountDp18_eq_go, runCountDp18_go_add, ← runCountDp18_eq_go]
          _ = runCountDp18.go (bins18For si) (nextZ - curZ) (curZ + 1) cSt := by
              rw [hc, Nat.add_comm 1 curZ]
      have hf0' : runFoldedDp18 (bins18For si) (ordFoldBlock si fp).1 nextZ cap
          (headProf18 si fp false).2.1 (headProf18 si fp false).2.2 (-18) false =
          runFoldedDp18.go (bins18For si) false (nextZ - curZ) (curZ + 1) f0St.1 f0St.2 := by
        rw [runFoldedDp18_eq_go]
        simp only [hhb', ↓reduceIte, hsub]
        rw [runFoldedDp18_go_add, hjf]
        have hf0_u : runFoldedDp18.go (bins18For si) false (curZ - (ordFoldBlock si fp).1)
            ((ordFoldBlock si fp).1 + 1)
            ((seedFromHeadProfile (headProf18 si fp false).2.1 (-18) cap).1,
             (seedFromHeadProfile (headProf18 si fp false).2.2 (-18) cap).1)
            ((seedFromHeadProfile (headProf18 si fp false).2.1 (-18) cap).2,
             (seedFromHeadProfile (headProf18 si fp false).2.2 (-18) cap).2) = f0St := by
          simpa [runFoldedDp18_eq_go, hhb] using hf0
        rw [hf0_u]
      simp only [List.any_cons, Bool.or_eq_true] at hkey
      rcases hkey with hmatch | hrest
      · have hcell := List.all_eq_true.mp hsw.1.2 c hcmem
        simp only [hmatch, ↓reduceIte, Bool.and_eq_true] at hcell
        have hlm : c.lowerMode ≠ 2 := fun h2 => by
          have := hcell.1; rw [h2] at this; exact Bool.false_ne_true this
        exact ordCellCertOK_of_tables_linFold hfg hnp hlm hg' hc' ⟨by rw [hf0'], by rw [hf0']⟩ hsw.1.1 hcell.2
      · exact checkLinFoldSweepCerts_sound hfg hnp nextZ _ _ _ rest hhb' hg' hc' hf0' hsw.2 c hcmem hrest

end BuchstabSwitchingK2.FiniteSlabs
