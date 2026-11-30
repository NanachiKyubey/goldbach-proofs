import BuchstabSwitchingK2.FiniteSlabs.CoarseTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Checkpointed Shared-Trajectory DP Verifier & Multi-Resolution Cell Checker (`CoarseDpTypes.lean`)

Zero-Mathlib (`Init`-only) extension of `CoarseTypes` that:
1. Decouples the bin-Rosser DP trajectory (`runGapBins`, `runCntBins`) into shared per-grid
   checkpoints (`dpStep ∈ {4, 8, 16, 32}`) verified in small `k = 2`-bin `decide +kernel` steps
   (`O(1)` RAM, `< 2 GB` peak RSS) and chained via `runGapBins_add_eq` / `runCntBins_add_eq`.
2. Supports multi-resolution `(step, dpStep)` with `dpStep ∈ {step, 2 * step}` (`dpRatio ∈ {1, 2}`),
   so the 5 already-verified prime grids (`CoarseGrid{2,4,8,16,32}`) serve all 551 cells on
   `[3684, 57600]` with only 4 shared DP trajectories (`dpStep ∈ {4, 8, 16, 32}`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. Single-Pass Kernel-Fast DP Steps & Checkpointed Composition Lemmas -/

def zipAddGapAt (coeffHi : Int) : Nat → List Int → List Int → List Int
  | 0, rs, os => zipAddGap coeffHi rs os
  | _ + 1, [], _ => []
  | k + 1, r :: rs, os => r :: zipAddGapAt coeffHi k rs os

theorem zipAddGapAt_eq (coeffHi : Int) (k : Nat) (rs os : List Int) :
    zipAddGapAt coeffHi k rs os = rs.take k ++ zipAddGap coeffHi (rs.drop k) os := by
  induction k generalizing rs with
  | zero => simp [zipAddGapAt]
  | succ k ih =>
    cases rs with
    | nil => simp [zipAddGapAt, zipAddGap]
    | cons r rs => simp [zipAddGapAt, ih]

def addConstAt (c : Int) : Nat → Nat → List Int → List Int
  | 0, len, xs => addConstPrefix c len xs
  | _ + 1, _, [] => []
  | k + 1, len, x :: xs => x :: addConstAt c k len xs

theorem addConstAt_eq (c : Int) (first len : Nat) (xs : List Int) :
    addConstAt c first len xs = xs.take first ++ addConstPrefix c len (xs.drop first) := by
  induction first generalizing xs with
  | zero => simp [addConstAt]
  | succ k ih =>
    cases xs with
    | nil =>
      cases len <;> simp [addConstAt, addConstPrefix]
    | cons x xs => simp [addConstAt, ih]

def addConstRangeFast (first len : Nat) (c : Int) (xs : List Int) : List Int :=
  if len == 0 then xs else addConstAt c first len xs

theorem addConstRangeFast_eq (first len : Nat) (c : Int) (xs : List Int) :
    addConstRangeFast first len c xs = addConstRange first len c xs := by
  unfold addConstRangeFast addConstRange
  split
  · rfl
  · exact addConstAt_eq c first len xs

def updGapSideFast (size side r cost maxAcc : Nat) (coeffHi : Int) (row old : List Int) : List Int :=
  let row1 :=
    if !Nat.ble r maxAcc then row else
    let shift := r * cost
    let kStart := minCapCoarse side r cost
    if Nat.ble size kStart then row else
    zipAddGapAt coeffHi kStart row (old.drop (kStart - shift))
  if side == (r - 1) % 2 && Nat.ble r (maxAcc + 1) then
    let first := if r == 1 then 0 else minCapCoarse side (r - 1) cost
    let stop :=
      if r == maxAcc + 1 then size
      else
        let stop0 := (r + 2) * cost + 1
        if Nat.ble size stop0 then size else stop0
    if Nat.ble stop first then row1 else addConstRangeFast first (stop - first) coeffHi row1
  else row1

theorem updGapSideFast_eq (size side r cost maxAcc : Nat) (coeffHi : Int) (row old : List Int) :
    updGapSideFast size side r cost maxAcc coeffHi row old =
    updGapSide size side r cost maxAcc coeffHi row old := by
  unfold updGapSideFast updGapSide
  simp only [zipAddGapAt_eq, addConstRangeFast_eq]

def addGapBinListLoopFast (size cost ma0 : Nat) (orig0 orig1 : List Int) :
    Nat → List Int → List Int × List Int → List Int × List Int
  | _, [], cur => cur
  | r, coeffHi :: rest, (cur0, cur1) =>
    if coeffHi == 0 then addGapBinListLoopFast size cost ma0 orig0 orig1 (r + 1) rest (cur0, cur1) else
    let old0 := if r % 2 == 1 then orig1 else orig0
    let old1 := if r % 2 == 1 then orig0 else orig1
    let nxt0 := updGapSideFast size 0 r cost ma0 coeffHi cur0 old0
    let nxt1 := updGapSideFast size 1 r cost (ma0 + 1) coeffHi cur1 old1
    addGapBinListLoopFast size cost ma0 orig0 orig1 (r + 1) rest (nxt0, nxt1)

theorem addGapBinListLoopFast_eq (size cost ma0 : Nat) (orig0 orig1 : List Int)
    (r : Nat) (cs : List Int) (cur : List Int × List Int) :
    addGapBinListLoopFast size cost ma0 orig0 orig1 r cs cur =
    addGapBinListLoop size cost ma0 orig0 orig1 r cs cur := by
  induction cs generalizing r cur with
  | nil => rfl
  | cons coeffHi rest ih =>
    cases cur with
    | mk cur0 cur1 =>
      simp only [addGapBinListLoopFast, addGapBinListLoop, updGapSideFast_eq]
      split <;> exact ih _ _

def addGapBinListFast (size cost ma0 : Nat) (states : List Int × List Int)
    (coeffsTail : List Int) (survLo : Int) : List Int × List Int :=
  let (r0, r1) := addGapBinListLoopFast size cost ma0 states.1 states.2 1 coeffsTail states
  (r0.map (fun v => ceilDiv (v * SCALE) survLo),
   r1.map (fun v => ceilDiv (v * SCALE) survLo))

theorem addGapBinListFast_eq (size cost ma0 : Nat) (states : List Int × List Int)
    (coeffsTail : List Int) (survLo : Int) :
    addGapBinListFast size cost ma0 states coeffsTail survLo =
    addGapBinList size cost ma0 states coeffsTail survLo := by
  unfold addGapBinListFast addGapBinList
  rw [addGapBinListLoopFast_eq]

def zipAddCountAt (chSci : SciHi) : Nat → List SciHi → List SciHi → List SciHi
  | 0, rs, os => zipAddCountSci chSci rs os
  | _ + 1, [], _ => []
  | k + 1, r :: rs, os => r :: zipAddCountAt chSci k rs os

theorem zipAddCountAt_eq (chSci : SciHi) (k : Nat) (rs os : List SciHi) :
    zipAddCountAt chSci k rs os = rs.take k ++ zipAddCountSci chSci (rs.drop k) os := by
  induction k generalizing rs with
  | zero => simp [zipAddCountAt]
  | succ k ih =>
    cases rs with
    | nil => simp [zipAddCountAt, zipAddCountSci]
    | cons r rs => simp [zipAddCountAt, ih]

def updCountSideFast (size side r cost : Nat) (chSci : SciHi) (row old : List SciHi) : List SciHi :=
  let shift := r * cost
  let kStart := minCapCoarse side r cost
  if Nat.ble size kStart then row else
  zipAddCountAt chSci kStart row (old.drop (kStart - shift))

theorem updCountSideFast_eq (size side r cost : Nat) (chSci : SciHi) (row old : List SciHi) :
    updCountSideFast size side r cost chSci row old =
    updCountSide size side r cost chSci row old := by
  unfold updCountSideFast updCountSide
  simp only [zipAddCountAt_eq]

def addCountBinSciListFast (size cost ma0 : Nat) (states : List SciHi × List SciHi) (bx : CoarsePrimeBin) :
    List SciHi × List SciHi :=
  let ma1 := ma0 + 1
  let maxR0 := (size - 1) / cost
  let maxR := if Nat.ble ma1 maxR0 then ma1 else maxR0
  let rList := buildCountRList bx maxR
  rList.foldl (fun (cur0, cur1) (r, chSci) =>
    let old0 := if r % 2 == 1 then states.2 else states.1
    let old1 := if r % 2 == 1 then states.1 else states.2
    let nxt0 := if Nat.ble r ma0 then updCountSideFast size 0 r cost chSci cur0 old0 else cur0
    let nxt1 := updCountSideFast size 1 r cost chSci cur1 old1
    (nxt0, nxt1)) states

theorem addCountBinSciListFast_eq (size cost ma0 : Nat) (states : List SciHi × List SciHi) (bx : CoarsePrimeBin) :
    addCountBinSciListFast size cost ma0 states bx =
    addCountBinSciList size cost ma0 states bx := by
  unfold addCountBinSciListFast addCountBinSciList
  have hfn :
      (fun (x : List SciHi × List SciHi) (y : Nat × SciHi) =>
        match x, y with
        | (cur0, cur1), (r, chSci) =>
          let old0 := if r % 2 == 1 then states.2 else states.1
          let old1 := if r % 2 == 1 then states.1 else states.2
          let nxt0 := if Nat.ble r ma0 then updCountSideFast size 0 r cost chSci cur0 old0 else cur0
          let nxt1 := updCountSideFast size 1 r cost chSci cur1 old1
          (nxt0, nxt1)) =
      (fun (x : List SciHi × List SciHi) (y : Nat × SciHi) =>
        match x, y with
        | (cur0, cur1), (r, chSci) =>
          let old0 := if r % 2 == 1 then states.2 else states.1
          let old1 := if r % 2 == 1 then states.1 else states.2
          let nxt0 := if Nat.ble r ma0 then updCountSide size 0 r cost chSci cur0 old0 else cur0
          let nxt1 := updCountSide size 1 r cost chSci cur1 old1
          (nxt0, nxt1)) := by
    funext ⟨cur0, cur1⟩ ⟨r, chSci⟩
    simp only [updCountSideFast_eq]
  rw [hfn]

def initGapState (g : CoarsePrimeGrid) (sz : Nat) : Int × List Int × List Int :=
  (g.head.survLo, List.replicate sz (0 : Int), List.replicate sz (0 : Int))

def initCntState (sz : Nat) : List SciHi × List SciHi :=
  let oneS : SciHi := ⟨SCALE, -10⟩
  (List.replicate sz oneS, List.replicate sz oneS)

/-- Single bin step `(vol, gaps0, gaps1) → (vol', gaps0', gaps1')` for `addGapBinListFast`. -/
def stepGapBin (primes : List Nat) (g : CoarsePrimeGrid) (sz j : Nat)
    (st : Int × List Int × List Int) : Option (Int × List Int × List Int) :=
  match g.bins.get j with
  | none => none
  | some bx =>
    let ma0 := maxAcc0ForBin j
    let lim0 := (sz - 1) / j + 1
    let lim := if Nat.ble (ma0 + 2) lim0 then ma0 + 2 else lim0
    let el := elem10 primes bx lim
    some ((st.1 * bx.survivalLo) / SCALE, addGapBinListFast sz j ma0 st.2 (el.drop 1) bx.survivalLo)

/-- Iterated `n`-bin gap+volume trajectory step starting at bin `j`. -/
def runGapBins (primes : List Nat) (g : CoarsePrimeGrid) (sz : Nat) :
    Nat → Nat → Int × List Int × List Int → Option (Int × List Int × List Int)
  | 0, _, st => some st
  | rem + 1, j, st =>
    match stepGapBin primes g sz j st with
    | none => none
    | some st' => runGapBins primes g sz rem (j + 1) st'

/-- Single bin step `(cnt0, cnt1) → (cnt0', cnt1')` for `addCountBinSciListFast`. -/
def stepCntBin (g : CoarsePrimeGrid) (sz j : Nat)
    (st : List SciHi × List SciHi) : Option (List SciHi × List SciHi) :=
  match g.bins.get j with
  | none => none
  | some bx => some (addCountBinSciListFast sz j (maxAcc0ForBin j) st bx)

/-- Iterated `n`-bin support-count trajectory step starting at bin `j`. -/
def runCntBins (g : CoarsePrimeGrid) (sz : Nat) :
    Nat → Nat → List SciHi × List SciHi → Option (List SciHi × List SciHi)
  | 0, _, st => some st
  | rem + 1, j, st =>
    match stepCntBin g sz j st with
    | none => none
    | some st' => runCntBins g sz rem (j + 1) st'

theorem forall_le_zero {P : Nat → Prop} (h0 : P 0) : ∀ k ≤ 0, P k := by
  intro k hk
  have : k = 0 := Nat.eq_zero_of_le_zero hk
  exact this ▸ h0

theorem forall_le_succ {P : Nat → Prop} {n : Nat}
    (hprev : ∀ k ≤ n, P k) (hlast : P (n + 1)) : ∀ k ≤ n + 1, P k := by
  intro k hk
  cases Nat.eq_or_lt_of_le hk with
  | inl heq => exact heq ▸ hlast
  | inr hlt => exact hprev k (Nat.lt_succ_iff.mp hlt)

theorem runGapBins_add {primes : List Nat} {g : CoarsePrimeGrid} {sz n1 n2 j0 : Nat}
    {st0 st1 st2 : Int × List Int × List Int}
    (h1 : runGapBins primes g sz n1 j0 st0 = some st1)
    (h2 : runGapBins primes g sz n2 (j0 + n1) st1 = some st2) :
    runGapBins primes g sz (n1 + n2) j0 st0 = some st2 := by
  induction n1 generalizing j0 st0 with
  | zero =>
    simp only [runGapBins, Option.some.injEq] at h1
    subst h1
    simpa [Nat.zero_add, Nat.add_zero] using h2
  | succ k ih =>
    have hadd : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hadd]
    simp only [runGapBins] at h1 ⊢
    cases hs : stepGapBin primes g sz j0 st0 with
    | none => simp [hs] at h1
    | some stMid =>
      simp only [hs] at h1 ⊢
      exact ih h1 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2)

theorem runGapBins_add_eq {primes : List Nat} {g : CoarsePrimeGrid} {sz n1 n2 nTot j0 j1 : Nat}
    {st0 st1 st2 : Int × List Int × List Int}
    (hn : n1 + n2 = nTot) (hj : j0 + n1 = j1)
    (h1 : runGapBins primes g sz n1 j0 st0 = some st1)
    (h2 : runGapBins primes g sz n2 j1 st1 = some st2) :
    runGapBins primes g sz nTot j0 st0 = some st2 := by
  subst hn; subst hj; exact runGapBins_add h1 h2

theorem runCntBins_add {g : CoarsePrimeGrid} {sz n1 n2 j0 : Nat}
    {st0 st1 st2 : List SciHi × List SciHi}
    (h1 : runCntBins g sz n1 j0 st0 = some st1)
    (h2 : runCntBins g sz n2 (j0 + n1) st1 = some st2) :
    runCntBins g sz (n1 + n2) j0 st0 = some st2 := by
  induction n1 generalizing j0 st0 with
  | zero =>
    simp only [runCntBins, Option.some.injEq] at h1
    subst h1
    simpa [Nat.zero_add, Nat.add_zero] using h2
  | succ k ih =>
    have hadd : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hadd]
    simp only [runCntBins] at h1 ⊢
    cases hs : stepCntBin g sz j0 st0 with
    | none => simp [hs] at h1
    | some stMid =>
      simp only [hs] at h1 ⊢
      exact ih h1 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2)

theorem runCntBins_add_eq {g : CoarsePrimeGrid} {sz n1 n2 nTot j0 j1 : Nat}
    {st0 st1 st2 : List SciHi × List SciHi}
    (hn : n1 + n2 = nTot) (hj : j0 + n1 = j1)
    (h1 : runCntBins g sz n1 j0 st0 = some st1)
    (h2 : runCntBins g sz n2 j1 st1 = some st2) :
    runCntBins g sz nTot j0 st0 = some st2 := by
  subst hn; subst hj; exact runCntBins_add h1 h2

/-! ## 2. Braun Snapshot Tables & Verified DP Trajectory Bundle (`CoarseDpTrajBundle`) -/

inductive CoarseGapSnapTab : Type where
  | empty
  | node (st : Int × List Int × List Int) (evenSub oddSub : CoarseGapSnapTab)
  deriving DecidableEq, Repr, Inhabited

def CoarseGapSnapTab.get : CoarseGapSnapTab → Nat → Option (Int × List Int × List Int)
  | .empty, _ => none
  | .node s _ _, 0 => some s
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

inductive CoarseCntSnapTab : Type where
  | empty
  | node (st : List SciHi × List SciHi) (evenSub oddSub : CoarseCntSnapTab)
  deriving DecidableEq, Repr, Inhabited

def CoarseCntSnapTab.get : CoarseCntSnapTab → Nat → Option (List SciHi × List SciHi)
  | .empty, _ => none
  | .node s _ _, 0 => some s
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

/-- Snapshot table for one DP grid `dpStep`, indexed by `idx = m / 2` for even bin counts `m = 2 * idx`. -/
structure CoarseDpGridTraj where
  dpStep   : Nat
  sz       : Nat
  zMaxIdx  : Nat
  cMaxIdx  : Nat
  gapSnaps : CoarseGapSnapTab
  cntSnaps : CoarseCntSnapTab

/-- Proposition certifying that every stored even snapshot `2 * idx` in `traj` equals the exact
    `runGapBins` / `runCntBins` output starting from `initGapState` / `initCntState`. -/
def CoarseDpGridTrajValid (gs : CoarseSharedGrids) (traj : CoarseDpGridTraj) : Prop :=
  ∃ gDp : CoarsePrimeGrid,
    findCoarseGrid gs traj.dpStep = some gDp ∧
    (∀ idx ≤ traj.cMaxIdx, ∃ st,
      traj.gapSnaps.get idx = some st ∧
      runGapBins gs.primes2980 gDp traj.sz (2 * idx) 1 (initGapState gDp traj.sz) = some st) ∧
    (∀ idx ≤ traj.zMaxIdx, ∃ st,
      traj.cntSnaps.get idx = some st ∧
      runCntBins gDp traj.sz (2 * idx) 1 (initCntState traj.sz) = some st)

/-- Collection of all shared DP trajectories (`dpStep ∈ {4, 8, 16, 32}`). -/
def findDpTraj (trajs : List CoarseDpGridTraj) (dpStep : Nat) : Option CoarseDpGridTraj :=
  trajs.find? (fun t => t.dpStep == dpStep)

/-! ## 3. Multi-Resolution Cell Certificate & Zero-Recompute Verifier (`checkCoarseCellDP`) -/

/-- Combines the dyadic-octave head `hd` with a DP state `(gz0, gz1, cz0, cz1)` at DP bin `kDp`. -/
def headCombineUpGap (hd : OctaveHeadData) (gVal : Int) : Int :=
  hd.gapUpHi + gVal + ceilDiv (hd.gapUpHi * gVal) SCALE

def headCombineLoGap (hd : OctaveHeadData) (gu gl : Int) : Int :=
  ceilDiv (hd.gapLoHi * (SCALE + gu)) SCALE +
  ceilDiv (gl * (SCALE + hd.gapUpHi)) SCALE +
  ceilDiv (hd.gapUpHi * gu) SCALE

def headCombineUpCnt (hd : OctaveHeadData) (cu : SciHi) : SciHi :=
  hd.cntUpSci.mul cu

def headCombineLoCnt (hd : OctaveHeadData) (cu cl : SciHi) : SciHi :=
  (hd.cntLoSci.mul cu).add (hd.cntUpSci.mul cl)

/-- Multi-resolution coarse cell certificate (`dpStep ∈ {step, 2 * step}`).
    Reads DP rows directly from the pre-verified `CoarseDpGridTraj` snapshot tables! -/
structure CoarseCellCertDP where
  a              : Nat
  b              : Nat
  step           : Nat
  dpStep         : Nat
  zBin           : Nat
  yBin           : Nat
  ordCap         : Nat
  swCap          : Nat
  cutoff         : Nat
  lowerCapDp     : Nat
  lowerGapHi     : Int
  lowerCountSci  : SciHi
  unitSci        : SciHi
  swNormSci      : SciHi
  volumeLo       : Int
  tailHi         : Int
  endpointOrdHi  : Int
  firstWits      : WitRunTree
  squareWits     : WitRunTree
  volumeRatioHi  : Int
  sieveGapHi     : Int
  smoothedMassHi : Int
  m0             : SciHi × SciHi
  mHalf          : SciHi × SciHi
  m1             : SciHi × SciHi
  families       : List CoarseFamilyWitness
  swEndHi        : Int
  netMarginLo    : Int
  deriving DecidableEq, Repr

/-- Evaluates one fine prime bin `j` (`pPower ∈ {1, 2}`) using DP level `kDp` in `dpStep` units
    read directly from the verified `zDp` snapshot `(gz0, cz0)`. -/
def evalCoarseBinDP (gDp : CoarsePrimeGrid) (c : CoarseCellCertDP)
    (dpRatio maxKDp : Nat) (gz0 : List Int) (cz0 : List SciHi)
    (box : CoarsePrimeBin) (j pPower kDp : Nat) : Option Int :=
  let nSci := box.countSci
  if !nSci.isWF then none else
  let massHi := if pPower == 1 then box.massHi else box.squareMassHi
  if bltInt massHi 0 then none else
  let occupied := pPower * j
  if occupied > c.ordCap then none else
  let remDp := (c.ordCap - occupied) / dpRatio
  if kDp > remDp || kDp > maxKDp then none else
  let gVal := getListIntD gz0 kDp
  let cVal := getListSciD cz0 kDp
  let gapHi := headCombineUpGap gDp.head gVal
  let cntSci := headCombineUpCnt gDp.head cVal
  if bltInt gapHi 0 || !cntSci.isWF then none else
  let mTot := kDp * c.dpStep + occupied * c.step + gDp.head.thetaCap
  let coeffSci := SciHi.ofScaled12 (linearCoarseCoeffHi c.b mTot)
  match (c.unitSci.mul ((coeffSci.mul nSci).mul cntSci)).toScaleHi with
  | none => none
  | some fee => some (ceilDiv (massHi * (SCALE + gapHi)) SCALE + fee)

/-- Token format for `WitRunTree` in `CoarseCellCertDP`:
    `tok = ((kStart * 4 + delta) * 512 + runLen)` where:
    - `runLen = tok % 512` (`1 ≤ runLen ≤ 32`),
    - `delta = (tok / 512) % 4` (`0` = constant `kDp`, `1` = `kDp + 1`, `2` = `kDp - 1`, `3` = `kDp - 2`),
    - `kStart = tok / 2048`. -/
def evalCoarseRunLoopDP (g gDp : CoarsePrimeGrid) (c : CoarseCellCertDP)
    (dpRatio maxKDp : Nat) (gz0 : List Int) (cz0 : List SciHi) (pPower : Nat) :
    Nat → Nat → Nat → Nat → Int → Option (Nat × Int)
  | 0, j, _, _, acc => some (j, acc)
  | remLen + 1, j, kDp, delta, acc =>
    match g.bins.get j with
    | none => none
    | some box =>
      match evalCoarseBinDP gDp c dpRatio maxKDp gz0 cz0 box j pPower kDp with
      | none => none
      | some bHi =>
        let kNext :=
          if delta == 0 then kDp
          else if delta == 1 then kDp + 1
          else if delta == 2 then kDp - 1
          else kDp - 2
        evalCoarseRunLoopDP g gDp c dpRatio maxKDp gz0 cz0 pPower remLen (j + 1) kNext delta (acc + bHi)

def evalCoarseTokenListDP (g gDp : CoarsePrimeGrid) (c : CoarseCellCertDP)
    (dpRatio maxKDp : Nat) (gz0 : List Int) (cz0 : List SciHi) (pPower : Nat) :
    Nat → Int → List Nat → Option (Nat × Int)
  | j, acc, [] => some (j, acc)
  | j, acc, tok :: rest =>
    let runLen := tok % 512
    let rem := tok / 512
    let delta := rem % 4
    let kStart := rem / 4
    if runLen == 0 || runLen > 32 then none else
    match evalCoarseRunLoopDP g gDp c dpRatio maxKDp gz0 cz0 pPower runLen j kStart delta acc with
    | none => none
    | some (jNext, accNext) =>
      evalCoarseTokenListDP g gDp c dpRatio maxKDp gz0 cz0 pPower jNext accNext rest

def checkCoarseWitTreeDP (g gDp : CoarsePrimeGrid) (c : CoarseCellCertDP)
    (dpRatio maxKDp : Nat) (gz0 : List Int) (cz0 : List SciHi) (pPower : Nat) :
    Nat → WitRunTree → Option (Nat × Int)
  | j, .empty => some (j, 0)
  | j, .leaf toks => evalCoarseTokenListDP g gDp c dpRatio maxKDp gz0 cz0 pPower j 0 toks
  | j, .branch l r =>
    match checkCoarseWitTreeDP g gDp c dpRatio maxKDp gz0 cz0 pPower j l with
    | none => none
    | some (jMid, sumL) =>
      match checkCoarseWitTreeDP g gDp c dpRatio maxKDp gz0 cz0 pPower jMid r with
      | none => none
      | some (jEnd, sumR) => some (jEnd, sumL + sumR)

def foldCoarseFamiliesCheckedDP (gs : CoarseSharedGrids) (envTab : CoarseEnvTab) (c : CoarseCellCertDP) :
    List CoarseFamilyWitness → List CoarseWindowU → SciHi → Option SciHi
  | [], [], acc => some acc
  | f :: fRest, w :: wRest, acc =>
    if f.facDen != w.facDen then none else
    let qmS := SciHi.normPos (harmonicsHiU w.qLoU w.qHiU) (-10)
    let rmS := SciHi.normPos (harmonicsHiU w.rLoU w.rHiU) (-10)
    let qhProd := (qmS.mul (expSciHiRat (w.qHiU : Int) 100000)).divPosLo (2 * SCALE)
    let rhProd := (rmS.mul (expSciHiRat (w.rHiU : Int) 100000)).divPosLo (2 * SCALE)
    if !SciHi.checkSqrt qmS f.q0 || !SciHi.checkSqrt qhProd f.qh ||
       !SciHi.checkSqrt rmS f.r0 || !SciHi.checkSqrt rhProd f.rh then none else
    let facSci := SciHi.ofScaled12 (GridI.ofRatParts 1 f.facDen).hi
    let diag := f.q0.mul f.r0
    let mixed := (f.qh.mul f.r0).add (f.q0.mul f.rh)
    let off := f.qh.mul f.rh
    let cnt := ((diag.mul c.m0.1).add (mixed.mul c.mHalf.1)).add (off.mul c.m1.1)
    let lcnt := ((diag.mul c.m0.2).add (mixed.mul c.mHalf.2)).add (off.mul c.m1.2)
    match evalCoarseSingleEnv gs envTab c.b w.sLoU w.sHiU f.envIdx cnt lcnt with
    | none => none
    | some intSci => foldCoarseFamiliesCheckedDP gs envTab c fRest wRest (acc.add (facSci.mul intSci))
  | _, _, _ => none

/-- Full first-principles kernel verifier for one multi-resolution coarse cell `[c.a, c.b]`.
    Reads DP snapshots directly from the independently verified `trajs` tables! -/
def checkCoarseCellDP (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (envTab : CoarseEnvTab) (c : CoarseCellCertDP) : Bool :=
  if !(c.step == 2 || c.step == 4 || c.step == 8 || c.step == 16 || c.step == 32) then false else
  let dpRatio := if c.dpStep == c.step then 1 else if c.dpStep == 2 * c.step then 2 else 0
  if dpRatio == 0 then false else
  if !(Nat.ble 3684 c.a && Nat.ble (c.a + 1) c.b) then false else
  if !(Nat.ble 4 c.zBin && c.zBin % 4 == 0 && c.yBin % 4 == 0 && c.cutoff % 4 == 0) then false else
  if !(Nat.ble (c.zBin + 4) c.yBin && Nat.ble c.yBin c.ordCap) then false else
  if !(Nat.ble c.zBin c.cutoff && Nat.ble (c.cutoff * c.step + 1) (c.yBin * c.step)) then false else
  if !(Nat.ble (c.b + 1) ((c.zBin + 3 * c.yBin) * c.step)) then false else
  if !(Nat.ble 8 (c.zBin * c.step) && Nat.ble 8 (c.yBin * c.step)) then false else
  let zDp := c.zBin / dpRatio
  let cutDp := c.cutoff / dpRatio
  let swDp := c.swCap / dpRatio
  let ordDp := c.ordCap / dpRatio
  if !(zDp % 2 == 0 && cutDp % 2 == 0) then false else
  if !(Nat.ble zDp c.lowerCapDp && Nat.ble c.lowerCapDp ordDp && Nat.ble c.swCap c.ordCap) then false else
  let cutRaw := if Nat.ble ((c.swCap - 1) / 3) (c.swCap / 3) then (c.swCap - 1) / 3 else c.swCap / 3
  let cutAligned := (cutRaw / 4) * 4
  let expectedCut := if Nat.ble c.zBin cutAligned then cutAligned else c.zBin
  if c.cutoff != expectedCut then false else
  match findCoarseGrid gs c.step, findCoarseGrid gs c.dpStep, findDpTraj trajs c.dpStep with
  | some g, some gDp, some traj =>
    if !Nat.ble (5 * c.ordCap * c.step + 5 * gDp.head.thetaCap) (3 * c.a) then false else
    if !(Nat.ble (zDp / 2) traj.zMaxIdx && Nat.ble (cutDp / 2) traj.cMaxIdx) then false else
    if !(Nat.ble (c.lowerCapDp + 1) traj.sz && Nat.ble (swDp + 1) traj.sz) then false else
    match traj.gapSnaps.get (zDp / 2), traj.cntSnaps.get (zDp / 2), traj.gapSnaps.get (cutDp / 2) with
    | some (volZ, gz0, gz1), some (cz0, cz1), some (volCut, gCut0, _) =>
      if bleInt volZ 0 || bleInt volCut 0 then false else
      let maxKDp := traj.sz - 1
      let expLowGap := headCombineLoGap gDp.head (getListIntD gz0 c.lowerCapDp) (getListIntD gz1 c.lowerCapDp)
      let expLowCnt := headCombineLoCnt gDp.head (getListSciD cz0 c.lowerCapDp) (getListSciD cz1 c.lowerCapDp)
      let expSg := headCombineUpGap gDp.head (getListIntD gCut0 swDp)
      if c.volumeLo != volZ || c.lowerGapHi != expLowGap || c.lowerCountSci != expLowCnt ||
         c.sieveGapHi != expSg then false else
      let oneS : SciHi := ⟨SCALE, -10⟩
      let maxLogD := swDp * c.dpStep + gDp.head.thetaCap
      let maxLogS := SciHi.ofNat maxLogD
      let c0Exp := expSciHiRat (maxLogD : Int) 1
      let l0Exp := c0Exp.mul maxLogS
      let c1Exp := oneS.divPosLo volCut
      let l1Exp := c1Exp.mul maxLogS
      let chExp := c1Exp.mul (expSciHiRat (maxLogD : Int) 2)
      let lhExp := chExp.mul maxLogS
      if c.m0 != (c0Exp, l0Exp) || c.mHalf != (chExp, lhExp) || c.m1 != (c1Exp, l1Exp) then false else
      let expNegHalfA := expSciHiRat (-(c.a : Int)) 2
      let expUnit := ((SciHi.ofNat 2).mul expNegHalfA).divPosLo c.volumeLo
      let expSwNorm := ((SciHi.ofNat (2 * c.a)).mul expNegHalfA).divPosLo c.volumeLo
      let expTail := ceilDiv ((c.b : Int) * SCALE) (2 * c.volumeLo * (SCALE - 1)) + 1
      if c.unitSci != expUnit || c.swNormSci != expSwNorm || c.tailHi != expTail then false else
      match (((SciHi.ofNat (6 * c.a)).mul expNegHalfA).divPosLo c.volumeLo).toScaleHi,
            (((SciHi.ofNat (2 * c.b)).mul (expSciHiRat (((c.cutoff * c.step : Nat) : Int) - (c.a : Int)) 1)).divPosLo c.volumeLo).toScaleHi,
            computeVolumeRatioHi gDp c.b c.dpStep zDp cutDp with
      | some expEndOrd, some expSwEnd, some expVr =>
        if c.endpointOrdHi != expEndOrd || c.swEndHi != expSwEnd || c.volumeRatioHi != expVr then false else
        let wins := buildCoarseFamilyWindows c.b c.step c.zBin c.yBin
        let expSmMass := computeCoarseSmoothedMass gs g c.a c.b c.step c.zBin c.yBin c.cutoff wins
        if c.smoothedMassHi != expSmMass then false else
        let lCoeff := SciHi.ofScaled12 (linearCoarseCoeffHi c.b (c.lowerCapDp * c.dpStep + gDp.head.thetaCap))
        match (c.unitSci.mul (lCoeff.mul c.lowerCountSci)).toScaleHi with
        | none => false
        | some lowerCharge =>
          let lowerLo := SCALE - c.lowerGapHi - lowerCharge
          match checkCoarseWitTreeDP g gDp c dpRatio maxKDp gz0 cz0 1 (c.zBin + 1) c.firstWits with
          | none => false
          | some (jEnd1, firstSum) =>
            if jEnd1 != c.yBin + 1 then false else
            let subtractionHi := ceilDiv firstSum 2
            let sqCutoff := c.ordCap / 2
            if !Nat.ble c.zBin sqCutoff then false else
            match checkCoarseWitTreeDP g gDp c dpRatio maxKDp gz0 cz0 2 (c.zBin + 1) c.squareWits with
            | none => false
            | some (jEnd2, sqSum) =>
              if jEnd2 != sqCutoff + 1 then false else
              let ordinaryLo := lowerLo - subtractionHi - sqSum - (c.tailHi + c.endpointOrdHi)
              let pmHi := ceilDiv (c.volumeRatioHi * (SCALE + c.sieveGapHi)) SCALE
              if bltInt pmHi 0 then false else
              let mainHi := ceilDiv (c.smoothedMassHi * pmHi) SCALE
              match foldCoarseFamiliesCheckedDP gs envTab c c.families wins SciHi.zero with
              | none => false
              | some combSci =>
                match (c.swNormSci.mul combSci).toScaleHi with
                | none => false
                | some remHi =>
                  if bltInt remHi 0 then false else
                  let netLo := ordinaryLo - mainHi - remHi - c.swEndHi
                  (c.netMarginLo == netLo) && bltInt 0 netLo
      | _, _, _ => false
    | _, _, _ => false
  | _, _, _ => false

/-- Contiguous zero-gap cover checker over `CoarseCellCertDP` cells on `[left, right]`. -/
def checkCoarseListDP (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (envTab : CoarseEnvTab) (left right : Nat) (cells : List CoarseCellCertDP) : Bool :=
  match cells with
  | [] => false
  | c₀ :: rest =>
    (c₀.a == left) &&
    let rec loop (prev : CoarseCellCertDP) : List CoarseCellCertDP → Bool
      | [] =>
        checkCoarseCellDP gs trajs envTab prev && (prev.b == right)
      | nxt :: tail =>
        checkCoarseCellDP gs trajs envTab prev && (prev.b == nxt.a) && loop nxt tail
    loop c₀ rest

private theorem checkCoarseListDP_loop_append {gs : CoarseSharedGrids}
    {trajs : List CoarseDpGridTraj} {envTab : CoarseEnvTab} {mid right : Nat}
    (prev : CoarseCellCertDP) (tl : List CoarseCellCertDP)
    (c₂ : CoarseCellCertDP) (tl₂ : List CoarseCellCertDP)
    (h₁ : checkCoarseListDP.loop gs trajs envTab mid prev tl = true)
    (halign : c₂.a = mid)
    (h₂ : checkCoarseListDP.loop gs trajs envTab right c₂ tl₂ = true) :
    checkCoarseListDP.loop gs trajs envTab right prev (tl ++ c₂ :: tl₂) = true := by
  induction tl generalizing prev with
  | nil =>
    simp only [checkCoarseListDP.loop, List.nil_append, Bool.and_eq_true, beq_iff_eq] at h₁ ⊢
    exact ⟨⟨h₁.1, h₁.2.trans halign.symm⟩, h₂⟩
  | cons nxt rest ih =>
    simp only [checkCoarseListDP.loop, List.cons_append, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih nxt h₁.2⟩

theorem checkCoarseListDP_append {gs : CoarseSharedGrids}
    {trajs : List CoarseDpGridTraj} {envTab : CoarseEnvTab} {l m r : Nat}
    {cs₁ cs₂ : List CoarseCellCertDP}
    (h₁ : checkCoarseListDP gs trajs envTab l m cs₁ = true)
    (h₂ : checkCoarseListDP gs trajs envTab m r cs₂ = true) :
    checkCoarseListDP gs trajs envTab l r (cs₁ ++ cs₂) = true := by
  cases cs₁ with
  | nil => simp [checkCoarseListDP] at h₁
  | cons c₁ tl₁ =>
    cases cs₂ with
    | nil => simp [checkCoarseListDP] at h₂
    | cons c₂ tl₂ =>
      simp only [checkCoarseListDP, List.cons_append, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢
      exact ⟨h₁.1, checkCoarseListDP_loop_append c₁ tl₁ c₂ tl₂ h₁.2 h₂.1 h₂.2⟩

theorem checkCoarseListDP_singleton {gs : CoarseSharedGrids}
    {trajs : List CoarseDpGridTraj} {envTab : CoarseEnvTab} {l r : Nat} {c : CoarseCellCertDP}
    (ha : c.a = l) (hb : c.b = r) (hok : checkCoarseCellDP gs trajs envTab c = true) :
    checkCoarseListDP gs trajs envTab l r [c] = true := by
  simp [checkCoarseListDP, checkCoarseListDP.loop, ha, hb, hok]

/-- Self-contained chunk shard carrying its local spectral envelope table and cell list. -/
structure CoarseChunkBundleDP where
  left   : Nat
  right  : Nat
  envTab : CoarseEnvTab
  envs   : List CoarseEnvEntry
  cells  : List CoarseCellCertDP

def CoarseEnvTab.size : CoarseEnvTab → Nat
  | .empty => 0
  | .node _ ev od => 1 + ev.size + od.size

def checkCoarseChunkDP (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (ch : CoarseChunkBundleDP) : Bool :=
  (ch.envTab.size == ch.envs.length) &&
  checkCoarseEnvList gs ch.envTab 0 ch.envs &&
  checkCoarseListDP gs trajs ch.envTab ch.left ch.right ch.cells

def checkCoarseChunkCoverDP (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (left right : Nat) : List CoarseChunkBundleDP → Bool
  | [] => false
  | ch₀ :: rest =>
    (ch₀.left == left) &&
    let rec loop (prev : CoarseChunkBundleDP) : List CoarseChunkBundleDP → Bool
      | [] => checkCoarseChunkDP gs trajs prev && (prev.right == right)
      | nxt :: tail =>
        checkCoarseChunkDP gs trajs prev && (prev.right == nxt.left) && loop nxt tail
    loop ch₀ rest

end BuchstabSwitchingK2.FiniteSlabs
