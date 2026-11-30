import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128All
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwBinData
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMissPrimesData


set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Init Per-Cell / Per-Group / Per-Family Switched Certificate Checker (`SwCellCheckCore.lean`)

Provides the single unified decidable verifier `checkCellSlice` checked across all 1,551 cells
(2,565 switch groups, 6,092 family pairs) of `Chunk01..Chunk18`:
- `kernelMoments_ok`: global `checkKernelMomentsCert sharedGridsExt = true`
- `checkCellBasic`: stepInv, `[a, b]`, `[z, y]`, `volumeLo`, `computeVolLo28`, `checkSwNormCert28`
- `checkMissConsec`: deterministic trial-division completeness of `missPrimes`
- `checkFamPair`: exact `QrCertSpec` + `envLookupBMax` window geometry, `.double` `middleRampMass18`,
  and `.hybrid` 7-window check (`sharp = true, exHi = 0`)
- `checkCellTiling`: continuous `q`-tiling of `[z, min(y, b - 2y)]` + `zeroMed` coverage
- `checkGroupFull` + `checkCellFull` + `checkCellSlice`: combines all basic, geometric, VR,
  end-fee, and exact-integer `SwTripleMassCore` `smoothedMassHi` checks!
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

def maxSwBinOf : Nat → Nat
  | 16 => 282
  | 8  => 600
  | 4  => 455
  | 2  => 587
  | 1  => 1199
  | _  => 0

def ratEq (x y : RatQ) : Bool :=
  x.num * (y.den : Int) == y.num * (x.den : Int)

def spEq (a b : QrCertSpec) : Bool :=
  ratEq a.qLo b.qLo && ratEq a.qHi b.qHi && ratEq a.rLo b.rLo && ratEq a.rHi b.rHi &&
  ratEq a.midRamp b.midRamp && ratEq a.trans b.trans

def winEq (w1 w2 : EnvWin) : Bool :=
  ratEq w1.2.1 w2.2.1 && ratEq w1.2.2.1 w2.2.2.1 &&
  ratEq w1.2.2.2.1 w2.2.2.2.1 && ratEq w1.2.2.2.2 w2.2.2.2.2

def unpack7 (p0 : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let s0 := p0 % 4096; let p1 := p0 / 4096
  let sQ := p1 % 4096; let p2 := p1 / 4096
  let sH := p2 % 4096; let p3 := p2 / 4096
  let rD0 := p3 % 4096; let p4 := p3 / 4096
  let sD0 := p4 % 4096; let p5 := p4 / 4096
  let rDQ := p5 % 4096; let sDQ := p5 / 4096
  (s0, sQ, sH, rD0, sD0, rDQ, sDQ)

def checkNoPrimeInRange (lo hi : Nat) (allow : List Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | f + 1, n =>
      if hi ≤ n then true
      else if isSmallPrime n && !allow.contains n then false
      else go f (n + 1)
  if hi ≤ lo then true else go (hi - lo) lo

def checkMissConsec (zBin stepInv : Nat) (mp : List Nat) : Bool :=
  match mp.reverse with
  | [] => true
  | last :: revInit =>
    let lo := expFloorNatLo zBin stepInv + 1
    checkNoPrimeInRange lo last revInit.reverse

/-- Pure-Init `middleRampMass18` for `.double` family extra middle-ramp mass. -/
def dblMiddleRampMass18 (k : Nat) (c : FiniteCellCert) (fd qi rIdx sIdx : Nat) : Int :=
  match (qrTreeOfChunk k).get qi, envLookupBMax k rIdx, envLookupBMax k sIdx with
  | some (sp, _), some (wR, _, _), some (wS, _, _) =>
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
    let top := bQ.add expansion
    let firstLong := wS.2.1.sub wS.2.2.2.1
    let st1 := harmonicsHi22 (wR.2.1.sub wR.2.2.2.1) wR.2.1
    let st2 :=
      if !sp.trans.isPos && RatQ.lt wR.2.2.1 ((top.sub sp.qLo).sub firstLong) then
        harmonicsHi22 wR.2.2.1 (wR.2.2.1.add wR.2.2.2.2)
      else 0
    let qm22 := harmonicsHi22 sp.qLo sp.qHi
    let raw22 := ceilDiv (mulHi22 qm22 (st1 + st2)) (fd : Int)
    let moment22 : Int := match c.mode with
      | .quad => 6 * betaMomentUpper18 firstLong bQ 0 * 10000
      | .linear => 2 * primeMomentCeiling22 firstLong
    let b22 := ceilDiv (bQ.num * SW22) (bQ.den : Int)
    let zrec22 := expNegHi22 zQ.num.toNat zQ.den
    let removal22 :=
      if bleInt SW22 (2 * zrec22) then SW22 * 10
      else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
    let exp2_22 := ceilDiv (expPosHi28 (2 * expansion.num.toNat) expansion.den) 1000000
    let res22 := mulHi22 (mulHi22 (mulHi22 (mulHi22 raw22 b22) moment22) removal22) exp2_22
    ceilDiv res22 10000
  | _, _, _ => SW18 * 100

def checkWinPos (w : EnvWin) : Bool :=
  RatQ.lt ⟨0, 1⟩ (w.2.1.sub w.2.2.2.1) &&
  RatQ.le w.2.1 w.2.2.1 &&
  w.2.2.2.1.isPos && w.2.2.2.2.isPos

def checkHybridBranchGeom (k : Nat) (bQ : RatQ) (sp : QrCertSpec) (wS : EnvWin) (br : HybridBranch) : Bool :=
  let (s0, sQ, sH, rD0, sD0, rDQ, sDQ) := unpack7 br.idxPack
  let rRightW := if sp.trans.isPos then sp.trans else sp.midRamp
  match envLookupBMax k s0, envLookupBMax k sQ, envLookupBMax k sH,
        envLookupBMax k rD0, envLookupBMax k sD0, envLookupBMax k rDQ, envLookupBMax k sDQ with
  | some (ws0, _, _), some (wsQ, _, _), some (wsH, _, _),
    some (wr0, _, _), some (wsD0, _, _), some (wrQ, _, _), some (wsDQ, _, _) =>
    RatQ.le bQ ws0.1 && RatQ.le bQ wsQ.1 && RatQ.le bQ wsH.1 &&
    RatQ.le bQ wr0.1 && RatQ.le bQ wsD0.1 && RatQ.le bQ wrQ.1 && RatQ.le bQ wsDQ.1 &&
    winEq ws0 wS && winEq wsQ wS && winEq wsH wS && winEq wsD0 wS && winEq wsDQ wS &&
    ratEq wr0.2.1 sp.rLo && ratEq wr0.2.2.1 sp.rHi &&
    ratEq wr0.2.2.2.1 sp.midRamp && ratEq wr0.2.2.2.2 rRightW &&
    winEq wr0 wrQ && checkWinPos wr0
  | _, _, _, _, _, _, _ => false

def checkFamVariant (k : Nat) (c : FiniteCellCert) (g : SwitchGroupCert)
    (sp : QrCertSpec) (wS : EnvWin) (fw : FamilyWitness) : Bool :=
  let bQ : RatQ := ⟨c.bNum, c.bDen⟩
  match fw with
  | .single _ _ _ => true
  | .double fd qi rI sI exHi =>
    match envLookupBMax k rI with
    | some (wR, _, _) =>
      let okR :=
        RatQ.le bQ wR.1 && checkWinPos wR &&
        ratEq wR.2.1 sp.rLo && ratEq wR.2.2.1 sp.rHi &&
        ratEq wR.2.2.2.1 sp.midRamp &&
        (if sp.trans.isPos then ratEq wR.2.2.2.2 sp.trans else RatQ.le wR.2.2.2.2 sp.midRamp)
      let m18raw := dblMiddleRampMass18 k c fd qi rI sI
      let pm18 := mulHi18 (g.volumeRatioHi * SW18_TO_10) (SW18 + g.sieveGapHi * SW18_TO_10)
      let m18 := mulHi18 m18raw pm18
      okR && bleInt 0 exHi && SwSci18.le18ScaleHi m18 exHi
    | none => false
  | .hybrid _ sharp _ br0 br1 exHi =>
    sharp && exHi == 0 &&
    checkHybridBranchGeom k bQ sp wS br0 &&
    checkHybridBranchGeom k bQ sp wS br1

def checkFamPair (k : Nat) (c : FiniteCellCert) (g : SwitchGroupCert)
    (f0 f1 : FamilyWitness) : Bool :=
  let bQ : RatQ := ⟨c.bNum, c.bDen⟩
  let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
  let top := bQ.add expansion
  match (qrTreeOfChunk k).get (fwQrIdx f0), (qrTreeOfChunk k).get (fwQrIdx f1) with
  | some (sp, _), some (sp1, _) =>
    if !spEq sp sp1 then false
    else
      let isZero := ratEq sp.qLo yQ
      let expFd0 := if isZero then 6 else 4
      if fwFacDen f0 != expFd0 || fwFacDen f1 != 2 then false
      else
        let tCut := (top.sub sp.qLo).div (RatQ.ofNat 2)
        let s0 := fwSWinIdx f0; let s1 := fwSWinIdx f1
        match envLookupBMax k s0, envLookupBMax k s1 with
        | some (w0, _, _), some (w1, _, _) =>
          let okB := RatQ.le bQ w0.1 && RatQ.le bQ w1.1
          let ok0 := ratEq w0.2.1 sp.rLo && ratEq w0.2.2.1 sp.rHi &&
                     RatQ.le w0.2.2.2.1 sp.midRamp &&
                     (if sp.trans.isPos then ratEq w0.2.2.2.2 sp.trans else RatQ.le w0.2.2.2.2 sp.midRamp)
          let okT := ratEq sp.rLo yQ && RatQ.le tCut sp.rHi &&
                     (if isZero then RatQ.le (top.div (RatQ.ofNat 3)) sp.qHi && ratEq sp.qHi sp.rHi
                      else RatQ.le zQ sp.qLo && RatQ.le sp.qLo sp.qHi && RatQ.le sp.qHi yQ)
          let ok1a :=
            if sp.trans.isPos then
              ratEq (w1.2.1.sub w1.2.2.2.1) sp.rHi && ratEq w1.2.2.2.1 sp.trans
            else
              ratEq w1.2.1 sp.rHi && RatQ.le w1.2.2.2.1 sp.midRamp
          let ok1b := RatQ.le ((top.sub sp.qLo).sub sp.rLo) w1.2.2.1
          let okPos := checkWinPos w0 && checkWinPos w1
          okB && ok0 && okT && ok1a && ok1b && okPos &&
          checkFamVariant k c g sp w0 f0 &&
          checkFamVariant k c g sp w1 f1
        | _, _ => false
  | _, _ => false

/-- Extract `(hasOne, qLo, qHi, incZero, contiguousOk)` from a group's family pairs. -/
def groupQSpan (k : Nat) (yQ : RatQ) (g : SwitchGroupCert) : Bool × RatQ × RatQ × Bool × Bool :=
  let ps := pairsOfFW g.families
  let rec go (l : List (FamilyWitness × FamilyWitness))
      (hasOne : Bool) (lo hi : RatQ) (incZ ok : Bool) : Bool × RatQ × RatQ × Bool × Bool :=
    match l with
    | [] => (hasOne, lo, hi, incZ, ok)
    | (f0, _) :: rest =>
      match (qrTreeOfChunk k).get (fwQrIdx f0) with
      | none => (hasOne, lo, hi, incZ, false)
      | some (sp, _) =>
        if ratEq sp.qLo yQ then
          go rest hasOne lo hi true ok
        else if !hasOne then
          go rest true sp.qLo sp.qHi incZ ok
        else
          let ok' := ok && RatQ.le sp.qLo hi
          let hi' := if RatQ.le hi sp.qHi then sp.qHi else hi
          go rest true lo hi' incZ ok'
  go ps false ⟨0, 1⟩ ⟨0, 1⟩ false true

def checkCellTiling (k : Nat) (c : FiniteCellCert) : Bool :=
  let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let bQ : RatQ := ⟨c.bNum, c.bDen⟩
  let maxQ := RatQ.min yQ (bQ.sub ((RatQ.ofNat 2).mul yQ))
  let rec go (gs : List SwitchGroupCert) (prevQ : RatQ) (hasZero ok : Bool) : Bool :=
    match gs with
    | [] => ok && RatQ.le maxQ prevQ && (hasZero || !RatQ.lt ((RatQ.ofNat 3).mul yQ) bQ)
    | g :: rest =>
      let (hasOne, qLo, qHi, incZ, spanOk) := groupQSpan k yQ g
      let hasZ' := hasZero || incZ
      if !hasOne then
        go rest prevQ hasZ' (ok && spanOk)
      else
        let ok' := ok && spanOk && RatQ.le qLo prevQ
        let prevQ' := if RatQ.le prevQ qHi then qHi else prevQ
        go rest prevQ' hasZ' ok'
  go c.switchGroups zQ false true

def checkCellBasic (c : FiniteCellCert) : Bool :=
  let maxB := maxSwBinOf c.stepInv
  if maxB == 0 || c.aDen == 0 || c.bDen == 0 then false
  else
    let okBounds :=
      4283 * c.aDen ≤ 100 * c.aNum &&
      c.aNum * c.bDen ≤ c.bNum * c.aDen &&
      16 * c.bNum ≤ c.bDen * 2 ^ 64 &&
      16 * c.zBin ≤ c.stepInv * 2 ^ 64 &&
      4 * c.stepInv ≤ c.zBin &&
      c.zBin ≤ c.yBin &&
      8 * c.stepInv ≤ c.yBin &&
      c.zBin ≤ maxB &&
      c.primeLogSteps ≤ 4
    let v28 := computeVolLo28 (swBinOf c.stepInv) c.zBin
    okBounds && bltInt 0 v28 && bltInt 0 c.volumeLo &&
    bleInt (c.volumeLo * SW18) v28 &&
    checkSwNormCert28 c v28

def checkGroupFull (k fsiQ : Nat) (c : FiniteCellCert) (profs : List (RatQ × ProfOut))
    (g : SwitchGroupCert) (mpId : Nat) : Bool :=
  let maxB := maxSwBinOf c.stepInv
  let cut := (g.cap - 1) / 3
  let okG :=
    1 ≤ g.cap && c.zBin ≤ cut && cut < c.yBin && 3 * cut < g.cap &&
    16 * cut ≤ c.stepInv * 2 ^ 64 && cut ≤ maxB &&
    bleInt 0 g.sieveGapHi && bleInt 0 g.smoothedMassHi &&
    bleInt 0 g.volumeRatioHi && bleInt 0 g.endHi &&
    g.families.length % 2 == 0
  if !okG then false
  else
    let mp := missPrimesById mpId
    if !checkEndFeeCert c g ||
       !checkVolumeRatioCert28 c (swBinOf c.stepInv) g mp ||
       !checkMissConsec c.zBin c.stepInv mp then false
    else
      let ps := pairsOfFW g.families
      if !ps.all (fun pr => checkFamPair k c g pr.1 pr.2) then false
      else
        let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
        let (hasOne, qLo, qHi, incZ, spanOk) := groupQSpan k yQ g
        if !spanOk then false
        else
          let yf := (c.yBin * fsiQ) / c.stepInv
          let (fq, lq) :=
            if !hasOne then (0, 0)
            else ((qLo.num.toNat * fsiQ) / qLo.den,
                  min yf ((qHi.num.toNat * fsiQ + qHi.den - 1) / qHi.den))
          let cutF := (cut * fsiQ) / c.stepInv
          let (okC, ctr18) := groupCentreFromProfs c profs fsiQ fq lq cutF incZ
          let sm18 := groupSmoothedMass18 k c g ctr18
          okC && SwSci18.le18ScaleHi sm18 g.smoothedMassHi

def checkCellFull (inv128 : Nat → Int) (rt : RTable) (k fsiQ : Nat)
    (c : FiniteCellCert) (gMpIds : List Nat) : Bool :=
  if !checkCellBasic c || !checkCellTiling k c ||
     fsiQ % c.stepInv != 0 || rt.fsiR % c.stepInv != 0 then false
  else
    let profs := evalCellProfs inv128 rt c fsiQ
    let rec goGroups : List SwitchGroupCert → List Nat → Bool
      | [], _ => true
      | g :: gs, m :: ms => checkGroupFull k fsiQ c profs g m && goGroups gs ms
      | g :: gs, [] => checkGroupFull k fsiQ c profs g 0 && goGroups gs []
    goGroups c.switchGroups gMpIds

/-- Compute tight `[kStart, kEnd]` for a small slice of cells and verify every cell in the slice! -/
def checkCellSlice (inv128 : Nat → Int) (k fsiQ fsiR : Nat)
    (cs : List FiniteCellCert) (mpIds : List (List Nat)) : Bool :=
  let (minY, maxR) := cs.foldl (fun (my, mr) c =>
    let yr := (c.yBin * fsiR) / c.stepInv
    let kr := ((c.bNum * c.stepInv - c.zBin * c.bDen + c.stepInv) * fsiR) / (2 * c.bDen * c.stepInv) + 8
    (min my yr, max mr kr)) (1000000000, 0)
  let kStart := max 2 (minY - 2)
  let kEnd := maxR + 4
  if !(8 * fsiR + 1 ≤ kStart) then false
  else
  let hasQ := cs.any (fun c => c.mode == .quad)
  let hasL := cs.any (fun c => c.mode == .linear)
  let rtQ := if hasQ then buildRTable inv128 fsiR kStart kEnd false else buildRTable inv128 1 2 2 false
  let rtL := if hasL then buildRTable inv128 fsiR kStart kEnd true  else buildRTable inv128 1 2 2 true
  let rec go : List FiniteCellCert → List (List Nat) → Bool
    | [], _ => true
    | c :: rest, m :: ms =>
      let rt := if c.mode == .linear then rtL else rtQ
      checkCellFull inv128 rt k fsiQ c m && go rest ms
    | c :: rest, [] =>
      let rt := if c.mode == .linear then rtL else rtQ
      checkCellFull inv128 rt k fsiQ c [] && go rest []
  go cs mpIds

private theorem checkCellSlice_go_mem {inv128 : Nat → Int} {k fsiQ : Nat}
    {rtQ rtL : RTable} :
    ∀ (cs : List FiniteCellCert) (mpIds : List (List Nat)),
      checkCellSlice.go inv128 k fsiQ rtQ rtL cs mpIds = true →
      ∀ c ∈ cs, ∃ gMpIds : List Nat,
        checkCellFull inv128 (if c.mode == .linear then rtL else rtQ) k fsiQ c gMpIds = true
  | [], _, _, _, hc => nomatch hc
  | c :: rest, [], h, c', hc' => by
    simp only [checkCellSlice.go, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact ⟨[], h.1⟩
    · exact checkCellSlice_go_mem rest [] h.2 c' hm
  | c :: rest, m :: ms, h, c', hc' => by
    simp only [checkCellSlice.go, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact ⟨m, h.1⟩
    · exact checkCellSlice_go_mem rest ms h.2 c' hm

/-- Extract `checkCellFull` with an explicit `buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)`
    and `8 * fsiR + 1 ≤ kStart` for every cell `c` in a verified slice! -/
theorem checkCellSlice_mem {inv128 : Nat → Int} {k fsiQ fsiR : Nat}
    {cs : List FiniteCellCert} {mpIds : List (List Nat)}
    (h : checkCellSlice inv128 k fsiQ fsiR cs mpIds = true) :
    ∀ c ∈ cs, ∃ kStart kEnd : Nat, ∃ gMpIds : List Nat,
      8 * fsiR + 1 ≤ kStart ∧
      checkCellFull inv128 (buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)) k fsiQ c gMpIds = true := by
  unfold checkCellSlice at h
  dsimp only at h
  let p := cs.foldl (fun (my, mr) c =>
    let yr := (c.yBin * fsiR) / c.stepInv
    let kr := ((c.bNum * c.stepInv - c.zBin * c.bDen + c.stepInv) * fsiR) / (2 * c.bDen * c.stepInv) + 8
    (min my yr, max mr kr)) (1000000000, 0)
  have hk : 8 * fsiR + 1 ≤ max 2 (p.1 - 2) := by
    by_cases hlt : 8 * fsiR + 1 ≤ max 2 (p.1 - 2)
    · exact hlt
    · simp only [p, hlt, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
  have hgo : checkCellSlice.go inv128 k fsiQ
      (if cs.any (fun c => c.mode == .quad) = true then buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) false else buildRTable inv128 1 2 2 false)
      (if cs.any (fun c => c.mode == .linear) = true then buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) true else buildRTable inv128 1 2 2 true)
      cs mpIds = true := by
    simpa only [p, hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h
  intro c hc
  obtain ⟨gMpIds, hfull⟩ := checkCellSlice_go_mem cs mpIds hgo c hc
  refine ⟨max 2 (p.1 - 2), p.2 + 4, gMpIds, hk, ?_⟩
  cases hmode : c.mode with
  | quad =>
    have hQ : cs.any (fun x => x.mode == .quad) = true :=
      List.any_eq_true.mpr ⟨c, hc, by simp [hmode]⟩
    have hql : (WeightMode.quad == WeightMode.linear) = false := rfl
    simpa [hmode, hQ, hql] using hfull
  | linear =>
    have hL : cs.any (fun x => x.mode == .linear) = true :=
      List.any_eq_true.mpr ⟨c, hc, by simp [hmode]⟩
    have hll : (WeightMode.linear == WeightMode.linear) = true := rfl
    simpa [hmode, hL, hll] using hfull

/-- Generic list-slice coverage lemma for assembling per-shard slice proofs into `∀ c ∈ cs`. -/
theorem list_mem_of_drop_take {α : Type} {l : List α} {P : α → Prop}
    (n : Nat) (h1 : ∀ x ∈ l.take n, P x) (h2 : ∀ x ∈ l.drop n, P x) :
    ∀ x ∈ l, P x := by
  intro x hx
  rw [← List.take_append_drop n l] at hx
  rcases List.mem_append.mp hx with h | h
  · exact h1 x h
  · exact h2 x h

/-- Helper: `c ∈ l.drop a` and `a + b` splits cleanly into `(l.drop a).take b` and `l.drop (a + b)`. -/
theorem list_drop_mem_split {α : Type} {l : List α} {P : α → Prop} (a b : Nat)
    (h1 : ∀ x ∈ (l.drop a).take b, P x) (h2 : ∀ x ∈ l.drop (a + b), P x) :
    ∀ x ∈ l.drop a, P x := by
  refine list_mem_of_drop_take b h1 ?_
  rwa [List.drop_drop]


/-- Stitch adjacent slices `(l.drop a).take b` and `(l.drop (a + b)).take c` into `(l.drop a).take (b + c)`. -/
theorem list_take_mem_split {α : Type} {l : List α} {P : α → Prop} (a b c : Nat)
    (h1 : ∀ x ∈ (l.drop a).take b, P x)
    (h2 : ∀ x ∈ (l.drop (a + b)).take c, P x) :
    ∀ x ∈ (l.drop a).take (b + c), P x := by
  intro x hx
  have hsplit : (l.drop a).take (b + c) = (l.drop a).take b ++ (l.drop (a + b)).take c := by
    rw [List.take_add, List.drop_drop]
  rw [hsplit] at hx
  rcases List.mem_append.mp hx with h | h
  · exact h1 x h
  · exact h2 x h

/-- Unified per-cell verified predicate allowing each cell/slice to use its coarsest passing `(fsiQ, fsiR)`. -/
def CellCheckValid (inv128 : Nat → Int) (k : Nat) (c : FiniteCellCert) : Prop :=
  ∃ fsiQ fsiR kStart kEnd : Nat, ∃ gMpIds : List Nat,
    0 < fsiQ ∧ 0 < fsiR ∧ fsiQ ∣ 128 ∧ fsiR ∣ 128 ∧
    c.stepInv ∣ fsiQ ∧ c.stepInv ∣ fsiR ∧
    8 * fsiR + 1 ≤ kStart ∧
    checkCellFull inv128 (buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)) k fsiQ c gMpIds = true

/-- Lift any verified `checkCellSlice` with `0 < fsiQ, fsiR` dividing `128` into `CellCheckValid`. -/
theorem checkCellSlice_mem_valid {inv128 : Nat → Int} {k fsiQ fsiR : Nat}
    {cs : List FiniteCellCert} {mpIds : List (List Nat)}
    (hq : 0 < fsiQ) (hr : 0 < fsiR) (hq128 : fsiQ ∣ 128) (hr128 : fsiR ∣ 128)
    (h : checkCellSlice inv128 k fsiQ fsiR cs mpIds = true) :
    ∀ c ∈ cs, CellCheckValid inv128 k c := by
  intro c hc
  obtain ⟨kStart, kEnd, gMpIds, hk, hfull⟩ := checkCellSlice_mem h c hc
  have hdivQ : c.stepInv ∣ fsiQ := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases hmod : fsiQ % c.stepInv = 0
    · exact hmod
    · have h1 : (fsiQ % c.stepInv != 0) = true := by simp [bne, hmod]
      simp [checkCellFull, h1] at hfull
  have hdivR : c.stepInv ∣ fsiR := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases hmod : fsiR % c.stepInv = 0
    · exact hmod
    · have hrf : (buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)).fsiR = fsiR := rfl
      have h1 : ((buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)).fsiR % c.stepInv != 0) = true := by
        simp [hrf, bne, hmod]
      simp [checkCellFull, h1] at hfull
  exact ⟨fsiQ, fsiR, kStart, kEnd, gMpIds, hq, hr, hq128, hr128, hdivQ, hdivR, hk, hfull⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
