import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck
import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Init SWAR Checker Core for Folded Head Profiles (`HeadProfSwarCore.lean`)

Zero-Mathlib (`Init` + `OrdinaryCertCheck` + `PrimeBins18Data` only) GMP-SWAR
evaluator and slice checker for the 6 precomputed `10^(-18)`-scaled head-profile
tables in `PrimeBins18Data.headProf18` (`(16,47)`, `(8,47)`, `(8,19)` × `prim ∈ {false, true}`).

All mathematical soundness theorems linking `checkSlice = true` to
`OrdinaryCertCheck.evalHeadProfileAt` and `OrdinaryCertAudit.HeadProfValid`
are proved in `HeadProfSwarSound.lean`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar

/-- Bits per SWAR lane (`2^152 > 16384 * 2^62 * 652 * denom47`, zero inter-lane carry). -/
def B : Nat := 152

/-- Single-lane bitmask `2^B - 1`. -/
def LANE_MASK : Nat := (1 <<< B) - 1

/-- Per-lane signed bias `2^62` (`> ∏_{p ∈ {3..47}} p ≈ 3.07e17`). -/
def HALF_BIAS : Nat := 1 <<< 62

/-- Sign bit position inside a biased lane (`HALF_BIAS = 1 <<< SIGN_BIT`). -/
def SIGN_BIT : Nat := 62

/-- Replicate lane value `c` across `N` consecutive `B`-bit lanes. -/
def repLane (N c : Nat) : Nat :=
  c * (((1 <<< (N * B)) - 1) / LANE_MASK)

/-- Bitmask selecting all lanes `m < 2^d` with bit `i` set (`m.testBit i = true`). -/
def hiMask (d i : Nat) : Nat :=
  let blockBits := (1 <<< i) * B
  let pairBits := 2 * blockBits
  let oneBlock := ((1 <<< blockBits) - 1) <<< blockBits
  let nPairs := 1 <<< (d - 1 - i)
  oneBlock * (((1 <<< (nPairs * pairBits)) - 1) / ((1 <<< pairBits) - 1))

/-- Recursive helper building the `d` `(hiMask, shiftBits)` passes for `sosWithMasks`. -/
def mkHiMasksGo (d : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | rem + 1, i => (hiMask d i, (1 <<< i) * B) :: mkHiMasksGo d rem (i + 1)

/-- Build the `d` sum-over-supersets pass masks for `N = 2^d` lanes. -/
def mkHiMasks (d : Nat) : List (Nat × Nat) :=
  mkHiMasksGo d d 0

/-- Packed sum-over-supersets transform in `d` GMP bitwise/addition passes. -/
def sosWithMasks : List (Nat × Nat) → Nat → Nat
  | [], cur => cur
  | pair :: rest, cur =>
    let hi := cur &&& pair.1
    sosWithMasks rest (cur + (hi >>> pair.2))

/-- Packed lane-wise absolute difference `|sosPos - sosNeg|` (each lane `< HALF_BIAS`). -/
def absDiffPacked (allMask biasVec signMask : Nat) (sosPos sosNeg : Nat) : Nat :=
  let diff := biasVec + sosPos - sosNeg
  let posBits := diff &&& signMask
  let posLane := (posBits >>> SIGN_BIT) * LANE_MASK
  let negLane := allMask ^^^ posLane
  ((diff &&& posLane) - (biasVec &&& posLane)) + ((biasVec &&& negLane) - (diff &&& negLane))

/-- Packed dot product `∑_{i=0}^{N-1} lane(a, i) * lane(wRev, N - 1 - i)` via one GMP multiply. -/
def dotPacked (N : Nat) (a wRev : Nat) : Nat :=
  ((a * wRev) >>> ((N - 1) * B)) &&& LANE_MASK

/-- Packed reversed weight vectors for `(mass0, deg0, massPrim, degPrim)`. -/
structure W4 where
  m0 : Nat
  d0 : Nat
  mP : Nat
  dP : Nat

/-- Recursively pack the 4 reversed weight vectors in bit-reversed complement lane order. -/
def packWeightsRec : List (Nat × Nat) → Nat → Nat → Nat → Nat → W4
  | [], _, ph, deg, pc => ⟨ph, ph * deg, pc, pc * deg⟩
  | item :: rest, nBits, ph, deg, pc =>
    let p := item.1
    let cost := item.2
    let halfBits := nBits / 2
    let lo := packWeightsRec rest halfBits ((p - 1) * ph) (cost + deg) ((p - 2) * pc)
    let hi := packWeightsRec rest halfBits ph deg pc
    ⟨lo.m0 + (hi.m0 <<< halfBits),
     lo.d0 + (hi.d0 <<< halfBits),
     lo.mP + (hi.mP <<< halfBits),
     lo.dP + (hi.dP <<< halfBits)⟩

/-- Packed positive/negative raw coefficients prior to SOS. -/
structure RawPN where
  pos : Nat
  neg : Nat

/-- Build packed `(rawPos, rawNeg)` for all masks with threshold `< kLo`. -/
def buildRawLt (side : Nat) (denom kLo : Nat) :
    List (Nat × Nat) → Nat → Nat → Bool → Nat → Nat → RawPN
  | [], _, ph, isPos, tU, tL =>
    let th := if side == 0 then tU else tL
    if th < kLo then
      let v := denom / ph
      if isPos then ⟨v, 0⟩ else ⟨0, v⟩
    else ⟨0, 0⟩
  | item :: rest, nBits, ph, isPos, tU, tL =>
    let p := item.1
    let cost := item.2
    let halfBits := nBits / 2
    let lo := buildRawLt side denom kLo rest halfBits ph isPos tU tL
    let hi := buildRawLt side denom kLo rest halfBits ((p - 1) * ph) (!isPos)
      (max (3 * cost + 1) (cost + tL)) (cost + tU)
    ⟨lo.pos + (hi.pos <<< halfBits), lo.neg + (hi.neg <<< halfBits)⟩

/-- Threshold bucket storing packed positive/negative raw increments at exact threshold `t`. -/
structure BucketNode where
  t : Nat
  pos : Nat
  neg : Nat

/-- Fuel-bounded sorted merge of threshold buckets, shifting the second list left by `halfBits`. -/
def mergeBuckAux (halfBits : Nat) : Nat → List BucketNode → List BucketNode → List BucketNode
  | 0, xs, _ => xs
  | _ + 1, [], ys => ys.map (fun b => ⟨b.t, b.pos <<< halfBits, b.neg <<< halfBits⟩)
  | _ + 1, xs, [] => xs
  | f + 1, a :: xs, b :: ys =>
    if a.t < b.t then a :: mergeBuckAux halfBits f xs (b :: ys)
    else if b.t < a.t then
      ⟨b.t, b.pos <<< halfBits, b.neg <<< halfBits⟩ :: mergeBuckAux halfBits f (a :: xs) ys
    else
      ⟨a.t, a.pos + (b.pos <<< halfBits), a.neg + (b.neg <<< halfBits)⟩ :: mergeBuckAux halfBits f xs ys

/-- Build sorted threshold buckets strictly for masks with `kLo ≤ th ≤ kHi`. -/
def buildBucketsRange (side : Nat) (denom kLo kHi : Nat) :
    List (Nat × Nat) → Nat → Nat → Bool → Nat → Nat → List BucketNode
  | [], _, ph, isPos, tU, tL =>
    let th := if side == 0 then tU else tL
    if kLo <= th && th <= kHi then
      let v := denom / ph
      if isPos then [⟨th, v, 0⟩] else [⟨th, 0, v⟩]
    else []
  | item :: rest, nBits, ph, isPos, tU, tL =>
    let p := item.1
    let cost := item.2
    let halfBits := nBits / 2
    let lo := buildBucketsRange side denom kLo kHi rest halfBits ph isPos tU tL
    let hi := buildBucketsRange side denom kLo kHi rest halfBits ((p - 1) * ph) (!isPos)
      (max (3 * cost + 1) (cost + tL)) (cost + tU)
    match lo, hi with
    | [], [] => []
    | [], _ => hi.map (fun b => ⟨b.t, b.pos <<< halfBits, b.neg <<< halfBits⟩)
    | _, [] => lo
    | _, _ => mergeBuckAux halfBits (lo.length + hi.length) lo hi

/-- Linear threshold sweep verifying both `prim = false` and `prim = true` profile slices. -/
def sweepSlice (denom N : Nat) (masks : List (Nat × Nat))
    (allMask biasVec signMask : Nat) (ws : W4) :
    Nat → Nat → Nat → Int → Int → Int → Int → List BucketNode →
      List (Int × Int) → List (Int × Int) → Bool
  | _, _, _, _, _, _, _, bs, [], [] => bs.isEmpty
  | k, curPos, curNeg, m0, d0, mP, dP, bs, q0 :: r0, qP :: rP =>
    match bs with
    | b :: bs1 =>
      if b.t == k then
        let np := if b.pos == 0 then curPos else curPos + sosWithMasks masks b.pos
        let nn := if b.neg == 0 then curNeg else curNeg + sosWithMasks masks b.neg
        let ab := absDiffPacked allMask biasVec signMask np nn
        let nm0 := ceilDiv ((dotPacked N ab ws.m0 : Int) * OrdS18) (denom : Int)
        let nd0 := ceilDiv ((dotPacked N ab ws.d0 : Int) * OrdS18) (denom : Int)
        let nmP := ceilDiv ((dotPacked N ab ws.mP : Int) * OrdS18) (denom : Int)
        let ndP := ceilDiv ((dotPacked N ab ws.dP : Int) * OrdS18) (denom : Int)
        (nm0 == q0.1) && (nd0 == q0.2) && (nmP == qP.1) && (ndP == qP.2) &&
        sweepSlice denom N masks allMask biasVec signMask ws
          (k + 1) np nn nm0 nd0 nmP ndP bs1 r0 rP
      else
        (m0 == q0.1) && (d0 == q0.2) && (mP == qP.1) && (dP == qP.2) &&
        sweepSlice denom N masks allMask biasVec signMask ws
          (k + 1) curPos curNeg m0 d0 mP dP bs r0 rP
    | [] =>
      (m0 == q0.1) && (d0 == q0.2) && (mP == qP.1) && (dP == qP.2) &&
      sweepSlice denom N masks allMask biasVec signMask ws
        (k + 1) curPos curNeg m0 d0 mP dP [] r0 rP
  | _, _, _, _, _, _, _, _, _, _ => false

/-- Check both `prim = false` and `prim = true` head-profile entries on `[kLo, kHi]`. -/
def checkSlice (block : List (Nat × Nat)) (denom : Nat) (side kLo kHi : Nat)
    (prof0 profP : List (Int × Int)) : Bool :=
  let d := block.length
  let N := 1 <<< d
  let totBits := N * B
  let ws := packWeightsRec block totBits 1 0 1
  let masks := mkHiMasks d
  let allMask := (1 <<< totBits) - 1
  let biasVec := repLane N HALF_BIAS
  let signMask := repLane N (1 <<< SIGN_BIT)
  let initRaw := buildRawLt side denom kLo block totBits 1 true 0 0
  let curPos0 := if initRaw.pos == 0 then 0 else sosWithMasks masks initRaw.pos
  let curNeg0 := if initRaw.neg == 0 then 0 else sosWithMasks masks initRaw.neg
  let ab0 := absDiffPacked allMask biasVec signMask curPos0 curNeg0
  let m0_0 := ceilDiv ((dotPacked N ab0 ws.m0 : Int) * OrdS18) (denom : Int)
  let d0_0 := ceilDiv ((dotPacked N ab0 ws.d0 : Int) * OrdS18) (denom : Int)
  let mP_0 := ceilDiv ((dotPacked N ab0 ws.mP : Int) * OrdS18) (denom : Int)
  let dP_0 := ceilDiv ((dotPacked N ab0 ws.dP : Int) * OrdS18) (denom : Int)
  let bucks := buildBucketsRange side denom kLo kHi block totBits 1 true 0 0
  let p0Slice := (prof0.drop kLo).take (kHi - kLo + 1)
  let pPSlice := (profP.drop kLo).take (kHi - kLo + 1)
  sweepSlice denom N masks allMask biasVec signMask ws
    kLo curPos0 curNeg0 m0_0 d0_0 mP_0 dP_0 bucks p0Slice pPSlice

/-- `O(d)` upper bound `(maxTU, maxTL)` on all thresholds produced by `buildHeadMasks block`. -/
def maxThreshUB (block : List (Nat × Nat)) : Nat × Nat :=
  block.foldl (fun acc item =>
    let cost := item.2
    (max acc.1 (max (3 * cost + 1) (cost + acc.2)), max acc.2 (cost + acc.1))) (0, 0)

/-- Exact fold blocks and denominators for the 3 head-profile configurations. -/
def blk_8_19 : List (Nat × Nat) := (ordFoldBlock 8 19).2
def blk_8_47 : List (Nat × Nat) := (ordFoldBlock 8 47).2
def blk_16_47 : List (Nat × Nat) := (ordFoldBlock 16 47).2

def denom19 : Nat := 1658880
def denom47 : Nat := 85287729364992000

/-- Pre-verified exact lengths of all 12 head-profile lists in `PrimeBins18Data.headProf18`. -/
theorem hp18_8_19_s0_len :
    (headProf18 8 19 false).2.1.length = 146 ∧ (headProf18 8 19 true).2.1.length = 146 := by
  decide +kernel

theorem hp18_8_19_s1_len :
    (headProf18 8 19 false).2.2.length = 145 ∧ (headProf18 8 19 true).2.2.length = 145 := by
  decide +kernel

theorem hp18_8_47_s0_len :
    (headProf18 8 47 false).2.1.length = 347 ∧ (headProf18 8 47 true).2.1.length = 347 := by
  decide +kernel

theorem hp18_8_47_s1_len :
    (headProf18 8 47 false).2.2.length = 348 ∧ (headProf18 8 47 true).2.2.length = 348 := by
  decide +kernel

theorem hp18_16_47_s0_len :
    (headProf18 16 47 false).2.1.length = 688 ∧ (headProf18 16 47 true).2.1.length = 688 := by
  decide +kernel

theorem hp18_16_47_s1_len :
    (headProf18 16 47 false).2.2.length = 690 ∧ (headProf18 16 47 true).2.2.length = 690 := by
  decide +kernel

/-- Pre-verified `maxThreshUB` matching `prof.length - 1` for all 3 blocks. -/
theorem maxThreshUB_8_19 : maxThreshUB blk_8_19 = (145, 144) := rfl
theorem maxThreshUB_8_47 : maxThreshUB blk_8_47 = (346, 347) := rfl
theorem maxThreshUB_16_47 : maxThreshUB blk_16_47 = (687, 689) := rfl

end BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar
