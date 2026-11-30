import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadSeedCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768

/-!
# Pure-Init SWAR GMP + 7×7 Kronecker Folded Head-Seed Engine (`SwHeadCheckCore.lean`)

Zero-Mathlib (`Init`-only) pure-kernel verifier for all 4 folded head-seed configurations
`(16,47,T)`, `(8,47,T)`, `(8,47,F)`, `(8,19,F)` across `sn ∈ 0..4`.

Key design:
- Uses `7 × 7` separable Kronecker tensor product for 14-prime weight vectors at `S_HALF = 10^22`
  (zero `Nat.sqrt` in kernel; half-weights verified by exact integer multiplication inequalities).
- Uses MSB-first direct Rosser recursion on 7-prime `blkLo` + `blkHi` (`assemble14FromHi`)
  coupled with GMP SWAR upward Möbius transform (`mobiusUpFast`), branchless guarded SWAR
  `|pos - neg|` (`absDiffSWAR`), and single-`Nat.mul` Kronecker dot products (`dotSWAR`).
- Proves all list-stepping and `NatTab` lookup invariants in pure `Init` so downstream Mathlib
  soundness (`SwHeadSound.lean`) never unfolds kernel evaluation loops.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-- Per-half fixed-point scale `10^22` (total scale `S_HALF^2 = 10^44` for 14-prime blocks,
    `S_HALF = 10^22` for 7-prime block `8_19_F`). -/
def S_HALF : Nat := 10000000000000000000000

/-- Lane bit-width for 14-prime SWAR (`2^14` lanes; theoretical worst-case dot sum `< 2^299 < 2^304`). -/
def L14 : Nat := 304

/-- Lane bit-width for 7-prime SWAR (`2^7` lanes; theoretical worst-case dot sum `< 2^144 < 2^160`). -/
def L7 : Nat := 160

/-- Maximum bound verified for every individual half-weight (`< 2^110`). -/
def MAX_HALF_W : Nat := 1 <<< 110

/-- Exact ascending head blocks matching `SwHeadInterface.headBlockFor`. -/
def blk16_47 : List (Nat × Nat) :=
  [(3,18),(5,26),(7,32),(11,39),(13,42),(17,46),(19,48),(23,51),(29,54),(31,55),(37,58),(41,60),(43,61),(47,62)]

def blk8_47 : List (Nat × Nat) :=
  [(3,9),(5,13),(7,16),(11,20),(13,21),(17,23),(19,24),(23,26),(29,27),(31,28),(37,29),(41,30),(43,31),(47,31)]

def blk8_19 : List (Nat × Nat) :=
  [(3,9),(5,13),(7,16),(11,20),(13,21),(17,23),(19,24)]

def denomOf (blk : List (Nat × Nat)) : Nat :=
  blk.foldl (fun acc (q, _) => acc * (q - 1)) 1

def denom16 : Nat := denomOf blk16_47
def denom16Lo : Nat := denomOf (blk16_47.take 7)
def denom16Hi : Nat := denomOf (blk16_47.drop 7)
def denomS16 : Nat := denom16 * S_HALF * S_HALF

def denom8 : Nat := denomOf blk8_47
def denom8Lo : Nat := denomOf (blk8_47.take 7)
def denom8Hi : Nat := denomOf (blk8_47.drop 7)
def denomS8 : Nat := denom8 * S_HALF * S_HALF

def denom19 : Nat := denomOf blk8_19
def denomS19 : Nat := denom19 * S_HALF

/-! ## 1. SWAR GMP Primitives -/

/-- Repeat a `w`-bit pattern `2^d` times using doubling. -/
def repBits (pat : Nat) (w : Nat) : Nat → Nat
  | 0 => pat
  | d + 1 =>
    let half := repBits pat w d
    half ||| (half <<< (w <<< d))

/-- Bitmask selecting lanes `c < 2^d` of width `L` whose bit `b` (`b < d`) is `1`. -/
def bitMask (L d b : Nat) : Nat :=
  let halfW := L <<< b
  let blockOnes := (1 <<< halfW) - 1
  let periodPat := blockOnes <<< halfW
  repBits periodPat (halfW <<< 1) (d - b - 1)

/-- Precomputed `(mask, shift)` pairs for `d`-bit SWAR upward Möbius transform (`b = d-1, ..., 0`). -/
def precompMasks (L d : Nat) : List (Nat × Nat) :=
  let rec go : Nat → List (Nat × Nat)
    | 0 => []
    | b + 1 => (bitMask L d b, L <<< b) :: go b
  go d

/-- Precomputed `(mask, shift)` pairs for the top 7 bits (`b = 13, ..., 7`) of a 14-bit SWAR vector. -/
def precompMasksHi7 (L : Nat) : List (Nat × Nat) :=
  let rec go : Nat → List (Nat × Nat)
    | 0 => []
    | i + 1 => (bitMask L 14 (i + 7), L <<< (i + 7)) :: go i
  go 7

/-- Upward Möbius transform (SOS DP over supersets) driven by precomputed `(mask, shift)` pairs. -/
def mobiusUpFast : List (Nat × Nat) → Nat → Nat
  | [], cur => cur
  | (m, sh) :: rest, cur =>
    mobiusUpFast rest (cur + ((cur &&& m) >>> sh))

/-- Branchless guarded SWAR `|pos - neg|` across all lanes of width `L`, assuming every lane `< 2^(L-1)`. -/
def absDiffSWAR (L : Nat) (guardMask payloadMask pos neg : Nat) : Nat :=
  let d1 := (pos ||| guardMask) - neg
  let geBits := d1 &&& guardMask
  let geMask := geBits - (geBits >>> (L - 1))
  let ltMask := payloadMask ^^^ geMask
  let d2 := (neg ||| guardMask) - pos
  ((d1 ^^^ guardMask) &&& geMask) ||| ((d2 ^^^ guardMask) &&& ltMask)

/-- Single-`Nat.mul` Kronecker dot product extracting coefficient `(N - 1)` of `a * wRev`. -/
def dotSWAR (shiftTop laneMask a wRev : Nat) : Nat :=
  ((a * wRev) >>> shiftTop) &&& laneMask

/-- Precomputed constants for 14-prime (`L14 = 304`) and 7-prime (`L7 = 160`) SWAR. -/
def masksLo7_14 : List (Nat × Nat) := precompMasks L14 7
def masksHi7_14 : List (Nat × Nat) := precompMasksHi7 L14
def g14 : Nat := repBits (1 <<< (L14 - 1)) L14 14
def p14 : Nat := repBits ((1 <<< (L14 - 1)) - 1) L14 14
def sh14 : Nat := L14 * ((1 <<< 14) - 1)
def lm14 : Nat := (1 <<< L14) - 1

def masks7 : List (Nat × Nat) := precompMasks L7 7
def g7 : Nat := repBits (1 <<< (L7 - 1)) L7 7
def p7 : Nat := repBits ((1 <<< (L7 - 1)) - 1) L7 7
def sh7 : Nat := L7 * ((1 <<< 7) - 1)
def lm7 : Nat := (1 <<< L7) - 1

/-! ## 2. Witness-Verified Half-Weights & Kronecker Tensor Packing -/

/-- Exact integer verification (zero `Nat.sqrt`!) that `w / S_HALF ≥ effInterpWeight prim (sn/4) U`. -/
def checkHalfWeight (prim : Bool) (sn d phi cnt sp w : Nat) : Bool :=
  if !prim then
    if sn == 0 then Nat.ble (S_HALF * phi) w
    else if sn == 4 then Nat.ble (S_HALF * phi) (w * d)
    else if sn == 2 then
      let s := S_HALF * phi
      Nat.ble (s * s) (w * w * d)
    else if sn == 1 then
      let s2 := (S_HALF * phi) * (S_HALF * phi)
      let w2 := w * w
      Nat.ble (s2 * s2) (w2 * w2 * d)
    else
      let s2 := (S_HALF * phi) * (S_HALF * phi)
      let w2 := w * w
      Nat.ble (s2 * s2) (w2 * w2 * (d * d * d))
  else
    if sn == 0 then Nat.ble (S_HALF * cnt) w
    else if sn == 4 then Nat.ble (S_HALF * sp) (w * d)
    else if sn == 2 then
      Nat.ble (S_HALF * S_HALF * cnt * sp) (w * w * d)
    else if sn == 1 then
      let s2 := S_HALF * S_HALF
      let w2 := w * w
      Nat.ble (s2 * s2 * cnt * cnt * cnt * sp) (w2 * w2 * d)
    else
      let s2 := S_HALF * S_HALF
      let w2 := w * w
      Nat.ble (s2 * s2 * cnt * sp * sp * sp) (w2 * w2 * (d * d * d))

/-- Recursively verify every witness in `ws` (in mask order `0..2^d-1`) against `blk` (descending `blk.reverse`). -/
def checkHalfWeightListGo (prim : Bool) (sn maxW : Nat) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → List Nat → Bool × List Nat
  | [], d, phi, cnt, sp, w :: rest =>
    (checkHalfWeight prim sn d phi cnt sp w && Nat.ble w maxW, rest)
  | [], _, _, _, _, [] => (false, [])
  | (q, _) :: blkRest, d, phi, cnt, sp, curWs =>
    let r0 := checkHalfWeightListGo prim sn maxW blkRest d phi cnt sp curWs
    if !r0.1 then (false, [])
    else checkHalfWeightListGo prim sn maxW blkRest (d * q) (phi * (q - 1)) (cnt * (q - 2)) (sp * (2 * q - 3)) r0.2

def checkHalfWeightList (prim : Bool) (sn maxW : Nat) (blk : List (Nat × Nat)) (ws : List Nat) : Bool :=
  let r := checkHalfWeightListGo prim sn maxW blk.reverse 1 1 1 1 ws
  r.1 && r.2.isEmpty

/-- Pack `2^d` mask-ordered weights into REVERSED SWAR `(massRev, degRev)` at base lane stride `stride`. -/
def packHalfRevGo : List (Nat × Nat) → Nat → Nat → List Nat → Nat × Nat × List Nat
  | [], _, dg, w :: rest => (w, w * dg, rest)
  | [], _, _, [] => (0, 0, [])
  | (_, cost) :: blkRest, curStride, dg, curWs =>
    let r0 := packHalfRevGo blkRest (curStride / 2) dg curWs
    let r1 := packHalfRevGo blkRest (curStride / 2) (dg + cost) r0.2.2
    (r1.1 + (r0.1 <<< curStride), r1.2.1 + (r0.2.1 <<< curStride), r1.2.2)

def packHalfRev (stride : Nat) (blk : List (Nat × Nat)) (ws : List Nat) : Nat × Nat :=
  let topStride := stride <<< (blk.length - 1)
  let r := packHalfRevGo blk.reverse topStride 0 ws
  (r.1, r.2.1)

/-- Assemble full 14-prime reversed `(massRev, degRev)` via ONE Kronecker tensor product! -/
def buildFull14FromLists (L : Nat) (blk : List (Nat × Nat)) (wLo wHi : List Nat) : Nat × Nat :=
  let lo := packHalfRev L (blk.take 7) wLo
  let hi := packHalfRev (L * 128) (blk.drop 7) wHi
  (lo.1 * hi.1, lo.2 * hi.1 + lo.1 * hi.2)

/-! ## 3. Direct MSB-First Rosser SWAR Builder & `NatTab` -/

/-- MSB-first direct Rosser raw SWAR builder for a prime block (`blkRev = blk.reverse`),
    mirroring `rosserSubsetWeight` identically. -/
def buildRawDirect (denom : Nat) (wantPos : Bool) :
    List (Nat × Nat) → Nat → Bool → Nat → Nat → Bool → Nat
  | [], _, _, _, ph, isPos =>
    if isPos == wantPos then denom / ph else 0
  | (q, cost) :: rest, curStride, side, cap, ph, isPos =>
    let v0 := buildRawDirect denom wantPos rest (curStride / 2) side cap ph isPos
    let canTake := if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap
    if canTake then
      let v1 := buildRawDirect denom wantPos rest (curStride / 2) (!side) (cap - cost) (ph * (q - 1)) (!isPos)
      v0 + (v1 <<< curStride)
    else v0

/-- Assemble full 14-prime `M_lo(raw)` from 7-prime `blkHiRev` using precomputed `mobLo` lookup! -/
def assemble14FromHi (denomHi : Nat) (wantPos : Bool)
    (getMobLo : Bool → Bool → Nat → Nat) :
    List (Nat × Nat) → Nat → Bool → Nat → Nat → Bool → Nat
  | [], _, side, cap, ph, isPos =>
    (denomHi / ph) * getMobLo side (isPos == wantPos) cap
  | (q, cost) :: rest, curStride, side, cap, ph, isPos =>
    let v0 := assemble14FromHi denomHi wantPos getMobLo rest (curStride / 2) side cap ph isPos
    let canTake := if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap
    if canTake then
      let v1 := assemble14FromHi denomHi wantPos getMobLo rest (curStride / 2) (!side) (cap - cost) (ph * (q - 1)) (!isPos)
      v0 + (v1 <<< curStride)
    else v0

/-- Balanced binary Braun-like lookup tree for `O(log n)` kernel lookup. -/
inductive NatTab : Type where
  | empty
  | node (v : Nat) (ev od : NatTab)

def NatTab.get : NatTab → Nat → Nat
  | .empty, _ => 0
  | .node v _ _, 0 => v
  | .node _ ev od, k + 1 => if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

def NatTab.buildGo (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat → NatTab
  | 0, _, _ => .empty
  | fuel + 1, idx, step =>
    if Nat.ble n idx then .empty
    else .node (f idx) (NatTab.buildGo f n fuel (idx + step) (step * 2))
                       (NatTab.buildGo f n fuel (idx + 2 * step) (step * 2))

def NatTab.build (f : Nat → Nat) (n : Nat) : NatTab :=
  NatTab.buildGo f n 12 0 1

theorem NatTab.buildGo_get (f : Nat → Nat) (n : Nat) :
    ∀ (fuel idx step k : Nat),
      k + 1 < 2 ^ fuel →
      idx + k * step < n →
      (NatTab.buildGo f n fuel idx step).get k = f (idx + k * step)
  | 0, _, _, k, hk, _ => by simp at hk
  | fuel + 1, idx, step, 0, _, hlt => by
    have hle : Nat.ble n idx = false := Bool.eq_false_iff.mpr (by intro h; have := Nat.le_of_ble_eq_true h; lia)
    simp [NatTab.buildGo, hle, NatTab.get]
  | fuel + 1, idx, step, k + 1, hk, hlt => by
    have hle : Nat.ble n idx = false := Bool.eq_false_iff.mpr (by intro h; have := Nat.le_of_ble_eq_true h; have h1 : 0 ≤ (k + 1) * step := Nat.zero_le _; lia)
    simp only [NatTab.buildGo, hle, Bool.false_eq_true, ↓reduceIte, NatTab.get]
    by_cases hev : k % 2 = 0
    · have hmod : (k % 2 == 0) = true := by simp [hev]
      simp only [hmod, ↓reduceIte]
      have hk2 : k / 2 + 1 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk; lia
      have heq : idx + step + (k / 2) * (step * 2) = idx + (k + 1) * step := by
        have hkm : 2 * (k / 2) = k := by lia
        calc idx + step + (k / 2) * (step * 2)
            = idx + step + (2 * (k / 2)) * step := by
                rw [Nat.mul_comm step 2, ← Nat.mul_assoc, Nat.mul_comm (k / 2) 2]
          _ = idx + (k + 1) * step := by rw [hkm, Nat.succ_mul]; lia
      rw [NatTab.buildGo_get f n fuel (idx + step) (step * 2) (k / 2) hk2 (by rw [heq]; exact hlt), heq]
    · have hmod : (k % 2 == 0) = false := by simp [hev]
      simp only [hmod, Bool.false_eq_true, ↓reduceIte]
      have hk2 : k / 2 + 1 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk; lia
      have heq : idx + 2 * step + (k / 2) * (step * 2) = idx + (k + 1) * step := by
        have hkm : 2 * (k / 2) + 1 = k := by lia
        calc idx + 2 * step + (k / 2) * (step * 2)
            = idx + 2 * step + (2 * (k / 2)) * step := by
                rw [Nat.mul_comm step 2, ← Nat.mul_assoc, Nat.mul_comm (k / 2) 2]
          _ = idx + (2 * (k / 2) + 2) * step := by
                rw [Nat.add_mul, Nat.add_assoc, Nat.add_comm (2 * step)]
          _ = idx + (k + 1) * step := by
                have h2 : 2 * (k / 2) + 2 = k + 1 := by lia
                rw [h2]
      rw [NatTab.buildGo_get f n fuel (idx + 2 * step) (step * 2) (k / 2) hk2 (by rw [heq]; exact hlt), heq]

theorem NatTab.build_get (f : Nat → Nat) (n k : Nat) (hk : k < n) (hkBound : k + 1 < 4096) :
    (NatTab.build f n).get k = f k := by
  unfold NatTab.build
  have h := NatTab.buildGo_get f n 12 0 1 k hkBound (by simpa using hk)
  simpa using h

/-! ## 4. Comparison & Window-Checking Combinators + Pure-`Init` Soundness -/

/-- Exact rational comparison `(num : ℝ) / denomS ≤ ref.val` and `0 ≤ ref.mant`. -/
def checkNatLeSwSci (num : Nat) (denomS : Nat) (ref : SwSci18) : Bool :=
  if num == 0 then bleInt 0 ref.mant
  else if bleInt ref.mant 0 then false
  else
    let rm := ref.mant.toNat
    if bleInt 0 ref.exp10 then
      Nat.ble num (rm * (10 ^ ref.exp10.toNat) * denomS)
    else
      Nat.ble (num * (10 ^ (-ref.exp10).toNat)) (rm * denomS)

/-- Check `0 ≤ p0` and `(p0 : ℝ) / SW18 ≤ sg0 / denom`. -/
def checkPrincLo (denom sg0 : Nat) (p0 : Int) : Bool :=
  bleInt 0 p0 && Nat.ble (p0.toNat * denom) (sg0 * 1000000000000000000)

/-- Bundle of the 5 `(massRev, degRev)` packed weight pairs for `sn ∈ 0..4`. -/
structure PackedW5 where
  w0 : Nat × Nat
  w1 : Nat × Nat
  w2 : Nat × Nat
  w3 : Nat × Nat
  w4 : Nat × Nat

/-- Check all 5 `(mass, deg)` SwSci18 bounds from a single `ab` vector. -/
def checkCap5 (sh lm denomS ab : Nat) (pw : PackedW5)
    (r0 r1 r2 r3 r4 : SwSci18 × SwSci18) : Bool :=
  checkNatLeSwSci (dotSWAR sh lm ab pw.w0.1) denomS r0.1 &&
  checkNatLeSwSci (dotSWAR sh lm ab pw.w0.2) denomS r0.2 &&
  checkNatLeSwSci (dotSWAR sh lm ab pw.w1.1) denomS r1.1 &&
  checkNatLeSwSci (dotSWAR sh lm ab pw.w1.2) denomS r1.2 &&
  checkNatLeSwSci (dotSWAR sh lm ab pw.w2.1) denomS r2.1 &&
  checkNatLeSwSci (dotSWAR sh lm ab pw.w2.2) denomS r2.2 &&
  checkNatLeSwSci (dotSWAR sh lm ab pw.w3.1) denomS r3.1 &&
  checkNatLeSwSci (dotSWAR sh lm ab pw.w3.2) denomS r3.2 &&
  checkNatLeSwSci (dotSWAR sh lm ab pw.w4.1) denomS r4.1 &&
  checkNatLeSwSci (dotSWAR sh lm ab pw.w4.2) denomS r4.2

/-- Compute the exact 14-prime `|A_k(u)|` SWAR vector at `(side, k)`. -/
def evalAbs14 (denomHi : Nat) (getMobLo : Bool → Bool → Nat → Nat)
    (blkHiRev : List (Nat × Nat)) (side : Bool) (k : Nat) : Nat :=
  let posLo := assemble14FromHi denomHi true getMobLo blkHiRev (L14 <<< 13) side k 1 true
  let negLo := assemble14FromHi denomHi false getMobLo blkHiRev (L14 <<< 13) side k 1 true
  let mp := mobiusUpFast masksHi7_14 posLo
  let mn := mobiusUpFast masksHi7_14 negLo
  absDiffSWAR L14 g14 p14 mp mn

/-- Compute the exact 7-prime `|A_k(u)|` SWAR vector at `(side, k)`. -/
def evalAbs7 (denom7 : Nat) (blk7Rev : List (Nat × Nat)) (side : Bool) (k : Nat) : Nat :=
  let pos := buildRawDirect denom7 true blk7Rev (L7 <<< 6) side k 1 true
  let neg := buildRawDirect denom7 false blk7Rev (L7 <<< 6) side k 1 true
  let mp := mobiusUpFast masks7 pos
  let mn := mobiusUpFast masks7 neg
  absDiffSWAR L7 g7 p7 mp mn

/-- Check one 14-prime capacity `k` (with optional `princLo` check when `checkPr = true`). -/
def checkOne14 (denom denomHi denomS : Nat) (getMobLo : Bool → Bool → Nat → Nat)
    (blkHiRev : List (Nat × Nat)) (pw : PackedW5) (side checkPr : Bool) (k : Nat)
    (r0 r1 r2 r3 r4 : SwSci18 × SwSci18) (p0 : Int) : Bool :=
  let ab := evalAbs14 denomHi getMobLo blkHiRev side k
  let prOk := if checkPr then checkPrincLo denom (ab &&& lm14) p0 else true
  prOk && checkCap5 sh14 lm14 denomS ab pw r0 r1 r2 r3 r4

/-- Check one 14-prime capacity `k` for BOTH `prim=true` (`pwT`) and `prim=false` (`pwF`) sharing `ab`! -/
def checkOne14Dual (denom denomHi denomS : Nat) (getMobLo : Bool → Bool → Nat → Nat)
    (blkHiRev : List (Nat × Nat)) (pwT pwF : PackedW5) (side checkPr : Bool) (k : Nat)
    (t0 t1 t2 t3 t4 f0 f1 f2 f3 f4 : SwSci18 × SwSci18) (p0 : Int) : Bool :=
  let ab := evalAbs14 denomHi getMobLo blkHiRev side k
  let prOk := if checkPr then checkPrincLo denom (ab &&& lm14) p0 else true
  prOk && checkCap5 sh14 lm14 denomS ab pwT t0 t1 t2 t3 t4
       && checkCap5 sh14 lm14 denomS ab pwF f0 f1 f2 f3 f4

/-- Check one 7-prime capacity `k`. -/
def checkOne7 (denom7 denomS7 : Nat) (blk7Rev : List (Nat × Nat)) (pw : PackedW5)
    (side checkPr : Bool) (k : Nat)
    (r0 r1 r2 r3 r4 : SwSci18 × SwSci18) (p0 : Int) : Bool :=
  let ab := evalAbs7 denom7 blk7Rev side k
  let prOk := if checkPr then checkPrincLo denom7 (ab &&& lm7) p0 else true
  prOk && checkCap5 sh7 lm7 denomS7 ab pw r0 r1 r2 r3 r4

/-- Generic list-stepping window checker (`k ∈ [k0, k0 + cnt)`). -/
def checkWin5Go (stepFn : Nat → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
    SwSci18 × SwSci18 → SwSci18 × SwSci18 → Int → Bool) :
    Nat → Nat →
    List (SwSci18 × SwSci18) → List (SwSci18 × SwSci18) → List (SwSci18 × SwSci18) →
    List (SwSci18 × SwSci18) → List (SwSci18 × SwSci18) → List Int → Bool
  | 0, _, _, _, _, _, _, _ => true
  | f + 1, k, r0 :: s0, r1 :: s1, r2 :: s2, r3 :: s3, r4 :: s4, p0 :: sp =>
    if stepFn k r0 r1 r2 r3 r4 p0 then
      checkWin5Go stepFn f (k + 1) s0 s1 s2 s3 s4 sp
    else false
  | _, _, _, _, _, _, _, _ => false

def checkWin5 (stepFn : Nat → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
    SwSci18 × SwSci18 → SwSci18 × SwSci18 → Int → Bool)
    (k0 cnt : Nat)
    (l0 l1 l2 l3 l4 : List (SwSci18 × SwSci18)) (lpr : List Int) : Bool :=
  checkWin5Go stepFn cnt k0 (l0.drop k0) (l1.drop k0) (l2.drop k0) (l3.drop k0) (l4.drop k0) (lpr.drop k0)

/-- Generic dual list-stepping window checker for `8_47_T` + `8_47_F`. -/
def checkWinDualGo (stepFn : Nat →
    SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
    SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
    Int → Bool) :
    Nat → Nat →
    List (SwSci18 × SwSci18) → List (SwSci18 × SwSci18) → List (SwSci18 × SwSci18) →
    List (SwSci18 × SwSci18) → List (SwSci18 × SwSci18) →
    List (SwSci18 × SwSci18) → List (SwSci18 × SwSci18) → List (SwSci18 × SwSci18) →
    List (SwSci18 × SwSci18) → List (SwSci18 × SwSci18) → List Int → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | f + 1, k, t0 :: st0, t1 :: st1, t2 :: st2, t3 :: st3, t4 :: st4,
              f0 :: sf0, f1 :: sf1, f2 :: sf2, f3 :: sf3, f4 :: sf4, p0 :: sp =>
    if stepFn k t0 t1 t2 t3 t4 f0 f1 f2 f3 f4 p0 then
      checkWinDualGo stepFn f (k + 1) st0 st1 st2 st3 st4 sf0 sf1 sf2 sf3 sf4 sp
    else false
  | _, _, _, _, _, _, _, _, _, _, _, _, _ => false

def checkWinDual (stepFn : Nat →
    SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
    SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
    Int → Bool)
    (k0 cnt : Nat)
    (lt0 lt1 lt2 lt3 lt4 lf0 lf1 lf2 lf3 lf4 : List (SwSci18 × SwSci18)) (lpr : List Int) : Bool :=
  checkWinDualGo stepFn cnt k0
    (lt0.drop k0) (lt1.drop k0) (lt2.drop k0) (lt3.drop k0) (lt4.drop k0)
    (lf0.drop k0) (lf1.drop k0) (lf2.drop k0) (lf3.drop k0) (lf4.drop k0)
    (lpr.drop k0)

/-! ## 5. Pure-`Init` Unfolding Lemmas for `checkWin5` & `checkWinDual` -/

private theorem getD_drop {α : Type} (l : List α) (d i : Nat) (defv : α) :
    (l.drop d).getD i defv = l.getD (d + i) defv := by
  induction d generalizing l with
  | zero => simp
  | succ d ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [List.drop_succ_cons, ih]
      have h : d + 1 + i = (d + i) + 1 := by lia
      rw [h]; rfl

theorem checkWin5Go_spec
    (stepFn : Nat → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
      SwSci18 × SwSci18 → SwSci18 × SwSci18 → Int → Bool)
    (d0 d1 d2 d3 d4 : SwSci18 × SwSci18) :
    ∀ (cnt k0 : Nat)
      (l0 l1 l2 l3 l4 : List (SwSci18 × SwSci18)) (lpr : List Int),
      checkWin5Go stepFn cnt k0 l0 l1 l2 l3 l4 lpr = true →
      ∀ j < cnt,
        j < l0.length ∧ j < l1.length ∧ j < l2.length ∧ j < l3.length ∧ j < l4.length ∧ j < lpr.length ∧
        stepFn (k0 + j) (l0.getD j d0) (l1.getD j d1) (l2.getD j d2)
          (l3.getD j d3) (l4.getD j d4) (lpr.getD j 0) = true
  | 0, _, _, _, _, _, _, _, _, j, hj => by lia
  | f + 1, k0, r0 :: s0, r1 :: s1, r2 :: s2, r3 :: s3, r4 :: s4, p0 :: sp, h, j, hj => by
    simp only [checkWin5Go] at h
    cases hst : stepFn k0 r0 r1 r2 r3 r4 p0
    · rw [hst] at h; simp at h
    · rw [hst] at h; simp only [↓reduceIte] at h
      cases j with
      | zero =>
        refine ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
                Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _, ?_⟩
        simpa using hst
      | succ j' =>
        have ih := checkWin5Go_spec stepFn d0 d1 d2 d3 d4 f (k0 + 1) s0 s1 s2 s3 s4 sp h j' (by lia)
        rcases ih with ⟨h0, h1, h2, h3, h4, hp, hfn⟩
        refine ⟨Nat.succ_lt_succ h0, Nat.succ_lt_succ h1, Nat.succ_lt_succ h2,
                Nat.succ_lt_succ h3, Nat.succ_lt_succ h4, Nat.succ_lt_succ hp, ?_⟩
        have hk : k0 + (j' + 1) = k0 + 1 + j' := by lia
        rw [hk]
        simpa [List.getD_cons_succ] using hfn
  | _ + 1, _, [], _, _, _, _, _, h, _, _ => by simp [checkWin5Go] at h
  | _ + 1, _, _ :: _, [], _, _, _, _, h, _, _ => by simp [checkWin5Go] at h
  | _ + 1, _, _ :: _, _ :: _, [], _, _, _, h, _, _ => by simp [checkWin5Go] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, [], _, _, h, _, _ => by simp [checkWin5Go] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, h, _, _ => by simp [checkWin5Go] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], h, _, _ => by simp [checkWin5Go] at h

theorem checkWin5_spec
    (stepFn : Nat → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
      SwSci18 × SwSci18 → SwSci18 × SwSci18 → Int → Bool)
    (d0 d1 d2 d3 d4 : SwSci18 × SwSci18)
    (k0 cnt : Nat)
    (l0 l1 l2 l3 l4 : List (SwSci18 × SwSci18)) (lpr : List Int)
    (h : checkWin5 stepFn k0 cnt l0 l1 l2 l3 l4 lpr = true) :
    ∀ k, k0 ≤ k → k < k0 + cnt →
      stepFn k (l0.getD k d0) (l1.getD k d1) (l2.getD k d2)
        (l3.getD k d3) (l4.getD k d4) (lpr.getD k 0) = true := by
  intro k hlo hhi
  have hspec := checkWin5Go_spec stepFn d0 d1 d2 d3 d4 cnt k0
    (l0.drop k0) (l1.drop k0) (l2.drop k0) (l3.drop k0) (l4.drop k0) (lpr.drop k0) h (k - k0) (by lia)
  have hfn := hspec.2.2.2.2.2.2
  rw [getD_drop, getD_drop, getD_drop, getD_drop, getD_drop, getD_drop] at hfn
  have hadd : k0 + (k - k0) = k := by lia
  rwa [hadd] at hfn

theorem checkWinDualGo_spec
    (stepFn : Nat →
      SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
      SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
      Int → Bool)
    (dt0 dt1 dt2 dt3 dt4 df0 df1 df2 df3 df4 : SwSci18 × SwSci18) :
    ∀ (cnt k0 : Nat)
      (lt0 lt1 lt2 lt3 lt4 lf0 lf1 lf2 lf3 lf4 : List (SwSci18 × SwSci18)) (lpr : List Int),
      checkWinDualGo stepFn cnt k0 lt0 lt1 lt2 lt3 lt4 lf0 lf1 lf2 lf3 lf4 lpr = true →
      ∀ j < cnt,
        stepFn (k0 + j)
          (lt0.getD j dt0) (lt1.getD j dt1) (lt2.getD j dt2) (lt3.getD j dt3) (lt4.getD j dt4)
          (lf0.getD j df0) (lf1.getD j df1) (lf2.getD j df2) (lf3.getD j df3) (lf4.getD j df4)
          (lpr.getD j 0) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, j, hj => by lia
  | f + 1, k0, t0 :: st0, t1 :: st1, t2 :: st2, t3 :: st3, t4 :: st4,
               f0 :: sf0, f1 :: sf1, f2 :: sf2, f3 :: sf3, f4 :: sf4, p0 :: sp, h, j, hj => by
    simp only [checkWinDualGo] at h
    cases hst : stepFn k0 t0 t1 t2 t3 t4 f0 f1 f2 f3 f4 p0
    · rw [hst] at h; simp at h
    · rw [hst] at h; simp only [↓reduceIte] at h
      cases j with
      | zero => simpa using hst
      | succ j' =>
        have ih := checkWinDualGo_spec stepFn dt0 dt1 dt2 dt3 dt4 df0 df1 df2 df3 df4
          f (k0 + 1) st0 st1 st2 st3 st4 sf0 sf1 sf2 sf3 sf4 sp h j' (by lia)
        have hk : k0 + (j' + 1) = k0 + 1 + j' := by lia
        rw [hk]
        simpa [List.getD_cons_succ] using ih
  | _ + 1, _, [], _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, h, _, _ => by simp [checkWinDualGo] at h
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], h, _, _ => by simp [checkWinDualGo] at h

theorem checkWinDual_spec
    (stepFn : Nat →
      SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
      SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 → SwSci18 × SwSci18 →
      Int → Bool)
    (dt0 dt1 dt2 dt3 dt4 df0 df1 df2 df3 df4 : SwSci18 × SwSci18)
    (k0 cnt : Nat)
    (lt0 lt1 lt2 lt3 lt4 lf0 lf1 lf2 lf3 lf4 : List (SwSci18 × SwSci18)) (lpr : List Int)
    (h : checkWinDual stepFn k0 cnt lt0 lt1 lt2 lt3 lt4 lf0 lf1 lf2 lf3 lf4 lpr = true) :
    ∀ k, k0 ≤ k → k < k0 + cnt →
      stepFn k
        (lt0.getD k dt0) (lt1.getD k dt1) (lt2.getD k dt2) (lt3.getD k dt3) (lt4.getD k dt4)
        (lf0.getD k df0) (lf1.getD k df1) (lf2.getD k df2) (lf3.getD k df3) (lf4.getD k df4)
        (lpr.getD k 0) = true := by
  intro k hlo hhi
  have hfn := checkWinDualGo_spec stepFn dt0 dt1 dt2 dt3 dt4 df0 df1 df2 df3 df4 cnt k0
    (lt0.drop k0) (lt1.drop k0) (lt2.drop k0) (lt3.drop k0) (lt4.drop k0)
    (lf0.drop k0) (lf1.drop k0) (lf2.drop k0) (lf3.drop k0) (lf4.drop k0) (lpr.drop k0) h (k - k0) (by lia)
  rw [getD_drop, getD_drop, getD_drop, getD_drop, getD_drop,
      getD_drop, getD_drop, getD_drop, getD_drop, getD_drop, getD_drop] at hfn
  have hadd : k0 + (k - k0) = k := by lia
  rwa [hadd] at hfn

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
