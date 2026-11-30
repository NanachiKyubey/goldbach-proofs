import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore
import BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Quadratic SWAR Mass Sieve Core (`SwAuditChunks/SwQuadSieveCore.lean`)

Zero-Mathlib (`Init`-only) pure-kernel quadratic SWAR (`c, ∑ i, ∑ i^2`) upper bound on
`∑_{p ∈ (2 L0, 2 L1]} 1/(p - 1)` to `10^-28` (`17+` significant digits at `ch = 512`),
reusing `PrimeBitmaskSieveCore.segPrimeMask` directly!
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

def PREC32 : Nat := 100000000000000000000000000000000

def swar64 (x : Nat) : Nat × Nat × Nat :=
  let m1 := 0x5555555555555555
  let c1 := (x &&& m1) + ((x >>> 1) &&& m1)
  let s1 := (x >>> 1) &&& m1
  let q1 := s1
  let m2 := 0x3333333333333333
  let c2l := c1 &&& m2; let c2h := (c1 >>> 2) &&& m2
  let s2l := s1 &&& m2; let s2h := (s1 >>> 2) &&& m2
  let q2l := q1 &&& m2; let q2h := (q1 >>> 2) &&& m2
  let c2 := c2l + c2h
  let s2 := s2l + s2h + (c2h <<< 1)
  let q2 := q2l + q2h + (s2h <<< 2) + (c2h <<< 2)
  let m4 := 0x0f0f0f0f0f0f0f0f
  let c4l := c2 &&& m4; let c4h := (c2 >>> 4) &&& m4
  let s4l := s2 &&& m4; let s4h := (s2 >>> 4) &&& m4
  let q4l := q2 &&& m4; let q4h := (q2 >>> 4) &&& m4
  let c4 := c4l + c4h
  let s4 := s4l + s4h + (c4h <<< 2)
  let q4 := q4l + q4h + (s4h <<< 3) + (c4h <<< 4)
  let m8 := 0x00ff00ff00ff00ff
  let c8l := c4 &&& m8; let c8h := (c4 >>> 8) &&& m8
  let s8l := s4 &&& m8; let s8h := (s4 >>> 8) &&& m8
  let q8l := q4 &&& m8; let q8h := (q4 >>> 8) &&& m8
  let c8 := c8l + c8h
  let s8 := s8l + s8h + (c8h <<< 3)
  let q8 := q8l + q8h + (s8h <<< 4) + (c8h <<< 6)
  let m16 := 0x0000ffff0000ffff
  let c16l := c8 &&& m16; let c16h := (c8 >>> 16) &&& m16
  let s16l := s8 &&& m16; let s16h := (s8 >>> 16) &&& m16
  let q16l := q8 &&& m16; let q16h := (q8 >>> 16) &&& m16
  let c16 := c16l + c16h
  let s16 := s16l + s16h + (c16h <<< 4)
  let q16 := q16l + q16h + (s16h <<< 5) + (c16h <<< 8)
  let m32 := 0xffffffff
  let c32l := c16 &&& m32; let c32h := c16 >>> 32
  let s32l := s16 &&& m32; let s32h := s16 >>> 32
  let q32l := q16 &&& m32; let q32h := q16 >>> 32
  (c32l + c32h,
   s32l + s32h + (c32h <<< 5),
   q32l + q32h + (s32h <<< 6) + (c32h <<< 10))

def swarWords64 : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, _, c, s, q => (c, s, q)
  | n + 1, w, off, c, s, q =>
    if w == 0 then (c, s, q)
    else
      let lo := w &&& MASK64
      if lo == 0 then swarWords64 n (w >>> 64) (off + 64) c s q
      else
        let r := swar64 lo
        let c' := c + r.1
        let s' := s + r.2.1 + off * r.1
        let q' := q + r.2.2 + 2 * off * r.2.1 + off * off * r.1
        swarWords64 n (w >>> 64) (off + 64) c' s' q'

def swarChunk (ch w : Nat) : Nat × Nat × Nat :=
  if ch ≤ 64 then swar64 w
  else swarWords64 (ch / 64) w 0 0 0 0

def scanQuadInner (ch half mask : Nat) (baseVal : Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, mP, mN => (mP, mN)
  | n + 1, blk, mP, mN =>
    if blk == 0 then (mP, mN)
    else
      let w := blk &&& mask
      let r := swarChunk ch w
      let c := r.1
      if c == 0 then
        scanQuadInner ch half mask (baseVal + 2 * ch) n (blk >>> ch) mP mN
      else
        let s := r.2.1; let q := r.2.2
        let dLo := baseVal - 1
        let dMid := dLo + half
        let dMid2 := dMid * dMid
        let dMid3 := dMid2 * dMid
        let inv1 := PREC32 / dMid
        let inv2 := PREC32 / dMid2
        let inv3 := PREC32 / dMid3
        let rem4 := ceilDivNat (half * half * half * PREC32) (dMid3 * dLo)
        let sqSum := 4 * q + c * half * half - 4 * half * s
        scanQuadInner ch half mask (baseVal + 2 * ch) n (blk >>> ch)
          (mP + c * (inv1 + 1) + c * half * (inv2 + 1) + sqSum * (inv3 + 1) + c * rem4)
          (mN + 2 * s * inv2)

def scanQuadOuter (ch half mask innerN blkBits blkMask : Nat) (baseVal : Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, mP, mN => (mP, mN)
  | n + 1, pm, mP, mN =>
    if pm == 0 then (mP, mN)
    else
      let blk := pm &&& blkMask
      if blk == 0 then
        scanQuadOuter ch half mask innerN blkBits blkMask (baseVal + 2 * blkBits) n (pm >>> blkBits) mP mN
      else
        let r := scanQuadInner ch half mask baseVal innerN blk 0 0
        scanQuadOuter ch half mask innerN blkBits blkMask (baseVal + 2 * blkBits) n (pm >>> blkBits) (mP + r.1) (mN + r.2)

def evalQuadMassHi28Seg (ch L0 W : Nat) : Int :=
  let pm := segPrimeMask L0 W
  let blkBits := if ch == 16 then 1024 else 4096
  let blkMask := if ch == 16 then BLOCK_MASK1024 else BLOCK_MASK4096
  let innerN := blkBits / ch
  let nBlocks := (W + blkBits - 1) / blkBits
  let r := scanQuadOuter ch (ch - 1) ((1 <<< ch) - 1) innerN blkBits blkMask (2 * L0 + 1) nBlocks pm 0 0
  ceilDiv ((r.1 : Int) - (r.2 : Int)) 10000

def runQuadMassHi28 (ch segW : Nat) : Nat → Nat → Nat → Int → Int
  | 0, _, _, acc => acc
  | f + 1, L, L1, acc =>
    if L1 ≤ L then acc
    else
      let W := min segW (L1 - L)
      runQuadMassHi28 ch segW f (L + W) L1 (acc + evalQuadMassHi28Seg ch L W)

theorem runQuadMassHi28_step {ch segW f L L1 W : Nat} {acc seg res : Int}
    (hlt : L < L1) (hW : min segW (L1 - L) = W)
    (hseg : evalQuadMassHi28Seg ch L W = seg)
    (hrest : runQuadMassHi28 ch segW f (L + W) L1 (acc + seg) = res) :
    runQuadMassHi28 ch segW (f + 1) L L1 acc = res := by
  unfold runQuadMassHi28
  have hnl : ¬ L1 ≤ L := by lia
  simp only [hnl, ↓reduceIte, hW, hseg]
  exact hrest

theorem runQuadMassHi28_done {ch segW f L L1 : Nat} {acc : Int} (hle : L1 ≤ L) :
    runQuadMassHi28 ch segW (f + 1) L L1 acc = acc := by
  unfold runQuadMassHi28
  simp only [hle, ↓reduceIte]

def chQuadForBin (j : Nat) : Nat :=
  if j ≤ 244 then 16 else if j ≤ 268 then 64 else if j ≤ 290 then 256 else 512

def segWQuadForCh (ch : Nat) : Nat :=
  if ch == 16 then 131072 else if ch == 64 then 262144 else 524288

def certQuadMassHi28 (j : Nat) : Int :=
  let A := eps16 (j - 1)
  let B := eps16 j
  let L0 := (A + 1) / 2
  let L1 := (B + 1) / 2
  let ch := chQuadForBin j
  let sw := segWQuadForCh ch
  if L1 ≤ L0 then 0
  else runQuadMassHi28 ch sw ((L1 - L0) / sw + 2) L0 L1 0

theorem certQuadMassHi28_eq {j ch segW fuel L0 L1 : Nat} {res : Int}
    (hL0 : (eps16 (j - 1) + 1) / 2 = L0) (hL1 : (eps16 j + 1) / 2 = L1)
    (hch : chQuadForBin j = ch) (hsw : segWQuadForCh ch = segW)
    (hfuel : (L1 - L0) / segW + 2 = fuel) (hlt : L0 < L1)
    (hrun : runQuadMassHi28 ch segW fuel L0 L1 0 = res) :
    certQuadMassHi28 j = res := by
  unfold certQuadMassHi28
  have hnl : ¬ L1 ≤ L0 := by lia
  simp only [hL0, hL1, hch, hsw, hfuel, hnl, ↓reduceIte]
  exact hrun

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
