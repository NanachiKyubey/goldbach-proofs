import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init High-Precision (`P36 = 10^36`) Prime-Bin Mass Kernel (`Bins18MassCore.lean`)

Zero-Mathlib executable kernel computing certified `10^36`-scaled upper bounds on
`∑_{p ∈ (eps16 (j-1), eps16 j]} 1 / (p - 1)` for all elementary `1/16`-bins `j ∈ [147, 304]`
(`9 < u ≤ 19`, `p ∈ (9182, 178482300]`):
- `j ≤ 245` (`p ≤ 4.46M`): exact binary-tree scan (`scanExactTree` at `P36`, `65,536`-bit segs).
- `j ∈ [246, 304]` (`p ∈ (4.46M, 178.5M]`): wide-SWAR 16-bit moments (`wideMom16`) +
  in-place power-of-two lane folding (`foldK`) + binary-tree 4-term left-endpoint Taylor
  (`sumChunksTree`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

def P36 : Nat := 1000000000000000000000000000000000000
def SEG_W_EXACT18 : Nat := 65536

def repW (w nLanes pat : Nat) : Nat :=
  pat * (((1 <<< (w * nLanes)) - 1) / ((1 <<< w) - 1))

def pop16Wide (m55 m33 m0f m00ff : Nat) (x : Nat) : Nat :=
  let x := x - ((x >>> 1) &&& m55)
  let x := (x &&& m33) + ((x >>> 2) &&& m33)
  let x := (x + (x >>> 4)) &&& m0f
  (x + (x >>> 8)) &&& m00ff

structure WideMom where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  deriving Repr, DecidableEq

structure MassPN where
  p : Nat
  n : Nat
  deriving Repr, DecidableEq

def emptyMassPN : MassPN := ⟨0, 0⟩

def addMassPN (a b : MassPN) : MassPN := ⟨a.p + b.p, a.n + b.n⟩

def wideMom16 (nLanes : Nat) (pm : Nat) : WideMom :=
  let m55 := repW 16 nLanes 0x5555
  let m33 := repW 16 nLanes 0x3333
  let m0f := repW 16 nLanes 0x0f0f
  let m00ff := repW 16 nLanes 0x00ff
  let p := pop16Wide m55 m33 m0f m00ff
  let c0 := p pm
  let w0 := pm &&& repW 16 nLanes 0xaaaa
  let w1 := pm &&& repW 16 nLanes 0xcccc
  let w2 := pm &&& repW 16 nLanes 0xf0f0
  let w3 := pm &&& repW 16 nLanes 0xff00
  let b0 := p w0; let b1 := p w1; let b2 := p w2; let b3 := p w3
  let w01 := w0 &&& w1; let w02 := w0 &&& w2; let w03 := w0 &&& w3
  let w12 := w1 &&& w2; let w13 := w1 &&& w3; let w23 := w2 &&& w3
  let p01 := p w01; let p02 := p w02; let p03 := p w03
  let p12 := p w12; let p13 := p w13; let p23 := p w23
  let t012 := p (w01 &&& w2); let t013 := p (w01 &&& w3)
  let t023 := p (w02 &&& w3); let t123 := p (w12 &&& w3)
  let s1 := b0 + 2 * b1 + 4 * b2 + 8 * b3
  let s2 := b0 + 4 * b1 + 16 * b2 + 64 * b3
    + 4 * p01 + 8 * p02 + 16 * p03 + 16 * p12 + 32 * p13 + 64 * p23
  let s3 := b0 + 8 * b1 + 64 * b2 + 512 * b3
    + 18 * p01 + 60 * p02 + 216 * p03 + 144 * p12 + 480 * p13 + 1152 * p23
    + 48 * t012 + 96 * t013 + 192 * t023 + 384 * t123
  ⟨c0, s1, s2, s3⟩

def foldStep (w nPairs : Nat) (m : WideMom) : WideMom :=
  let loMask := repW (2 * w) nPairs ((1 <<< w) - 1)
  let a0 := m.s0 &&& loMask; let b0 := (m.s0 >>> w) &&& loMask
  let a1 := m.s1 &&& loMask; let b1 := (m.s1 >>> w) &&& loMask
  let a2 := m.s2 &&& loMask; let b2 := (m.s2 >>> w) &&& loMask
  let a3 := m.s3 &&& loMask; let b3 := (m.s3 >>> w) &&& loMask
  ⟨ a0 + b0
  , a1 + b1 + w * b0
  , a2 + b2 + (2 * w) * b1 + (w * w) * b0
  , a3 + b3 + (3 * w) * b2 + (3 * w * w) * b1 + (w * w * w) * b0 ⟩

def foldK : Nat → Nat → Nat → WideMom → WideMom
  | 0, _, _, m => m
  | k + 1, w, nLanes, m =>
    let nPairs := nLanes / 2
    foldK k (2 * w) nPairs (foldStep w nPairs m)

def sumChunksTree (ch : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → MassPN → MassPN
  | 0, L, s0, s1, s2, s3, acc =>
    if s0 == 0 then acc
    else
      let d0 := 2 * L
      let d0_2 := d0 * d0
      let d0_3 := d0_2 * d0
      let d0_5 := d0_3 * d0_2
      let t0 := ceilDivNat (s0 * P36) d0
      let t1 := (2 * s1 * P36) / d0_2
      let t2 := ceilDivNat (4 * s2 * P36) d0_3
      let t3 := (8 * (d0 - 2 * (ch - 1)) * s3 * P36) / d0_5
      ⟨acc.p + t0 + t2, acc.n + t1 + t3⟩
  | d + 1, L, s0, s1, s2, s3, acc =>
    if s0 == 0 then acc
    else
      let halfBits := ch <<< d
      let halfMask := (1 <<< halfBits) - 1
      let acc1 := sumChunksTree ch d L
        (s0 &&& halfMask) (s1 &&& halfMask) (s2 &&& halfMask) (s3 &&& halfMask) acc
      sumChunksTree ch d (L + halfBits)
        (s0 >>> halfBits) (s1 >>> halfBits) (s2 >>> halfBits) (s3 >>> halfBits) acc1

def scanExactTree : Nat → Nat → Nat → Nat → Nat
  | 0, L, pm, acc => if pm == 0 then acc else acc + ceilDivNat P36 (2 * L)
  | d + 1, L, pm, acc =>
    if pm == 0 then acc
    else
      let half := 1 <<< d
      let mask := (1 <<< half) - 1
      let acc1 := scanExactTree d L (pm &&& mask) acc
      scanExactTree d (L + half) (pm >>> half) acc1

def evalExactMassSeg (L0 W : Nat) : Nat :=
  scanExactTree 16 L0 (segPrimeMask L0 W) 0

def evalWideMassSeg (kFold logW L0 W : Nat) : MassPN :=
  let ch := 16 <<< kFold
  let nLanes16 := 1 <<< (logW - 4)
  let pm := segPrimeMask L0 W
  let m0 := wideMom16 nLanes16 pm
  let mf := foldK kFold 16 nLanes16 m0
  sumChunksTree ch (logW - 4 - kFold) L0 mf.s0 mf.s1 mf.s2 mf.s3 emptyMassPN

def kFoldForBin18 (j : Nat) : Nat :=
  if j <= 253 then 0
  else if j <= 263 then 1
  else if j <= 273 then 2
  else if j <= 283 then 3
  else if j <= 293 then 4
  else if j <= 300 then 5
  else 6

def logWForBin18 (j : Nat) : Nat :=
  if j <= 253 then 18
  else if j <= 293 then 19
  else 20

def runExactMassSegs : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, L, L1, acc =>
    if L1 <= L then acc
    else
      let W := min SEG_W_EXACT18 (L1 - L)
      runExactMassSegs fuel (L + W) L1 (acc + evalExactMassSeg L W)

def runWideMassSegs (kFold logW : Nat) : Nat → Nat → Nat → MassPN → MassPN
  | 0, _, _, acc => acc
  | fuel + 1, L, L1, acc =>
    if L1 <= L then acc
    else
      let segW := 1 <<< logW
      let W := min segW (L1 - L)
      runWideMassSegs kFold logW fuel (L + W) L1 (addMassPN acc (evalWideMassSeg kFold logW L W))

def certMass36 (j : Nat) : Nat :=
  let A := eps16 (j - 1)
  let B := eps16 j
  let L0 := (A + 1) / 2
  let L1 := (B + 1) / 2
  if L1 <= L0 then 0
  else if j <= 245 then
    let fuel := (L1 - L0) / SEG_W_EXACT18 + 2
    runExactMassSegs fuel L0 L1 0
  else
    let kFold := kFoldForBin18 j
    let logW := logWForBin18 j
    let segW := 1 <<< logW
    let fuel := (L1 - L0) / segW + 2
    let res := runWideMassSegs kFold logW fuel L0 L1 emptyMassPN
    res.p - res.n

def evalMassShardRange (lo hi : Nat) : List Nat :=
  let rec go (cur : Nat) : Nat → List Nat
    | 0 => []
    | n + 1 => certMass36 cur :: go (cur + 1) n
  if hi < lo then [] else go lo (hi - lo + 1)

theorem runExactMassSegs_step {fuel L L1 W acc s : Nat}
    (hlt : ¬ (L1 <= L))
    (hW : min SEG_W_EXACT18 (L1 - L) = W)
    (hs : evalExactMassSeg L W = s) :
    runExactMassSegs (fuel + 1) L L1 acc = runExactMassSegs fuel (L + W) L1 (acc + s) := by
  simp only [runExactMassSegs, hlt, ↓reduceIte, hW, hs]

theorem runExactMassSegs_done {fuel L L1 acc : Nat}
    (hle : L1 <= L) :
    runExactMassSegs (fuel + 1) L L1 acc = acc := by
  simp only [runExactMassSegs, hle, ↓reduceIte]

theorem runWideMassSegs_step {kFold logW fuel L L1 W : Nat} {acc s : MassPN}
    (hlt : ¬ (L1 <= L))
    (hW : min (1 <<< logW) (L1 - L) = W)
    (hs : evalWideMassSeg kFold logW L W = s) :
    runWideMassSegs kFold logW (fuel + 1) L L1 acc =
      runWideMassSegs kFold logW fuel (L + W) L1 (addMassPN acc s) := by
  simp only [runWideMassSegs, hlt, ↓reduceIte, hW, hs]

theorem runWideMassSegs_done {kFold logW fuel L L1 : Nat} {acc : MassPN}
    (hle : L1 <= L) :
    runWideMassSegs kFold logW (fuel + 1) L L1 acc = acc := by
  simp only [runWideMassSegs, hle, ↓reduceIte]

theorem certMass36_exact_eq {j fuel L0 L1 res : Nat}
    (hle : j <= 245)
    (hA : ¬ (L1 <= L0))
    (hL0 : (eps16 (j - 1) + 1) / 2 = L0)
    (hL1 : (eps16 j + 1) / 2 = L1)
    (hfuel : (L1 - L0) / SEG_W_EXACT18 + 2 = fuel)
    (hrun : runExactMassSegs fuel L0 L1 0 = res) :
    certMass36 j = res := by
  simp only [certMass36, hL0, hL1, hA, hle, ↓reduceIte, hfuel, hrun]

theorem certMass36_wide_eq {j kFold logW fuel L0 L1 : Nat} {ma : MassPN} {res : Nat}
    (hgt : ¬ (j <= 245))
    (hA : ¬ (L1 <= L0))
    (hkf : kFoldForBin18 j = kFold)
    (hlw : logWForBin18 j = logW)
    (hL0 : (eps16 (j - 1) + 1) / 2 = L0)
    (hL1 : (eps16 j + 1) / 2 = L1)
    (hfuel : (L1 - L0) / (1 <<< logW) + 2 = fuel)
    (hma : runWideMassSegs kFold logW fuel L0 L1 emptyMassPN = ma)
    (hsub : ma.p - ma.n = res) :
    certMass36 j = res := by
  simp only [certMass36, hL0, hL1, hA, hgt, ↓reduceIte, hkf, hlw, hfuel, hma, hsub]

theorem evalMassShardRange_go_cons {cur n x : Nat} {xs : List Nat}
    (hx : certMass36 cur = x) (hxs : evalMassShardRange.go (cur + 1) n = xs) :
    evalMassShardRange.go cur (n + 1) = x :: xs := by
  simp only [evalMassShardRange.go, hx, hxs]

theorem evalMassShardRange_of_go {lo hi : Nat} {xs : List Nat}
    (hle : ¬ (hi < lo)) (hgo : evalMassShardRange.go lo (hi - lo + 1) = xs) :
    evalMassShardRange lo hi = xs := by
  simp only [evalMassShardRange, hle, ↓reduceIte, hgo]

theorem evalMassShardRange_go_append (cur a b : Nat) :
    evalMassShardRange.go cur a ++ evalMassShardRange.go (cur + a) b =
      evalMassShardRange.go cur (a + b) := by
  induction a generalizing cur with
  | zero => simp only [evalMassShardRange.go, List.nil_append, Nat.zero_add, Nat.add_zero]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [evalMassShardRange.go, List.cons_append]
    congr 1
    have hstep : cur + 1 + a = cur + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
    rw [← hstep]
    exact ih (cur + 1)

theorem evalMassShardRange_append {a b c : Nat} (hab : a ≤ b) (hbc : b < c) :
    evalMassShardRange a b ++ evalMassShardRange (b + 1) c = evalMassShardRange a c := by
  have h1 : ¬ (b < a) := Nat.not_lt.mpr hab
  have h2 : ¬ (c < b + 1) := Nat.not_lt.mpr hbc
  have h3 : ¬ (c < a) := Nat.not_lt.mpr (Nat.le_trans hab (Nat.le_of_lt hbc))
  simp only [evalMassShardRange, h1, h2, h3, ↓reduceIte]
  have hcur : a + (b - a + 1) = b + 1 := by rw [← Nat.add_assoc, Nat.add_sub_of_le hab]
  have hlen : (b - a + 1) + (c - (b + 1) + 1) = c - a + 1 := by
    apply Nat.add_left_cancel (n := a)
    have hL : a + ((b - a + 1) + (c - (b + 1) + 1)) = c + 1 := by
      rw [← Nat.add_assoc, hcur, ← Nat.add_assoc, Nat.add_sub_of_le (Nat.succ_le_of_lt hbc)]
    have hR : a + (c - a + 1) = c + 1 := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_trans hab (Nat.le_of_lt hbc))]
    rw [hL, hR]
  have htmp := evalMassShardRange_go_append a (b - a + 1) (c - (b + 1) + 1); rw [hcur, hlen] at htmp; exact htmp

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
