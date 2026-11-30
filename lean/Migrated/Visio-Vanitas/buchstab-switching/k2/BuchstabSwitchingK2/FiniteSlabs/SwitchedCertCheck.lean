import BuchstabSwitchingK2.FiniteSlabs.CertTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Init Self-Verifying Checkers for Switched Finite-Slab Witnesses (`SwitchedCertCheck.lean`)

Zero-Mathlib (`Init` + `CertTypes` only) executable checkers designed for fast `decide +kernel`
verification (`0` `native_decide`, `0` `Float`, `0` `sorry`, `0` custom axioms) of EVERY
precomputed switched-side witness in `SharedData` and `Chunk01..18`:

1. **Exact 18-Digit Outward Arithmetic (`SW18`, `SwSci18`, `RatQ`)**:
   - `swExpPosLo20`, `expPosHi20`, `expNegLo18`, `expNegHi18`, `expPosHiSci18`: dyadic halving +
     16-term outward Taylor bounds at `10^22` internal precision.
   - `logPosLo18`, `logPosHi18`: exact power-of-two range reduction + 22-term outward `atanh`
     series at `10^22` precision (with `log 2` computed by the same `atanh(1/3)` evaluator).
   - `sqrtLo18`, `sqrtHi18`, `root4Hi18`: exact integer root bounds.
2. **Kernel Moment Checker (`checkKernelMomentsCert`)**:
   - Verifies `grids.betaMomentsSci`, `grids.linearMomentsSci`, and `grids.expThreeHalfDelta`
     directly against `betaKernelMoment_riemann_plus_tail` (`step = 1/64`, `n = 2048`),
     `linearKernelMoment_bounds` (`Δ = 1/1000`), and `exp(3/2000)`.
3. **Zero-Kernel Prime-Sum Envelope Checker (`checkEnvEntryCert`)**:
   - Verifies `(cSci, sSci, fSci)` in `EnvTab` across all three zero-bin modes (`fixed`, `wide`,
     `cumulative`), matching `trapezoid_primeSum_envelope_of_{binPartition,cumulativeBins}`.
4. **Mean-Square & Spacing Root Checker (`checkQrEntryCert`)**:
   - Verifies `QrRoots { q0, qh, r0, rh, rs0, rs1, e0, e1 }` in `QrTab` for sharp, tapered,
     spacing-optimized, and strip-decomposed middle/first prime windows.
5. **Switch-Group Metadata Checker (`checkSwNormCert`, `checkSwitchGroupMetaCert`)**:
   - Verifies `c.swNormSci`, `g.endHi`, `g.volumeRatioHi`, `g.sieveGapHi`,
     `g.{m0, mQuarter, mHalf, mThreeQuarter, m1}` (unfolded or folded head + Rosser bin DP),
     `g.smoothedMassHi`, and per-family `extraMainHi`.

All real mathematical soundness theorems (`check* = true → ...` in `ℝ`) are proved in
`SwitchedAnalyticBridge.lean`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

/-! ## Section 1: Pure-Init 18-Digit Outward Arithmetic & Transcendental Bounds -/

/-- High-precision internal fixed-point scale `10^18`. -/
def SW18 : Int := 1000000000000000000

/-- Natural-number form of `SW18 = 10^18`. -/
def SW18_NAT : Nat := 1000000000000000000

/-- 22-digit fixed-point scale `10^22` (`= SW_PREC`, used for tight harmonic/sqrt root bounds). -/
def SW22 : Int := 10000000000000000000000

/-- 28-digit fixed-point scale `10^28` (`= SCALE * SW18`, eliminating drift across 500-bin Rosser DP). -/
def SW28 : Int := 10000000000000000000000000000

/-- Natural-number form of `SW28 = 10^28`. -/
def SW28_NAT : Nat := 10000000000000000000000000000

/-- Mantissa ceiling `10^19` for normalized `SwSci18`. -/
def SWSCI18_HI : Int := 10000000000000000000

/-- Rescaling factor `SW18 / SCALE = 10^8`. -/
def SW18_TO_10 : Int := 100000000

/-- Internal Taylor/atanh precision `10^22`. -/
def SW_PREC : Nat := 10000000000000000000000

/-- Normalization ceiling `10^23` during dyadic squarings. -/
def SW_NORM_HI : Int := 100000000000000000000000

/-- Ceiling division on `Nat` (`d > 0`). -/
def swCeilDivN (n d : Nat) : Nat := (n + d - 1) / d

/-- Exact binary exponentiation `10^n` on `Int`. -/
def swPow10Int (n : Nat) : Int :=
  let rec go (fuel : Nat) (base acc : Int) (e : Nat) : Int :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if e == 0 then acc
      else if e % 2 == 1 then go f (base * base) (acc * base) (e / 2)
      else go f (base * base) acc (e / 2)
  go 64 10 1 n

/-- Exact rational `num / den` (`den > 0`), reduced on demand. -/
structure RatQ where
  num : Int
  den : Nat
  deriving DecidableEq, Repr, Inhabited

namespace RatQ

def ofNat (n : Nat) : RatQ := ⟨n, 1⟩
def ofInt (n : Int) : RatQ := ⟨n, 1⟩

def mkRed (n : Int) (d : Nat) : RatQ :=
  if d == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    if g ≤ 1 then ⟨n, d⟩ else ⟨n / (g : Int), d / g⟩

def add (a b : RatQ) : RatQ := mkRed (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
def sub (a b : RatQ) : RatQ := mkRed (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)
def mul (a b : RatQ) : RatQ := mkRed (a.num * b.num) (a.den * b.den)
def div (a b : RatQ) : RatQ :=
  if b.num > 0 then mkRed (a.num * (b.den : Int)) (a.den * b.num.toNat)
  else if b.num < 0 then mkRed (-a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else ⟨0, 1⟩

def le (a b : RatQ) : Bool := bleInt (a.num * (b.den : Int)) (b.num * (a.den : Int))
def lt (a b : RatQ) : Bool := bltInt (a.num * (b.den : Int)) (b.num * (a.den : Int))
def max (a b : RatQ) : RatQ := if le a b then b else a
def min (a b : RatQ) : RatQ := if le a b then a else b

def to18Lo (a : RatQ) : Int :=
  if a.den == 0 then 0 else (a.num * SW18) / (a.den : Int)

def to18Hi (a : RatQ) : Int :=
  if a.den == 0 then 0 else ceilDiv (a.num * SW18) (a.den : Int)

def isPos (a : RatQ) : Bool := bltInt 0 a.num && Nat.ble 1 a.den
def isNonneg (a : RatQ) : Bool := bleInt 0 a.num && Nat.ble 1 a.den

end RatQ

/-- Outward multiplication on nonnegative `SW18`-scaled integers: `⌈(a * b) / SW18⌉`. -/
def mulHi18 (a b : Int) : Int := ceilDiv (a * b) SW18

/-- Inward multiplication on nonnegative `SW18`-scaled integers: `⌊(a * b) / SW18⌋`. -/
def mulLo18 (a b : Int) : Int := (a * b) / SW18

/-- Outward division on `SW18`-scaled integers (`b > 0`): `⌈(a * SW18) / b⌉`. -/
def divHi18 (a b : Int) : Int := ceilDiv (a * SW18) b

/-- Inward division on `SW18`-scaled integers (`b > 0`): `⌊(a * SW18) / b⌋`. -/
def divLo18 (a b : Int) : Int := (a * SW18) / b

/-- Outward square root on nonnegative `SW18`-scaled integers: `√(x / SW18) ≤ sqrtHi18 x / SW18`. -/
def sqrtHi18 (x : Int) : Int :=
  if bleInt x 0 then 0
  else
    let prod := x.toNat * SW18_NAT
    let r := Nat.sqrt prod
    if r * r < prod then (r + 1 : Nat) else (r : Nat)

/-- Outward square root on nonnegative `SW22`-scaled integers: `√(x / SW22) ≤ sqrtHi22 x / SW22`. -/
def sqrtHi22 (x : Int) : Int :=
  if bleInt x 0 then 0
  else
    let prod := x.toNat * SW_PREC
    let r := Nat.sqrt prod
    if r * r < prod then (r + 1 : Nat) else (r : Nat)

/-- Outward multiplication on `SW22`-scaled integers: `⌈(a * b) / SW22⌉`. -/
def mulHi22 (a b : Int) : Int := ceilDiv (a * b) SW22

/-- Outward multiplication on `SW28`-scaled integers: `⌈(a * b) / SW28⌉`. -/
def mulHi28 (a b : Int) : Int := ceilDiv (a * b) SW28

/-- Outward division on `SW28`-scaled integers (`b > 0`): `⌈(a * SW28) / b⌉`. -/
def divHi28 (a b : Int) : Int := ceilDiv (a * SW28) b

/-- Inward square root on nonnegative `SW18`-scaled integers: `sqrtLo18 x / SW18 ≤ √(x / SW18)`. -/
def sqrtLo18 (x : Int) : Int :=
  if bleInt x 0 then 0
  else (Nat.sqrt (x.toNat * SW18_NAT) : Nat)

/-- High-precision outward base-10 upper bound `mant * 10^exp10` (`0 ≤ mant < 10^19`). -/
structure SwSci18 where
  mant  : Int
  exp10 : Int
  deriving DecidableEq, Repr, Inhabited

namespace SwSci18

def zero : SwSci18 := ⟨0, 0⟩
def one  : SwSci18 := ⟨SW18, -18⟩

def upLoop : Nat → Int → Int → SwSci18
  | 0, m, e => ⟨m, e⟩
  | f + 1, m, e => if bltInt m SW18 then upLoop f (m * 10) (e - 1) else ⟨m, e⟩

def downLoop : Nat → Int → Int → SwSci18
  | 0, m, e => ⟨m, e⟩
  | f + 1, m, e => if bleInt SWSCI18_HI m then downLoop f (ceilDiv m 10) (e + 1) else ⟨m, e⟩

def normPos (m e : Int) : SwSci18 :=
  if bleInt m 0 then zero
  else if bltInt m SW18 then upLoop 128 m e
  else if bleInt SWSCI18_HI m then downLoop 128 m e
  else ⟨m, e⟩

def ofNat (n : Nat) : SwSci18 := normPos n 0
def of18 (v : Int) : SwSci18 := normPos v (-18)
def ofSciHi (a : SciHi) : SwSci18 := normPos a.mant a.exp10

def mul (a b : SwSci18) : SwSci18 :=
  if a.mant == 0 || b.mant == 0 then zero
  else
    let prod := a.mant * b.mant
    let q := ceilDiv prod SW18
    if bleInt SWSCI18_HI q then ⟨ceilDiv q 10, a.exp10 + b.exp10 + 19⟩
    else ⟨q, a.exp10 + b.exp10 + 18⟩

def mulNat (c : Nat) (a : SwSci18) : SwSci18 :=
  if c == 0 || a.mant == 0 then zero else normPos ((c : Int) * a.mant) a.exp10

def divNatCeil (a : SwSci18) (d : Nat) : SwSci18 :=
  if a.mant == 0 || d == 0 then zero else normPos (ceilDiv (a.mant * SW18) (d : Int)) (a.exp10 - 18)

def addOrdered (am ae bm be : Int) : SwSci18 :=
  let diff := ae - be
  if bltInt 22 diff && bleInt bm SWSCI18_HI then ⟨am + 1, ae⟩
  else if bltInt 60 diff then
    -- Fallback when `bm` is huge: shift `am` down or do exact power when `diff ≤ 60`
    let p10 := swPow10Int 60
    let s := am + ceilDiv bm p10
    if bleInt SWSCI18_HI s then ⟨ceilDiv s 10, ae + 1⟩ else ⟨s, ae⟩
  else
    let dNat := diff.toNat
    let p10 := swPow10Int dNat
    let s := am + ceilDiv bm p10
    if bleInt SWSCI18_HI s then ⟨ceilDiv s 10, ae + 1⟩ else ⟨s, ae⟩

def add (a b : SwSci18) : SwSci18 :=
  if a.mant == 0 then b
  else if b.mant == 0 then a
  else if bleInt b.exp10 a.exp10 then addOrdered a.mant a.exp10 b.mant b.exp10
  else addOrdered b.mant b.exp10 a.mant a.exp10

/-- Outward upper bound on `max(0, a.val - lo18 / SW18)` (`lo18 ≥ 0`). -/
def sub18Lo (a : SwSci18) (lo18 : Int) : SwSci18 :=
  if bleInt a.mant 0 || bleInt lo18 0 then a
  else
    let diff := a.exp10 - (-18)
    if bleInt 0 diff then
      if bltInt 25 diff then a
      else
        let p10 := swPow10Int diff.toNat
        let subM := lo18 / p10  -- floor so `a.val - subM * 10^a.exp10 ≥ a.val - lo18 / SW18`
        if bleInt a.mant subM then zero else normPos (a.mant - subM) a.exp10
    else
      let negDiff := (-diff).toNat
      if Nat.ble 25 negDiff then zero
      else
        let p10 := swPow10Int negDiff
        let subM := lo18 * p10
        if bleInt a.mant subM then zero else normPos (a.mant - subM) a.exp10

/-- Outward square root `√(a.val) ≤ (sqrt a).val`. -/
def sqrt (a : SwSci18) : SwSci18 :=
  if bleInt a.mant 0 then zero
  else
    let (mEven, eHalf) :=
      if a.exp10 % 2 == 0 then (a.mant, a.exp10 / 2)
      else (a.mant * 10, (a.exp10 - 1) / 2)
    let prod := mEven.toNat * SW18_NAT
    let r := Nat.sqrt prod
    let rHi : Int := if r * r < prod then (r + 1 : Nat) else (r : Nat)
    normPos rHi (eHalf - 9)

/-- Exact comparison `a.val ≤ b.val` against a `CertTypes.SciHi`. -/
def leSciHi (a : SwSci18) (b : SciHi) : Bool :=
  if !b.isWF then false
  else if bleInt a.mant 0 then true
  else if bleInt b.mant 0 then false
  else
    let diff := a.exp10 - b.exp10
    if bleInt 0 diff then
      if bltInt 25 diff then false
      else bleInt (a.mant * swPow10Int diff.toNat) b.mant
    else
      let negDiff := -diff
      if bltInt 25 negDiff then bleInt a.mant SWSCI18_HI
      else bleInt a.mant (b.mant * swPow10Int negDiff.toNat)

/-- Exact comparison `a.val ≤ targetHi / SCALE` (`targetHi ≥ 0`). -/
def leScaleHi (a : SwSci18) (targetHi : Int) : Bool :=
  if bltInt targetHi 0 then false
  else if bleInt a.mant 0 then true
  else leSciHi a (SciHi.ofScaled12 targetHi)

/-- Exact comparison `v / SW18 ≤ b.val` for `v ≥ 0`. -/
def le18SciHi (v : Int) (b : SciHi) : Bool :=
  if bleInt v 0 then b.isWF else (of18 v).leSciHi b

/-- Exact comparison `a.val ≤ n` against a `Nat` (zero outward rounding on `n`). -/
def leNat (a : SwSci18) (n : Nat) : Bool :=
  if bleInt a.mant 0 then true
  else if bleInt 0 a.exp10 then
    let e := a.exp10.toNat
    if Nat.ble 200 e then false
    else bleInt (a.mant * swPow10Int e) (n : Int)
  else
    let d := (-a.exp10).toNat
    if Nat.ble 200 d then bleInt a.mant SWSCI18_HI && Nat.ble 1 n
    else bleInt a.mant ((n : Int) * swPow10Int d)

/-- Exact strict comparison `a.val < n` against a `Nat` (zero outward rounding on `n`). -/
def ltNat (a : SwSci18) (n : Nat) : Bool :=
  if bleInt a.mant 0 then 0 < n
  else if bleInt 0 a.exp10 then
    let e := a.exp10.toNat
    if Nat.ble 200 e then false
    else bltInt (a.mant * swPow10Int e) (n : Int)
  else
    let d := (-a.exp10).toNat
    if Nat.ble 200 d then bleInt a.mant SWSCI18_HI && Nat.ble 1 n
    else bltInt a.mant ((n : Int) * swPow10Int d)

/-- Exact comparison `v / SW18 ≤ targetHi / SCALE`. -/
def le18ScaleHi (v targetHi : Int) : Bool :=
  bleInt (ceilDiv v SW18_TO_10) targetHi

end SwSci18

/-! ### Certified Dyadic-Taylor Exponential (`swExpPosLo20` & `expPosHi20`) -/

def swExpHalvings : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, k => k
  | f + 1, num, den2k, k =>
    if Nat.ble (16 * num) den2k then k
    else swExpHalvings f num (2 * den2k) (k + 1)

def swExpTaylorLo : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | f + 1, j, num, den2k, term, acc =>
    let nextTerm := (term * num) / (den2k * j)
    swExpTaylorLo f (j + 1) num den2k nextTerm (acc + nextTerm)

def swExpTaylorHi : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, term, acc => (term, acc)
  | f + 1, j, num, den2k, term, acc =>
    let nextTerm := swCeilDivN (term * num) (den2k * j)
    swExpTaylorHi f (j + 1) num den2k nextTerm (acc + nextTerm)

def swDownFloor : Nat → Int → Int → Int × Int
  | 0, m, e => (m, e)
  | f + 1, m, e => if bleInt SW_NORM_HI m then swDownFloor f (m / 10) (e + 1) else (m, e)

def swDownCeil : Nat → Int → Int → Int × Int
  | 0, m, e => (m, e)
  | f + 1, m, e => if bleInt SW_NORM_HI m then swDownCeil f (ceilDiv m 10) (e + 1) else (m, e)

def swSquareLo : Nat → Int → Int → Int × Int
  | 0, m, e => (m, e)
  | k + 1, m, e =>
    let (m', e') := swDownFloor 64 (m * m) (2 * e)
    swSquareLo k m' e'

def swSquareHi : Nat → Int → Int → Int × Int
  | 0, m, e => (m, e)
  | k + 1, m, e =>
    let (m', e') := swDownCeil 64 (m * m) (2 * e)
    swSquareHi k m' e'

/-- Certified lower bound `m * 10^e ≤ exp(num / den)` (`den > 0`). -/
def swExpPosLo20 (num den : Nat) : Int × Int :=
  if den == 0 then (0, 0)
  else if num == 0 then ((SW_PREC : Int), -22)
  else
    let k := swExpHalvings 64 num den 0
    let den2k := den * (2 ^ k)
    let base := swExpTaylorLo 16 1 num den2k SW_PREC SW_PREC
    swSquareLo k (base : Int) (-22)

/-- Certified upper bound `exp(num / den) ≤ m * 10^e` (`den > 0`). -/
def expPosHi20 (num den : Nat) : Int × Int :=
  if den == 0 then (0, 0)
  else if num == 0 then ((SW_PREC : Int), -22)
  else
    let k := swExpHalvings 64 num den 0
    let den2k := den * (2 ^ k)
    let (lastTerm, sumTerms) := swExpTaylorHi 16 1 num den2k SW_PREC SW_PREC
    let rem := swCeilDivN (lastTerm * num * 18) (den2k * 17 * 17)
    swSquareHi k ((sumTerms + rem : Nat) : Int) (-22)

/-- Certified `SwSci18` upper bound for `exp(num / den)`. -/
def expPosHiSci18 (num den : Nat) : SwSci18 :=
  let (m, e) := expPosHi20 num den
  SwSci18.normPos m e

/-- Certified `SwSci18` upper bound for `exp(-num / den)`. -/
def expNegHiSci18 (num den : Nat) : SwSci18 :=
  let (mLo, eLo) := swExpPosLo20 num den
  if bleInt mLo 0 then SwSci18.one
  else SwSci18.normPos (ceilDiv ((SW_PREC : Int) * SW18) mLo) (-eLo - 40)

/-- Certified `SW18` upper bound for `exp(-num / den)` (`≤ 1`). -/
def expNegHi18 (num den : Nat) : Int :=
  let (mLo, eLo) := swExpPosLo20 num den
  if bleInt mLo 0 then SW18
  else if bleInt eLo 0 then
    let p := (-eLo).toNat
    if Nat.ble 80 p then SW18
    else ceilDiv (SW18 * swPow10Int p) mLo
  else
    let p := eLo.toNat
    if Nat.ble 40 p then 1
    else ceilDiv SW18 (mLo * swPow10Int p)

/-- Certified `SW22` upper bound for `exp(-num / den)` (`≤ 1`). -/
def expNegHi22 (num den : Nat) : Int :=
  let (mLo, eLo) := swExpPosLo20 num den
  if bleInt mLo 0 then SW22
  else if bleInt eLo 0 then
    let p := (-eLo).toNat
    if Nat.ble 80 p then SW22
    else ceilDiv (SW22 * swPow10Int p) mLo
  else
    let p := eLo.toNat
    if Nat.ble 44 p then 1
    else ceilDiv SW22 (mLo * swPow10Int p)

/-- Certified `SW28` upper bound for `exp(num / den)` when `exp(num/den)` is moderate. -/
def expPosHi28 (num den : Nat) : Int :=
  let (m, e) := expPosHi20 num den
  let shift := e + 28
  if bleInt 0 shift then m * swPow10Int shift.toNat
  else ceilDiv m (swPow10Int (-shift).toNat)

/-- Certified `SW18` lower bound for `exp(-num / den)` (`≥ 0`). -/
def expNegLo18 (num den : Nat) : Int :=
  let (mHi, eHi) := expPosHi20 num den
  if bleInt mHi 0 then 0
  else if bleInt eHi 0 then
    let p := (-eHi).toNat
    if Nat.ble 80 p then 0
    else (SW18 * swPow10Int p) / mHi
  else
    let p := eHi.toNat
    if Nat.ble 40 p then 0
    else SW18 / (mHi * swPow10Int p)

/-- Certified `SW18` upper bound for `exp(num / den)` when `exp(num/den)` fits comfortably. -/
def expPosHi18 (num den : Nat) : Int :=
  let (m, e) := expPosHi20 num den
  let shift := e + 18
  if bleInt 0 shift then m * swPow10Int shift.toNat
  else ceilDiv m (swPow10Int (-shift).toNat)

/-- Certified `SW18` lower bound for `exp(num / den)`. -/
def expPosLo18 (num den : Nat) : Int :=
  let (m, e) := swExpPosLo20 num den
  let shift := e + 18
  if bleInt 0 shift then m * swPow10Int shift.toNat
  else m / swPow10Int (-shift).toNat

/-- Check `(rNum / rDen) * exp(-eNum / eDen) ≤ target.val` cleanly via `swExpPosLo20`. -/
def checkSwRatExpNegLeSci (rNum rDen eNum eDen : Nat) (target : SciHi) : Bool :=
  if rDen == 0 || eDen == 0 || !target.isWF then false
  else if rNum == 0 then true
  else if bleInt target.mant 0 then false
  else
    let (mLo, eLo) := swExpPosLo20 eNum eDen
    if bleInt mLo 0 then false
    else
      let eTot := target.exp10 + eLo
      let lhs := (rNum : Int)
      let rhsBase := (rDen : Int) * target.mant * mLo
      if bleInt 0 eTot then
        if bltInt 200 eTot then bleInt lhs (rhsBase * swPow10Int 200)
        else bleInt lhs (rhsBase * swPow10Int eTot.toNat)
      else
        let negE := (-eTot).toNat
        if Nat.ble 200 negE then false
        else bleInt (lhs * swPow10Int negE) rhsBase

/-- Check `(rNum / rDen) * exp(eNum / eDen) ≤ target.val` cleanly via `expPosHi20`. -/
def checkSwRatExpPosLeSci (rNum rDen eNum eDen : Nat) (target : SciHi) : Bool :=
  if rDen == 0 || eDen == 0 || !target.isWF then false
  else if rNum == 0 then true
  else if bleInt target.mant 0 then false
  else
    let (mHi, eHi) := expPosHi20 eNum eDen
    let lhsBase := (rNum : Int) * mHi
    let rhsBase := (rDen : Int) * target.mant
    let diff := eHi - target.exp10
    if bleInt 0 diff then
      if bltInt 200 diff then false
      else bleInt (lhsBase * swPow10Int diff.toNat) rhsBase
    else
      let negD := (-diff).toNat
      if Nat.ble 200 negD then bleInt lhsBase (rhsBase * swPow10Int 200)
      else bleInt lhsBase (rhsBase * swPow10Int negD)

/-! ### Certified `atanh`-Series Logarithm (`logPosLo18` & `logPosHi18`) -/

def swAtanh2LoLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | f + 1, j, u, w, pwr, acc =>
    let term := pwr / (2 * j + 1)
    let nextPwr := (pwr * u * u) / (w * w)
    swAtanh2LoLoop f (j + 1) u w nextPwr (acc + term)

def swAtanh2HiLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, pwr, acc => (pwr, acc)
  | f + 1, j, u, w, pwr, acc =>
    let term := swCeilDivN pwr (2 * j + 1)
    let nextPwr := swCeilDivN (pwr * u * u) (w * w)
    swAtanh2HiLoop f (j + 1) u w nextPwr (acc + term)

/-- Certified `10^22`-scaled lower bound on `2 * atanh(u / w) = log((w + u) / (w - u))` for `0 ≤ u < w`, `3 * u ≤ w`. -/
def atanh2Lo22 (u w : Nat) : Nat :=
  if w == 0 || u == 0 then 0
  else
    let p0 := (2 * SW_PREC * u) / w
    swAtanh2LoLoop 22 0 u w p0 0

/-- Certified `10^22`-scaled upper bound on `2 * atanh(u / w) = log((w + u) / (w - u))` for `0 ≤ u < w`, `3 * u ≤ w`. -/
def atanh2Hi22 (u w : Nat) : Nat :=
  if w == 0 || u == 0 then 0
  else
    let p0 := swCeilDivN (2 * SW_PREC * u) w
    let (pEnd, sumTerms) := swAtanh2HiLoop 22 0 u w p0 0
    -- Remaining tail `≤ pEnd * (9 / 8) / 45 = pEnd / 40` since `u / w ≤ 1/3`
    sumTerms + swCeilDivN pEnd 40

/-- Certified `10^22`-scaled bounds on `log 2 = 2 * atanh(1 / 3)`. -/
def LOG2_LO22 : Nat := atanh2Lo22 1 3
def LOG2_HI22 : Nat := atanh2Hi22 1 3

/-- Find `k` such that `den * 2^k ≤ num < den * 2^(k+1)` (for `num ≥ den > 0`). -/
def swLog2Floor : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, d2k, k => (d2k, k)
  | f + 1, num, d2k, k =>
    if Nat.ble (2 * d2k) num then swLog2Floor f num (2 * d2k) (k + 1)
    else (d2k, k)

/-- Certified `SW18` lower bound on `log(num / den)` for `num ≥ den > 0`. -/
def logPosLo18 (num den : Nat) : Int :=
  if den == 0 || num ≤ den then 0
  else
    let (d2k, k) := swLog2Floor 1024 num den 0
    let u := num - d2k
    let w := num + d2k
    let val22 := k * LOG2_LO22 + atanh2Lo22 u w
    ((val22 / 10000 : Nat) : Int)

/-- Certified `SW22` upper bound on `log(num / den)` for `num ≥ den > 0`. -/
def logPosHi22 (num den : Nat) : Int :=
  if den == 0 || num ≤ den then 0
  else
    let (d2k, k) := swLog2Floor 1024 num den 0
    let u := num - d2k
    let w := num + d2k
    ((k * LOG2_HI22 + atanh2Hi22 u w : Nat) : Int)

/-- Certified `SW18` upper bound on `log(num / den)` for `num ≥ den > 0`. -/
def logPosHi18 (num den : Nat) : Int :=
  if den == 0 || num ≤ den then 0
  else
    let (d2k, k) := swLog2Floor 1024 num den 0
    let u := num - d2k
    let w := num + d2k
    let val22 := k * LOG2_HI22 + atanh2Hi22 u w
    ((swCeilDivN val22 10000 : Nat) : Int)

/-- Certified `SW22` upper bound on `log(a / b)` for positive `RatQ` with `a ≥ b`. -/
def logRatHi22 (a b : RatQ) : Int :=
  if !a.isPos || !b.isPos then 0
  else logPosHi22 (a.num.toNat * b.den) (a.den * b.num.toNat)

/-- Certified `SW18` lower bound on `log(a / b)` for positive `RatQ` with `a ≥ b`. -/
def logRatLo18 (a b : RatQ) : Int :=
  if !a.isPos || !b.isPos then 0
  else logPosLo18 (a.num.toNat * b.den) (a.den * b.num.toNat)

/-- Certified `SW18` upper bound on `log(a / b)` for positive `RatQ` with `a ≥ b`. -/
def logRatHi18 (a b : RatQ) : Int :=
  if !a.isPos || !b.isPos then 0
  else logPosHi18 (a.num.toNat * b.den) (a.den * b.num.toNat)

/-! ## Section 2: Prime-Distribution & Window Evaluators (`SW18` / `SW22` Outward) -/

/-- Outward `SW22` bound on `log_pnt_error(t) = (3 / 25) * t * exp(-t / 2)` for `t > 0`. -/
def logPntErrHi22 (t : RatQ) : Int :=
  if !t.isPos then 0
  else
    let coeff := ceilDiv (3 * t.num * SW22) (25 * (t.den : Int))
    mulHi22 coeff (expNegHi22 t.num.toNat (2 * t.den))

/-- Outward `SW22` bound on `harmonic_bin_error(a, b)` matching `verify_42p83_to_661.py` lines 199–206. -/
def harmonicBinErrHi22 (a b : RatQ) : Int :=
  let ep := logPntErrHi22 a + logPntErrHi22 b
  if RatQ.le (RatQ.ofNat 8) a then
    let eA := expNegHi22 a.num.toNat (2 * a.den)
    let eB := expNegHi22 b.num.toNat (2 * b.den)
    let a22 := ceilDiv (a.num * SW22) (a.den : Int)
    let b22 := ceilDiv (b.num * SW22) (b.den : Int)
    let diffQ := (b.sub a).mul (a.add (RatQ.ofNat 1))
    let d22 := ceilDiv (diffQ.num * SW22) (diffQ.den : Int)
    let integ := mulHi22 d22 eA
    let th := ceilDiv (mulHi22 a22 eA + mulHi22 b22 eB + integ) 25
    if bleInt ep th then ep else th
  else ep

/-- Outward `SW22` upper bound on `harmonics(a, b) = log(b / a) + harmonic_bin_error(a, b)` (`3.2 ≤ a ≤ b`). -/
def harmonicsHi22 (a b : RatQ) : Int :=
  if !RatQ.le a b then 0
  else logRatHi22 b a + harmonicBinErrHi22 a b

/-- Outward `SW18` bound on `log_pnt_error(t) = (3 / 25) * t * exp(-t / 2)` for `t > 0`. -/
def logPntErrHi18 (t : RatQ) : Int :=
  if !t.isPos then 0
  else
    let coeff := ceilDiv (3 * t.num * SW18) (25 * (t.den : Int))
    mulHi18 coeff (expNegHi18 t.num.toNat (2 * t.den))

/-- Outward `SW18` bound on `harmonic_bin_error(a, b)` matching `verify_42p83_to_661.py` lines 199–206. -/
def harmonicBinErrHi18 (a b : RatQ) : Int :=
  let ep := logPntErrHi18 a + logPntErrHi18 b
  if RatQ.le (RatQ.ofNat 8) a then
    let eA := expNegHi18 a.num.toNat (2 * a.den)
    let eB := expNegHi18 b.num.toNat (2 * b.den)
    let integ := mulHi18 ((b.sub a).mul (a.add (RatQ.ofNat 1))).to18Hi eA
    let th := ceilDiv (mulHi18 a.to18Hi eA + mulHi18 b.to18Hi eB + integ) 25
    if bleInt ep th then ep else th
  else ep

/-- Outward `SW18` upper bound on `harmonics(a, b) = log(b / a) + harmonic_bin_error(a, b)` (`3.2 ≤ a ≤ b`). -/
def harmonicsHi18 (a b : RatQ) : Int :=
  if !RatQ.le a b then 0
  else logRatHi18 b a + harmonicBinErrHi18 a b

/-- Outward `SW18` upper bound on `windowIntegral a b wLo wHi`, matching `window_integral`. -/
def windowIntegralHi18 (a b wLo wHi : RatQ) : Int :=
  let lo := a.sub wLo
  let hi := b.add wHi
  if !lo.isPos || !a.isPos || !b.isPos || !wLo.isPos || !wHi.isPos then 0
  else
    let t1 := logRatHi18 b a
    let t2 := mulHi18 (hi.div wHi).to18Hi (logRatHi18 hi b)
    let t3 := mulLo18 (lo.div wLo).to18Lo (logRatLo18 a lo)
    let area := t1 + t2 - t3
    let fallback := logRatHi18 hi lo
    let res := if bleInt area fallback then area else fallback
    if bleInt 0 res then res else 0

/-- Outward `SW18` upper bound on `higherPrimePowerFeeReal(lo)` matching `verify_42p83_to_661.py` lines 1409–1421. -/
def higherPrimePowerFeeHi18 (lo : RatQ) : Int :=
  let log2Lo := ((LOG2_LO22 / 10000 : Nat) : Int)
  let log2Rat : RatQ := ⟨log2Lo, SW18_NAT⟩
  let rec loop : Nat → Nat → Int → Int
    | 0, _, acc => acc
    | f + 1, k, acc =>
      let startQ := RatQ.max (lo.div (RatQ.ofNat k)) log2Rat
      -- `half = k / 2`, `half - 1 = (k - 2) / 2`
      let e1 := expNegHi18 (k * startQ.num.toNat) (2 * startQ.den)
      let e2 := expNegHi18 ((k - 2) * startQ.num.toNat) (2 * startQ.den)
      let term := ceilDiv (e1 + ceilDiv (2 * e2) ((k - 2 : Nat) : Int)) (k : Int)
      loop f (k + 1) (acc + term)
  let body := loop 22 3 0
  -- Tail: `(1 + 2 / (25/2 - 1)) * exp(-(25/2) * log 2) / (25 * (1 - exp(-log 2 / 2)))`
  -- Note `1 + 2 / (23/2) = 27 / 23`, `exp(-(25/2) * log 2) = 2^(-25/2)`, `exp(-log 2 / 2) = 2^(-1/2)`
  let e25 := expNegHi18 (25 * log2Lo.toNat) (2 * SW18_NAT)
  let ratioHi := expNegHi18 log2Lo.toNat (2 * SW18_NAT)
  let oneMinusRatioLo := SW18 - ratioHi
  let tail :=
    if bleInt oneMinusRatioLo 0 then SW18
    else ceilDiv (27 * e25 * SW18) (23 * 25 * oneMinusRatioLo)
  body + tail

/-- Outward `SW18` upper bound on `clampedGAlpha α` matching `zero_count_constant(α)` (`end = 64`). -/
def clampedGAlphaHi18 (α : RatQ) : Int :=
  let σ := α.add ⟨1, 2⟩
  let δ := σ.sub (RatQ.ofNat 1)
  if !δ.isPos then SW18 * 100
  else
    let rec sumLoop : Nat → Nat → Int → Int → Int × Int
      | 0, _, zLo, mdHi => (zLo, mdHi)
      | f + 1, n, zLo, mdHi =>
        let lnLo := logPosLo18 n 1
        let lnHi := logPosHi18 n 1
        let wLo := expNegLo18 (σ.num.toNat * lnHi.toNat) (σ.den * SW18_NAT)
        let wHi := expNegHi18 (σ.num.toNat * lnLo.toNat) (σ.den * SW18_NAT)
        sumLoop f (n + 1) (zLo + wLo) (mdHi + mulHi18 wHi lnHi)
    let (zPart, mdPart) := sumLoop 63 2 SW18 0
    let ln65Hi := logPosHi18 65 1
    let ln64Lo := logPosLo18 64 1
    let ln64Hi := logPosHi18 64 1
    let zTailLo := divLo18 (expNegLo18 (δ.num.toNat * ln65Hi.toNat) (δ.den * SW18_NAT)) δ.to18Hi
    let zetaLo := zPart + zTailLo
    let mdTailFac := divHi18 ln64Hi δ.to18Lo + divHi18 SW18 (mulLo18 δ.to18Lo δ.to18Lo)
    let mdTailHi := mulHi18 (expNegHi18 (δ.num.toNat * ln64Lo.toNat) (δ.den * SW18_NAT)) mdTailFac
    let minusDerivHi := mdPart + mdTailHi
    if bleInt zetaLo 0 then SW18 * 100
    else
      let dirichletHi := divHi18 minusDerivHi zetaLo
      let digammaHi := ceilDiv (SW18 * (σ.den : Int) * (σ.den : Int)) (6 * σ.num * σ.num)
      let rawHi := 2 * (dirichletHi + digammaHi) - logPosLo18 628 100
      if bleInt 0 rawHi then rawHi else 0

/-- Outward `SW18` bounds `(lo, hi)` on `normalized_prime_power(t, power)` (`t ≥ 8`, `power ≥ 1`). -/
def normPrimePowerBounds18 (t : RatQ) (power : Nat) : Int × Int :=
  let d := t.mul (RatQ.ofNat (power + 1))
  let d2 := d.mul d
  let d4 := d2.mul d2
  let commonQ := ((RatQ.ofNat 1).add ((RatQ.ofNat 1).div d)).add ((RatQ.ofNat 2).div d2) |>.div d
  let mainLo := (commonQ.add ((RatQ.ofNat 6).div d4)).to18Lo
  let mainHi := (commonQ.add ((RatQ.ofNat 8).div d4)).to18Hi
  let fac := (RatQ.ofNat 1).add ⟨(2 * power : Int), 2 * power + 1⟩
  let err1 := mulHi18 ((fac.mul t).div (RatQ.ofNat 25)).to18Hi (expNegHi18 t.num.toNat (2 * t.den))
  let tSub8 := t.sub (RatQ.ofNat 8)
  let err2 :=
    if tSub8.isNonneg then 2 * expNegHi18 ((power + 1) * tSub8.num.toNat) tSub8.den
    else 2 * SW18
  let err := err1 + err2
  (if bleInt err mainLo then mainLo - err else 0, mainHi + err)

/-- Outward `SW18` upper bound on `beta_moment_upper(t, b, terms)`. -/
def betaMomentUpper18 (t b : RatQ) (terms : Nat) : Int :=
  let (_, p1Hi) := normPrimePowerBounds18 t 1
  let (p2Lo, _) := normPrimePowerBounds18 t 2
  let rec loop : Nat → Nat → Int → Int
    | 0, _, acc => acc
    | f + 1, j, acc =>
      let (lLo, _) := normPrimePowerBounds18 t (j + 1)
      let (_, rHi) := normPrimePowerBounds18 t (j + 2)
      let diff := rHi - lLo
      let denom18 := (b.mul (RatQ.ofNat j)).to18Lo
      let addTerm :=
        if bleInt 0 diff then divHi18 diff denom18
        else -(divLo18 (-diff) (b.mul (RatQ.ofNat j)).to18Hi)
      loop f (j + 1) (acc + addTerm)
  let res := loop terms 1 (p1Hi - p2Lo)
  if bleInt 0 res then res else 0

/-- Outward `SW18` lower bound on `beta_prefix_lower(r, uLo, uHi, b, terms)`. -/
def betaPrefixLower18 (r uLo uHi b : RatQ) (terms : Nat) : Int :=
  let (p1Lo, _) := normPrimePowerBounds18 r 1
  let (_, p2Hi) := normPrimePowerBounds18 r 2
  let evalEnd (u : RatQ) : Int :=
    let diff := u.sub r
    if !diff.isNonneg then 0
    else
      let xLo := expNegLo18 diff.num.toNat diff.den
      let xHi := expNegHi18 diff.num.toNat diff.den
      let inner := p1Lo - mulHi18 xHi p2Hi
      if bleInt inner 0 then 0
      else mulLo18 (mulLo18 xLo xLo) inner
  let e1 := evalEnd uLo
  let e2 := evalEnd uHi
  let lo := if bleInt e1 e2 then e1 else e2
  let rec hSum : Nat → Nat → RatQ → RatQ
    | 0, _, acc => acc
    | f + 1, j, acc => hSum f (j + 1) (acc.add ⟨1, j⟩)
  let factorQ := (RatQ.ofNat 1).sub ((hSum terms 1 (RatQ.ofNat 0)).div b)
  let facLo := factorQ.to18Lo
  if bleInt lo 0 || bleInt facLo 0 then 0
  else mulLo18 lo facLo

/-- Outward `SW18` lower bound on `prime_moment_floor(t)` (`t ≥ 8`). -/
def primeMomentFloor18 (t : RatQ) : Int :=
  let t2 := t.mul t
  let halfQ : RatQ := ⟨1, 2⟩
  let mainQ := (((RatQ.ofNat 1).add (halfQ.div t)).add (halfQ.div t2)).div (t.mul (RatQ.ofNat 2))
  let err1 := mulHi18 (t.div (RatQ.ofNat 15)).to18Hi (expNegHi18 t.num.toNat (2 * t.den))
  let err2 := 8000000 * expNegHi18 (2 * t.num.toNat) t.den
  let val := mainQ.to18Lo - err1 - err2
  if bleInt 0 val then val else 0

/-- Outward `SW22` upper bound on `coeff * exp(-num / den)` using scientific `swExpPosLo20`
    (avoids losing precision when `exp(-num / den) ≪ 10^-18` while `coeff` is large, e.g. `8000000`). -/
def mulExpNegHi22 (coeff : Nat) (num den : Nat) : Int :=
  if coeff == 0 || den == 0 then 0
  else
    let (mLo, eLo) := swExpPosLo20 num den
    if bleInt mLo 0 then (coeff : Int) * SW22
    else if bleInt 0 eLo then
      if bltInt 200 eLo then 1
      else ceilDiv ((coeff : Int) * SW22) (mLo * swPow10Int eLo.toNat)
    else
      let negE := (-eLo).toNat
      if 200 ≤ negE then (coeff : Int) * SW22
      else ceilDiv ((coeff : Int) * SW22 * swPow10Int negE) mLo

/-- Outward `SW22` upper bound on `prime_moment_ceiling(t)` (`t ≥ 8`). -/
def primeMomentCeiling22 (t : RatQ) : Int :=
  let t2 := t.mul t
  let halfQ : RatQ := ⟨1, 2⟩
  let c13Q : RatQ := ⟨13, 20⟩
  let mainQ := (((RatQ.ofNat 1).add (halfQ.div t)).add (c13Q.div t2)).div (t.mul (RatQ.ofNat 2))
  let main22 := ceilDiv (mainQ.num * SW22) (mainQ.den : Int)
  let t15Q := t.div (RatQ.ofNat 15)
  let t15_22 := ceilDiv (t15Q.num * SW22) (t15Q.den : Int)
  let err1 := mulHi22 t15_22 (expNegHi22 t.num.toNat (2 * t.den))
  let err2 := mulExpNegHi22 8000000 (2 * t.num.toNat) t.den
  main22 + err1 + err2

/-- Outward `SW18` upper bound on `prime_moment_ceiling(t)` (`t ≥ 8`). -/
def primeMomentCeiling18 (t : RatQ) : Int :=
  ceilDiv (primeMomentCeiling22 t) 10000

/-- Exact rational `beta_log_mellin_bound(b, terms)` matching `MellinSpectral.betaLogMellinBound`. -/
def betaLogMellinBoundQ (b : RatQ) (terms : Nat) : RatQ :=
  let rec hSum : Nat → Nat → RatQ → RatQ
    | 0, _, acc => acc
    | f + 1, j, acc => hSum f (j + 1) (acc.add ⟨1, j⟩)
  let total := (hSum terms 1 (RatQ.ofNat 0)).div b
  if terms > 4 then (RatQ.ofNat 1).add total
  else
    let rec dSum : Nat → Nat → RatQ → RatQ
      | 0, _, acc => acc
      | f + 1, j, acc => dSum f (j + 1) (acc.add ⟨15, (2 * j + 3) * (2 * j + 5) * j⟩)
    let disc := dSum terms 1 (RatQ.ofNat 0)
    (RatQ.ofNat 1).sub ((((RatQ.ofNat 1).sub (total.div (RatQ.ofNat 2))).mul disc).div b)

/-! ## Section 3: Kernel Moment Checker (`checkKernelMomentsCert`) -/

/-- Riemann-sum accumulator for quadratic Beta Mellin kernel moments (`step = 1/64`, `n = 2048`, `E = 32`).
    Kept as a top-level definition so soundness proofs never reduce 2048 iterations via WHNF. -/
def swBetaLoop : Nat → Nat → Int → Int → Int → Int × Int × Int
  | 0, _, m0, m1, m2 => (m0, m1, m2)
  | f + 1, j, m0, m1, m2 =>
    let j2 := j * j
    let pInt := (j2 + 9216) * (j2 + 25600)
    -- Floor integer sqrt of `pInt * 10^24` gives 12 extra digits beyond exact `j^2`
    let rLo := Nat.sqrt (pInt * 1000000000000000000000000)
    -- `mass = 64 / √pInt ≤ ceil(64 * 10^12 * SW18 / rLo)`
    let mass := ceilDiv ((64 * 1000000000000 : Int) * SW18) (rLo : Int)
    let freq := logPosHi18 (256 + j + 1) 64
    let mf := mulHi18 mass freq
    let mf2 := mulHi18 mf freq
    swBetaLoop f (j + 1) (m0 + mass) (m1 + mf) (m2 + mf2)

/-- Exact outward verification of `grids.betaMomentsSci`, `grids.linearMomentsSci`, and
    `grids.expThreeHalfDelta` matching `betaKernelMoment_riemann_plus_tail` (`n = 2048, step = 1/64`)
    and `linearKernelMoment_bounds` (`Δ = 1/1000`). -/
def checkKernelMomentsCert (grids : SharedPrimeGrids) : Bool :=
  -- 1. `exp(3/2000) ≤ grids.expThreeHalfDelta`
  let okExp := checkSwRatExpPosLeSci 1 1 3 2000 grids.expThreeHalfDelta
  -- 2. Linear Mellin kernel moments at `far = 2000`
  let lf := logPosHi18 2000 1
  let l5 := logPosHi18 5 1
  let lf2 := mulHi18 lf lf
  let lf3 := mulHi18 lf2 lf
  let l52 := mulHi18 l5 l5
  let lm0 := ceilDiv (5 * SW18) 3 + lf
  let middle1 := ceilDiv lf2 2 + ceilDiv (4 * 1999 * SW18) 2000
  let lm1 := ceilDiv (2 * l5) 3 + middle1 + lf + SW18 + ceilDiv (2 * SW18) 2000
  let middle2 := ceilDiv lf3 3 + 16 * SW18
  let high2 := lf2 + 2 * lf + 2 * SW18 + ceilDiv (4 * lf + 2 * SW18) 2000 +
    ceilDiv (16 * SW18) (3 * 2000 * 2000)
  let lm2 := ceilDiv (2 * l52) 3 + middle2 + high2
  let okLin :=
    SwSci18.le18SciHi lm0 grids.linearMomentsSci.1 &&
    SwSci18.le18SciHi lm1 grids.linearMomentsSci.2.1 &&
    SwSci18.le18SciHi lm2 grids.linearMomentsSci.2.2
  -- 3. Quadratic Beta Mellin kernel moments (`step = 1/64`, `n = 2048`, `E = 32`)
  let (r0, r1, r2) := swBetaLoop 2048 0 0 0 0
  let ell := logPosHi18 32 1
  let ell2 := mulHi18 ell ell
  let bm0 := r0 + ceilDiv SW18 32
  let bm1 := r1 + ceilDiv (ell + SW18) 32 + ceilDiv (2 * SW18) (32 * 32)
  let bm2 := r2 + ceilDiv (ell2 + 2 * ell + 2 * SW18) 32 +
    ceilDiv (4 * ell + 2 * SW18) (32 * 32) + ceilDiv (16 * SW18) (3 * 32 * 32 * 32)
  let okBeta :=
    SwSci18.le18SciHi bm0 grids.betaMomentsSci.1 &&
    SwSci18.le18SciHi bm1 grids.betaMomentsSci.2.1 &&
    SwSci18.le18SciHi bm2 grids.betaMomentsSci.2.2
  okExp && okLin && okBeta

/-! ## Section 4: Zero-Kernel Prime-Sum Envelope Checker (`checkEnvEntryCert`) -/

/-- Exact specification of a single `EnvTab` entry `(cSci, sSci, fSci)` for a trapezoid window
    `(a, b, wLo, wHi)` at cell upper bound `bCell`, with zero-kernel parameters `(α, r, w, zkMode)`.
    `zkMode`: `0 = fixed`, `1 = wide`, `2 = cumulative`. -/
structure EnvCertSpec where
  bCell  : RatQ
  a      : RatQ
  b      : RatQ
  wLo    : RatQ
  wHi    : RatQ
  alpha  : RatQ
  radius : RatQ
  width  : RatQ
  zkMode : Nat
  deriving DecidableEq, Repr

/-- Exact optimal `ValidZeroIntervalCoeff` `(coeff, shift18)` matching `zero_interval_count`. -/
def zeroIntervalCoeff18 (span centre alpha : RatQ) : RatQ × Int :=
  let halfSpan := span.div (RatQ.ofNat 2)
  let f0 := ((alpha.mul alpha).add (halfSpan.mul halfSpan)).div (alpha.mul (RatQ.ofNat 2))
  let cands : List Nat := [2, 3, 4, 5]
  let (bestF, bestOff) := cands.foldl (fun (bf, bo) mult =>
    let ext := alpha.mul (RatQ.ofNat mult)
    let ker := (⟨314, 100⟩ : RatQ).sub ((alpha.div ext).add (alpha.div (span.add ext)))
    if ker.isPos then
      let integ := (span.add (ext.mul (RatQ.ofNat 2))).div (ker.mul (RatQ.ofNat 2))
      if RatQ.lt integ bf then (integ, (centre.add halfSpan).add ext) else (bf, bo)
    else (bf, bo)) (f0, centre)
  let shiftNum := (RatQ.ofNat 1).add (bestOff.div (RatQ.ofNat 4))
  (bestF, logRatHi18 shiftNum (RatQ.ofNat 1))

/-- Outward `SW18` evaluation of `trapezoidFourierEnvelope` at `ξ = p / q > 0` (`p = 0` gives `zero18`). -/
def trapEnvAt18 (zero18 first18 second18 : Int) (epMass epVar : List Int) (p q : Nat) : Int :=
  if p == 0 then zero18
  else
    let e1 := ceilDiv (first18 * (q : Int)) (p : Int)
    let e2 := ceilDiv (second18 * (q : Int) * (q : Int)) ((p : Int) * (p : Int))
    let env0 := min zero18 (min e1 e2)
    let piecesSum := (epMass.zip epVar).foldl (fun acc (m, v) =>
      let vq := ceilDiv (v * (q : Int)) (p : Int)
      acc + min m vq) 0
    min env0 (ceilDiv (piecesSum * (q : Int)) (p : Int))

/-- Build `wide` or `cumulative` zero-bin rows `(ξ_num, ξ_den, shift18, coeffQ)` and `endQ`. -/
def buildWideBins (radius width alpha : RatQ) (cumulative : Bool) :
    List (Nat × Nat × Int × RatQ) × RatQ :=
  if cumulative then
    let rec goCum (fuel : Nat) (start stop : RatQ) (acc : List (Nat × Nat × Int × RatQ)) :
        List (Nat × Nat × Int × RatQ) × RatQ :=
      match fuel with
      | 0 => (acc.reverse, start.sub width)
      | f + 1 =>
        if !RatQ.lt start (RatQ.ofNat 4096) then (acc.reverse, start.sub width)
        else
          let (fac, sh) := zeroIntervalCoeff18 (stop.mul (RatQ.ofNat 2)) (RatQ.ofNat 0) alpha
          let row := (start.num.toNat, start.den, sh, fac)
          let step := RatQ.max (width.div (RatQ.ofNat 8)) (stop.div (RatQ.ofNat 10))
          goCum f stop (stop.add step) (row :: acc)
    goCum 256 (RatQ.ofNat 0) radius []
  else
    let rec goWide (fuel : Nat) (x : RatQ) (acc : List (Nat × Nat × Int × RatQ)) :
        List (Nat × Nat × Int × RatQ) × RatQ :=
      match fuel with
      | 0 => (acc.reverse, x.sub width)
      | f + 1 =>
        if !RatQ.lt x (RatQ.ofNat 4096) then (acc.reverse, x.sub width)
        else
          let span := RatQ.max width (x.div (RatQ.ofNat 5))
          let centre := x.add (span.div (RatQ.ofNat 2))
          let (fac, sh) := zeroIntervalCoeff18 span centre alpha
          let row := (x.num.toNat, x.den, sh, fac.mul (RatQ.ofNat 2))
          goWide f (x.add span) (row :: acc)
    goWide 256 radius []

/-- Outward `SW18` evaluation of `zerokernel` returning `(A18, B18)` matching `verify_42p83_to_661.py`. -/
def zerokernelHi18 (a b wLo wHi radius width alpha : RatQ) (zkMode : Nat) : Int × Int :=
  let lo := a.sub wLo
  let hi := b.add wHi
  let zero18 := windowIntegralHi18 a b wLo wHi
  let first18 := ((RatQ.ofNat 2).div a).to18Hi
  let invLo := (RatQ.ofNat 1).div lo
  let invA := (RatQ.ofNat 1).div a
  let invB := (RatQ.ofNat 1).div b
  let invHi := (RatQ.ofNat 1).div hi
  let jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
  let var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
  let var2 := (invA.mul invA).sub (invB.mul invB)
  let var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
  let secondQ := jumps.add ((var1.add var2).add var3)
  let second18 := secondQ.to18Hi
  -- 3-piece endpoint decomposition matching `norm_trapezoidFourier_le_pieces` and `trapezoidFourierEnvelope`
  let m1 := invA.to18Hi
  let m2 := invB.to18Hi
  let m3 := (invA.sub invB).to18Hi
  let epMass := [m1, m2, m3]
  let v1 := ((RatQ.ofNat 2).div (wLo.mul lo)).to18Hi
  let v2 := ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).to18Hi
  let v3 := ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi
  let epVar := [v1, v2, v3]
  let halfW := width.div (RatQ.ofNat 2)
  let factorQ := ((alpha.mul alpha).add (halfW.mul halfW)).div (alpha.mul (RatQ.ofNat 2))
  let multQ := factorQ.mul (RatQ.ofNat 2)
  let (shortBase, longBase, endQ) :=
    if zkMode == 0 then
      -- Fixed mode: `512` uniform bins `t_n = radius + n * width`
      let short0 := mulHi18 zero18 (((alpha.mul alpha).add (radius.mul radius)).div (alpha.mul (RatQ.ofNat 2))).to18Hi
      let rec fixedLoop : Nat → Nat → Int → Int → Int × Int
        | 0, _, sh, lg => (sh, lg)
        | f + 1, n, sh, lg =>
          let tn := radius.add (width.mul (RatQ.ofNat n))
          let env := trapEnvAt18 zero18 first18 second18 epMass epVar tn.num.toNat tn.den
          let wgt := ceilDiv (multQ.num * env) (multQ.den : Int)
          let shift := logRatHi18 ((RatQ.ofNat 1).add ((tn.add halfW).div (RatQ.ofNat 4))) (RatQ.ofNat 1)
          fixedLoop f (n + 1) (sh + wgt) (lg + mulHi18 wgt shift)
      let (sh, lg) := fixedLoop 512 0 short0 0
      (sh, lg, radius.add (width.mul (RatQ.ofNat 511)))
    else if zkMode == 1 then
      -- Wide mode
      let short0 := mulHi18 zero18 (((alpha.mul alpha).add (radius.mul radius)).div (alpha.mul (RatQ.ofNat 2))).to18Hi
      let (rows, endQ) := buildWideBins radius width alpha false
      let (sh, lg) := rows.foldl (fun (s, l) (p, q, shift, coeff) =>
        let env := trapEnvAt18 zero18 first18 second18 epMass epVar p q
        let wgt := ceilDiv (coeff.num * env) (coeff.den : Int)
        (s + wgt, l + mulHi18 wgt shift)) (short0, 0)
      (sh, lg, endQ)
    else
      -- Cumulative Abel-summation mode
      let (rows, endQ) := buildWideBins radius width alpha true
      let heights : List Int := rows.map fun (p, q, _, _) => trapEnvAt18 zero18 first18 second18 epMass epVar p q
      let nextHeights : List Int := match heights with | [] => [] | _ :: tl => tl ++ [(0 : Int)]
      let (sh, lg) := ((heights.zip nextHeights).zip rows).foldl (fun (s, l) ((lh, rh), (_, _, shift, coeff)) =>
        let dh := if bleInt rh lh then lh - rh else 0
        let wgt := ceilDiv (coeff.num * dh) (coeff.den : Int)
        (s + wgt, l + mulHi18 wgt shift)) (0, 0)
      (sh, lg, endQ)
  let tailScaleQ := (multQ.div width).mul secondQ
  let tailScale18 := tailScaleQ.to18Hi
  let end18Lo := endQ.to18Lo
  let end2Lo := mulLo18 end18Lo end18Lo
  let logEndHi := logRatHi18 endQ (RatQ.ofNat 1)
  let shortTail := divHi18 tailScale18 end18Lo
  let longTailFac := divHi18 (logEndHi + SW18) end18Lo +
    divHi18 ((RatQ.ofNat 1).add halfW).to18Hi (2 * end2Lo)
  let longTail := mulHi18 tailScale18 longTailFac
  (shortBase + shortTail, longBase + longTail)

/-- Check monotonicity side-conditions for cumulative Abel summation: `rows` nonempty, `heights`
    nonnegative & nonincreasing, `coeff` positive & nondecreasing, `coeff * shift` nondecreasing. -/
def checkCumAbelOk (rows : List (Nat × Nat × Int × RatQ)) (heights : List Int) : Bool :=
  let rec go : List (Nat × Nat × Int × RatQ) → List Int → Bool
    | [], [] => true
    | [(_, _, sh, c)], [h] =>
      bleInt 0 h && c.isPos && bleInt 0 sh
    | (_, _, sh1, c1) :: r2@((_, _, sh2, c2) :: _), h1 :: hs2@(h2 :: _) =>
      bleInt 0 h1 && bleInt h2 h1 && c1.isPos && bleInt 0 sh1 &&
      RatQ.le c1 c2 &&
      bleInt (c1.num * sh1 * (c2.den : Int)) (c2.num * sh2 * (c1.den : Int)) &&
      go r2 hs2
    | _, _ => false
  !rows.isEmpty && rows.length == heights.length && go rows heights

/-- **Pure-Init `EnvTab` Entry Checker (`checkEnvEntryCert`)**:
    Verifies that `(cSci, sSci, fSci)` encloses the exact GRH trapezoid prime-sum envelope
    from `trapezoid_primeSum_envelope_of_{binPartition,cumulativeBins}`. -/
def checkEnvEntryCert (spec : EnvCertSpec) (e : SciHi × SciHi × SciHi) : Bool :=
  let lo := spec.a.sub spec.wLo
  let hi := spec.b.add spec.wHi
  if !spec.wLo.isPos || !spec.wHi.isPos || !spec.width.isPos || !spec.bCell.isPos then false
  else if !RatQ.le (RatQ.ofNat 8) lo || !RatQ.le spec.a spec.b then false
  else if !RatQ.lt ⟨1, 2⟩ spec.alpha || !RatQ.le spec.alpha ⟨5, 2⟩ then false
  else if !spec.radius.isNonneg || spec.zkMode > 2 then false
  else
    let endQ : RatQ :=
      if spec.zkMode == 0 then spec.radius.add (spec.width.mul (RatQ.ofNat 511))
      else (buildWideBins spec.radius spec.width spec.alpha (spec.zkMode == 2)).2
    if !RatQ.le (RatQ.ofNat 1) endQ then false
    else
      let okCum : Bool :=
        if spec.zkMode != 2 then true
        else
          let (rows, _) := buildWideBins spec.radius spec.width spec.alpha true
          let zero18 := windowIntegralHi18 spec.a spec.b spec.wLo spec.wHi
          let first18 := ((RatQ.ofNat 2).div spec.a).to18Hi
          let invLo := (RatQ.ofNat 1).div lo
          let invA := (RatQ.ofNat 1).div spec.a
          let invB := (RatQ.ofNat 1).div spec.b
          let invHi := (RatQ.ofNat 1).div hi
          let jumps := ((invLo.add invA).div spec.wLo).add ((invB.add invHi).div spec.wHi)
          let var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div spec.wLo
          let var2 := (invA.mul invA).sub (invB.mul invB)
          let var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div spec.wHi
          let second18 := (jumps.add ((var1.add var2).add var3)).to18Hi
          let epMass := [invA.to18Hi, invB.to18Hi, (invA.sub invB).to18Hi]
          let epVar := [((RatQ.ofNat 2).div (spec.wLo.mul lo)).to18Hi,
            ((RatQ.ofNat 2).mul (hi.div (spec.wHi.mul (spec.b.mul spec.b)))).to18Hi,
            ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi]
          let heights := rows.map fun (p, q, _, _) => trapEnvAt18 zero18 first18 second18 epMass epVar p q
          checkCumAbelOk rows heights
      if !okCum then false
      else
        let (A18, B0_18) := zerokernelHi18 spec.a spec.b spec.wLo spec.wHi spec.radius spec.width spec.alpha spec.zkMode
        let gAlpha18 := clampedGAlphaHi18 spec.alpha
        let win18 := windowIntegralHi18 spec.a spec.b spec.wLo spec.wHi
        let eHalfLo := expNegHi18 lo.num.toNat (2 * lo.den)
        let eTwoLo := expNegHi18 (2 * lo.num.toNat) lo.den
        if !bltInt eTwoLo SW18 then false
        else
          let trivial18 := mulHi18 win18 (divHi18 eHalfLo (SW18 - eTwoLo))
          let halfLo := lo.div (RatQ.ofNat 2)
          let halfHi := hi.div (RatQ.ofNat 2)
          let powers18 := ceilDiv (harmonicsHi18 halfLo halfHi) 2 + higherPrimePowerFeeHi18 lo
          let omit18 := divHi18 eHalfLo lo.to18Lo
          let c18 := mulHi18 gAlpha18 A18 + B0_18 + trivial18 + powers18 + mulHi18 spec.bCell.to18Hi omit18
          let s18 := A18 + omit18
          SwSci18.le18SciHi c18 e.1 &&
          SwSci18.le18SciHi s18 e.2.1 &&
          SwSci18.le18SciHi A18 e.2.2

/-! ## Section 5: Mean-Square & Spacing Root Checker (`checkQrEntryCert`) -/

/-- Exact specification of a `QrTab` entry `QrRoots { q0, qh, r0, rh, rs0, rs1, e0, e1 }`. -/
structure QrCertSpec where
  qLo         : RatQ
  qHi         : RatQ
  rLo         : RatQ
  rHi         : RatQ
  trans       : RatQ
  midRamp     : RatQ
  useSpacings : Bool
  checkSmooth : Bool
  checkStrips : Bool
  deriving DecidableEq, Repr

/-- Outward `SwSci18` bound on `spacing_coefficient(first, last, primeCap)` matching `verify_42p83_to_661.py`. -/
def spacingCoeffSci18 (first last primeCap : RatQ) : SwSci18 :=
  let peakLo := logPosLo18 4 1
  let peakHi := logPosHi18 4 1
  let peakLower := last.sub ⟨peakHi, SW18_NAT⟩
  let peakUpper := last.sub ⟨peakLo, SW18_NAT⟩
  let halfQ : RatQ := ⟨1, 2⟩
  let rec loop (fuel : Nat) (left : RatQ) (acc18 : Int) : Int :=
    match fuel with
    | 0 => acc18
    | f + 1 =>
      if !RatQ.lt left primeCap then acc18
      else
        let right := RatQ.min (left.add halfQ) primeCap
        let fac18 :=
          if RatQ.le right peakLower then
            let d := last.sub right
            let e1 := expNegHi18 d.num.toNat (2 * d.den)
            let e2 := expNegLo18 d.num.toNat d.den
            if bleInt e2 e1 then e1 - e2 else 0
          else if RatQ.le peakUpper left then
            let d := last.sub left
            let e1 := expNegHi18 d.num.toNat (2 * d.den)
            let e2 := expNegLo18 d.num.toNat d.den
            if bleInt e2 e1 then e1 - e2 else 0
          else SW18 / 4
        let h18 := harmonicsHi18 left right
        loop f right (acc18 + mulHi18 h18 fac18)
  let tot18 := loop 2048 first 0
  (expPosHiSci18 last.num.toNat last.den).mul (SwSci18.of18 (2 * tot18))

/-- Outward `SwSci18` mean-square roots `(diagRoot, offRoot)` matching `mean_square_roots`. -/
def meanSquareRootsSci18 (first last : RatQ) (useSpacings : Bool) : SwSci18 × SwSci18 :=
  let mass22 := harmonicsHi22 first last
  let massSci := SwSci18.normPos mass22 (-22)
  let diagRoot := SwSci18.normPos (sqrtHi22 mass22) (-22)
  let expLast := expPosHiSci18 last.num.toNat last.den
  let rawOff := (massSci.mul expLast).divNatCeil 2
  let off :=
    if useSpacings then
      -- `exp(last) - exp(first) = exp(last) * (1 - exp(-(last - first)))`
      let spanD := last.sub first
      let oneMinusE :=
        if spanD.isPos then SW18 - expNegLo18 spanD.num.toNat spanD.den
        else 0
      let spanOff := ((massSci.mul expLast).mul (SwSci18.of18 oneMinusE)).divNatCeil 2
      let spCoeff := spacingCoeffSci18 first last last
      -- pick tighter between `rawOff`, `spanOff`, `spCoeff`
      let s1 := if spanOff.leSciHi (SciHi.normPos rawOff.mant rawOff.exp10) then spanOff else rawOff
      if spCoeff.leSciHi (SciHi.normPos s1.mant s1.exp10) then spCoeff else s1
    else rawOff
  (diagRoot, off.sqrt)

/-- Outward `SwSci18` tapered roots `(diagRoot, offRoot)` matching `tapered_square_roots`. -/
def taperedRootsSci18 (first cap width : RatQ) (useSpacings : Bool) : SwSci18 × SwSci18 :=
  let last := cap.add width
  let (origD, origO) := meanSquareRootsSci18 first last useSpacings
  -- `increase = (exp(width / 2) - 1) * (2 / width)`
  let eHalfHi := expPosHi18 width.num.toNat (2 * width.den)
  let inc18 := mulHi18 (if bleInt SW18 eHalfHi then eHalfHi - SW18 else 0) ((RatQ.ofNat 2).div width).to18Hi
  let logIncHi := logPosHi18 inc18.toNat SW18_NAT
  let effEnd := cap.add ⟨2 * logIncHi, SW18_NAT⟩
  let sp0 := spacingCoeffSci18 first effEnd cap
  let diag0 := harmonicsHi18 first cap
  let step := width.div (RatQ.ofNat 8)
  -- `top = 2 * exp(last / 2)`
  let topSci := (expPosHiSci18 last.num.toNat (2 * last.den)).mulNat 2
  let rec rampLoop : Nat → Nat → Int → SwSci18 → Int × SwSci18
    | 0, _, dAcc, spAcc => (dAcc, spAcc)
    | f + 1, j, dAcc, spAcc =>
      let left := cap.add (step.mul (RatQ.ofNat j))
      let right := left.add step
      let height := (last.sub left).div width
      let h18 := harmonicsHi18 left right
      -- `companions = (2 * exp(last/2) - (last - left + 2) * exp(left/2)) * (2 / width)`
      -- Factor out `exp(left/2)` using `exp((last - left)/2) - (last - left + 2)/2`!
      let diff := last.sub left
      let eDiffHi := expPosHi18 diff.num.toNat (2 * diff.den)
      let subLo := (diff.add (RatQ.ofNat 2)).to18Lo
      let compScale18 :=
        if bleInt subLo (2 * eDiffHi) then
          mulHi18 (2 * eDiffHi - subLo) ((RatQ.ofNat 2).div width).to18Hi
        else 0
      -- `mass * height * exp(right/2) * exp(left/2) * compScale18`
      -- Notice `exp(right/2) * exp(left/2) = exp((left + right)/2)`!
      let midSum := left.add right
      let eMid := expPosHiSci18 midSum.num.toNat (2 * midSum.den)
      let termFac := mulHi18 (mulHi18 h18 height.to18Hi) compScale18
      let spAdd := (SwSci18.of18 termFac).mul eMid
      let _ := topSci
      let dAdd := mulHi18 h18 (height.mul height).to18Hi
      rampLoop f (j + 1) (dAcc + dAdd) (spAcc.add spAdd)
  let (diagTot, spTot) := rampLoop 8 0 diag0 sp0
  let tapD := SwSci18.of18 (sqrtHi18 diagTot)
  let tapO := spTot.sqrt
  let bestD := if tapD.leSciHi (SciHi.normPos origD.mant origD.exp10) then tapD else origD
  let bestO := if tapO.leSciHi (SciHi.normPos origO.mant origO.exp10) then tapO else origO
  (bestD, bestO)

/-- Outward `SwSci18` middle roots `(r0, r1)` matching `middle_square_roots`. -/
def middleRootsSci18 (rLo rHi trans lowerW : RatQ) (useSpacings : Bool) : SwSci18 × SwSci18 :=
  let first := rLo.sub lowerW
  let last := rHi.add (if trans.isPos then trans else lowerW)
  if trans.isPos then taperedRootsSci18 first rHi trans useSpacings
  else meanSquareRootsSci18 first last useSpacings

/-- Outward `SwSci18` strip roots `(e0, e1)` matching `middle_strip_roots`. -/
def stripRootsSci18 (rLo rHi trans ramp : RatQ) : SwSci18 × SwSci18 :=
  let strips :=
    if trans.isPos then [(rLo.sub ramp, rLo)]
    else [(rLo.sub ramp, rLo), (rHi, rHi.add ramp)]
  strips.foldl (fun (dAcc, sAcc) (l, r) =>
    let m22 := harmonicsHi22 l r
    let dAdd := SwSci18.normPos (sqrtHi22 m22) (-22)
    let diff := r.sub l
    let oneMinusE := if diff.isPos then SW18 - expNegLo18 diff.num.toNat diff.den else 0
    let eR := expPosHiSci18 r.num.toNat r.den
    let spInner := ((SwSci18.normPos m22 (-22)).mul eR).mul (SwSci18.of18 oneMinusE) |>.divNatCeil 2
    (dAcc.add dAdd, sAcc.add spInner.sqrt)) (SwSci18.zero, SwSci18.zero)

/-- **Pure-Init `QrTab` Entry Checker (`checkQrEntryCert`)**:
    Verifies every active field of `QrRoots { q0, qh, r0, rh, rs0, rs1, e0, e1 }` against
    its geometric specification `QrCertSpec`. -/
def checkQrEntryCert (spec : QrCertSpec) (qr : QrRoots) : Bool :=
  if !RatQ.le ⟨32, 10⟩ spec.qLo || !RatQ.lt spec.qLo spec.qHi then false
  else if !RatQ.le ⟨32, 10⟩ spec.rLo || !RatQ.le spec.rLo spec.rHi then false
  else
    let (q0Raw, qhRaw) := meanSquareRootsSci18 spec.qLo spec.qHi spec.useSpacings
    let (q0, qh) :=
      if spec.trans.isPos && spec.qLo == spec.rLo then
        let (sq0, sqh) := taperedRootsSci18 spec.qLo spec.rHi spec.trans spec.useSpacings
        (if sq0.leSciHi (SciHi.normPos q0Raw.mant q0Raw.exp10) then sq0 else q0Raw,
         if sqh.leSciHi (SciHi.normPos qhRaw.mant qhRaw.exp10) then sqh else qhRaw)
      else (q0Raw, qhRaw)
    let (r0, rh) := middleRootsSci18 spec.rLo spec.rHi spec.trans (RatQ.ofNat 0) spec.useSpacings
    let okBase :=
      q0.leSciHi qr.q0 && qh.leSciHi qr.qh &&
      r0.leSciHi qr.r0 && rh.leSciHi qr.rh
    let okSmooth :=
      if !spec.checkSmooth then true
      else
        let (rs0, rs1) := middleRootsSci18 spec.rLo spec.rHi spec.trans spec.midRamp spec.useSpacings
        rs0.leSciHi qr.rs0 && rs1.leSciHi qr.rs1
    let okStrips :=
      if !spec.checkStrips then true
      else
        let (e0, e1) := stripRootsSci18 spec.rLo spec.rHi spec.trans spec.midRamp
        e0.leSciHi qr.e0 && e1.leSciHi qr.e1
    okBase && okSmooth && okStrips

/-! ## Section 6: Switch-Group Metadata & Cell Normalizer Checkers -/

/-- Check `c.swNormSci` against exact Mellin normalizer formula (`verify_42p83_to_661.py` lines 1712–1718)
    using a certified 28-digit volume lower bound `v28 / SW28 ≤ V_N(z)`. -/
def checkSwNormCert28 (c : FiniteCellCert) (v28 : Int) : Bool :=
  if c.aDen == 0 || c.bDen == 0 || bleInt v28 0 then false
  else
    let aQ : RatQ := ⟨c.aNum, c.aDen⟩
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let vQ : RatQ := ⟨v28, SW28_NAT⟩
    let normQ : RatQ :=
      match c.mode with
      | .quad =>
        let bm := betaLogMellinBoundQ bQ c.primeLogSteps
        (((RatQ.ofNat 6).mul aQ).mul bm).div vQ
      | .linear =>
        -- `mellin_scale = 1 - (log2Lo / b) * ∑_{i=1}^K 2^{-i}`
        let log2LoQ : RatQ := ⟨(LOG2_LO22 : Int), SW_PREC⟩
        let tick := log2LoQ.div bQ
        let geom : RatQ := ⟨(2 ^ c.primeLogSteps - 1 : Nat), 2 ^ c.primeLogSteps⟩
        let mScale := (RatQ.ofNat 1).sub (tick.mul geom)
        (((RatQ.ofNat 2).mul aQ).mul mScale).div vQ
    if !normQ.isPos then false
    else checkSwRatExpNegLeSci normQ.num.toNat normQ.den c.aNum (2 * c.aDen) c.swNormSci

/-- Check `c.swNormSci` using an 18-digit volume lower bound `v18 / SW18 ≤ V_N(z)`. -/
def checkSwNormCert (c : FiniteCellCert) (v18 : Int := c.volumeLo * SW18_TO_10) : Bool :=
  checkSwNormCert28 c (v18 * SCALE)

/-- Check `g.endHi` against `groupEndpointSum_le` (`verify_42p83_to_661.py` lines 1720–1723). -/
def checkEndFeeCert (c : FiniteCellCert) (g : SwitchGroupCert) : Bool :=
  if c.aDen == 0 || c.bDen == 0 || c.stepInv == 0 || bleInt c.volumeLo 0 ||
      bltInt g.endHi 0 || !bltInt g.endHi SCI_HI then false
  else
    let cutoff := (g.cap - 1) / 3
    let aQ : RatQ := ⟨c.aNum, c.aDen⟩
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let vQ : RatQ := ⟨c.volumeLo, SCALE.toNat⟩
    let diffQ := aQ.sub ⟨cutoff, c.stepInv⟩
    if !diffQ.isNonneg then false
    else
      let (coeffQ, expMult) :=
        match c.mode with
        | .quad => (((RatQ.ofNat 6).mul bQ).div vQ, 2)
        | .linear => (((RatQ.ofNat 2).mul bQ).div vQ, 1)
      let targetSci := SciHi.ofScaled12 g.endHi
      checkSwRatExpNegLeSci coeffQ.num.toNat coeffQ.den (expMult * diffQ.num.toNat) diffQ.den targetSci

/-- Simple deterministic primality check for small `p` (used for `missing_factor` exact primes `≤ e^19`). -/
def isSmallPrime (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else
    let rec go (fuel d : Nat) : Bool :=
      match fuel with
      | 0 => false
      | f + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go f (d + 2)
    go (Nat.sqrt n + 1) 3

/-- Enumerate all odd primes in `(lo, hi]` using deterministic `isSmallPrime` (for small intervals). -/
def enumOddPrimesIoc (lo hi : Nat) : List Nat :=
  if hi ≤ lo then []
  else
    let start := if lo < 2 then 3 else if lo % 2 == 0 then lo + 1 else lo + 2
    if hi < start then []
    else
      let count := (hi - start) / 2 + 1
      let rec go : Nat → Nat → List Nat → List Nat
        | 0, _, acc => acc.reverse
        | f + 1, p, acc =>
          go f (p + 2) (if isSmallPrime p then p :: acc else acc)
      go count start []

/-- Exact `⌊exp(num / den)⌋` lower bound and `⌈exp(num / den)⌉` upper bound as `Nat` (for small `num/den ≤ 12`). -/
def expFloorNatLo (num den : Nat) : Nat :=
  let v := expPosLo18 num den
  if bleInt v 0 then 0 else (v / SW18).toNat

def expCeilNatHi (num den : Nat) : Nat :=
  let v := expPosHi18 num den
  if bleInt v 0 then 0 else (v / SW18).toNat

/-- Compute exact 18-digit survival lower bound `∏_{p ∈ oddPrimes ≤ exp(zBin/stepInv)} (1 - 1/(p-1))`
    for small `zBin/stepInv ≤ 10`, or fall back to multiplying `grid.bins` `survivalLo` beyond `jExact`. -/
def swComputeVolLo18 (grid : SharedPrimeGrid) (zBin : Nat) : Int :=
  let rec loop : Nat → Nat → Int → Int
    | 0, _, acc => acc
    | f + 1, j, acc =>
      -- Use exact primes when `j ≤ 8 * grid.stepInv` (`exp(8) ≈ 2980`)
      if j ≤ 8 * grid.stepInv then
        let loN := if j == 1 then 1 else expFloorNatLo (j - 1) grid.stepInv
        let hiN := expCeilNatHi j grid.stepInv
        -- Actually for exact bin survival we want primes `≤ exp(j / stepInv)`, and conservatively
        -- multiplying `(p-2)/(p-1) < 1` over all primes in `(expFloorNatLo (j-1), expCeilNatHi j]`
        -- is ALWAYS a valid lower bound on `∏_{p ∈ bin_j} (1 - 1/(p-1))`!
        let ps := enumOddPrimesIoc loN hiN
        let acc' := ps.foldl (fun a p => (a * ((p - 2 : Nat) : Int)) / ((p - 1 : Nat) : Int)) acc
        loop f (j + 1) acc'
      else
        match grid.bins.get j with
        | none => 0
        | some box => loop f (j + 1) ((acc * box.survivalLo) / SCALE)
  -- Wait: for adjacent bins, `(expFloorNatLo (j-1), expCeilNatHi j]` could double-count a prime right on a boundary
  -- (which only makes the product smaller = still valid lower bound, or we can just use one range `[3, expCeilNatHi zBin]`!)
  if zBin ≤ 8 * grid.stepInv then
    let hiN := expCeilNatHi zBin grid.stepInv
    let ps := enumOddPrimesIoc 2 hiN
    ps.foldl (fun a p => (a * ((p - 2 : Nat) : Int)) / ((p - 1 : Nat) : Int)) SW18
  else
    let exactCut := 8 * grid.stepInv
    let base := (enumOddPrimesIoc 2 (expCeilNatHi exactCut grid.stepInv)).foldl
      (fun a p => (a * ((p - 2 : Nat) : Int)) / ((p - 1 : Nat) : Int)) SW18
    loop (zBin - exactCut) (exactCut + 1) base

/-- Check `missing_factor` upper bound via:
    1. `cutoff == c.zBin` → `1`
    2. `missPrimes` nonempty → exact witness primes `p_1 < ... < p_k < p_stop` with `p_1 > exp(z)` and `∏ p_i * p_stop ≥ exp(b)`
    3. `cutoff ≤ 8 * c.stepInv` → exact enumeration of odd primes in `(⌊exp(z)⌋, ⌈exp(cut)⌉]` (stopping once `∏ p > exp(b)`)
    4. Otherwise → analytic `missing_factor_analytic_bound`! -/
def missingFactorHi18 (c : FiniteCellCert) (cutoff : Nat) (missPrimes : List Nat) : Option Int :=
  if cutoff == c.zBin then some SW18
  else if c.stepInv == 0 || c.bDen == 0 || c.zBin == 0 then none
  else
    let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    if !missPrimes.isEmpty then
      let (eZHi, eZExp) := expPosHi20 c.zBin c.stepInv
      let gtExpZ (p : Nat) : Bool :=
        let pSci := SwSci18.ofNat p
        let ezSci := SwSci18.normPos eZHi eZExp
        ezSci.leSciHi (SciHi.normPos pSci.mant pSci.exp10)
      let rec checkPrimes (prev : Nat) (ps : List Nat) (prodAcc : Nat) (massAcc : Int) : Option (Nat × Int) :=
        match ps with
        | [] => none
        | [pLast] =>
          if isSmallPrime pLast && Nat.ble 3 pLast && prev < pLast && (prev > 0 || gtExpZ pLast) then
            some (prodAcc * pLast, massAcc)
          else none
        | p :: rest =>
          if isSmallPrime p && Nat.ble 3 p && prev < p && (prev > 0 || gtExpZ p) then
            let m' := ceilDiv (massAcc * ((p - 1 : Nat) : Int)) ((p - 2 : Nat) : Int)
            checkPrimes p rest (prodAcc * p) m'
          else none
      match checkPrimes 0 missPrimes 1 SW18 with
      | none => none
      | some (prodStop, mass18) =>
        let (eBHi, eBExp) := expPosHi20 c.bNum c.bDen
        let ebSci := SwSci18.normPos eBHi eBExp
        let pSci := SwSci18.ofNat prodStop
        if ebSci.leSciHi (SciHi.normPos pSci.mant pSci.exp10) then some mass18 else none
    else if cutoff ≤ 8 * c.stepInv then
      -- Exact small-interval enumeration of all odd primes in `(expFloorNatLo z, expCeilNatHi cutoff]`
      let loN := expFloorNatLo c.zBin c.stepInv
      let hiN := expCeilNatHi cutoff c.stepInv
      let ps := enumOddPrimesIoc loN hiN
      let (eBHi, eBExp) := expPosHi20 c.bNum c.bDen
      let ebSci := SwSci18.normPos eBHi eBExp
      let rec prodLoop (rem : List Nat) (prodAcc : Nat) (massAcc : Int) : Int :=
        match rem with
        | [] => massAcc
        | p :: rest =>
          let nextProd := prodAcc * p
          let pSci := SwSci18.ofNat nextProd
          if ebSci.leSciHi (SciHi.normPos pSci.mant pSci.exp10) then massAcc
          else
            let m' := ceilDiv (massAcc * ((p - 1 : Nat) : Int)) ((p - 2 : Nat) : Int)
            prodLoop rest nextProd m'
      some (prodLoop ps 1 SW18)
    else
      -- Analytic `missing_factor_analytic_bound`: `exp((b / zlog) * exp(-zlog) / (1 - 2 * exp(-zlog)))`
      let szHi := expNegHi18 c.zBin c.stepInv
      if bleInt SW18 (2 * szHi) then none
      else
        let ratio := divHi18 szHi (SW18 - 2 * szHi)
        let expo := mulHi18 (bQ.div zQ).to18Hi ratio
        some (expPosHi18 expo.toNat SW18_NAT)

/-- Check `g.volumeRatioHi` using exact or `grid.bins` survival upper bounds on `(zBin, cutoff]` times `missing_factor`. -/
def checkVolumeRatioCert (c : FiniteCellCert) (grid : SharedPrimeGrid) (g : SwitchGroupCert)
    (missPrimes : List Nat) : Bool :=
  if c.stepInv == 0 || bltInt g.volumeRatioHi 0 then false
  else
    let cutoff := (g.cap - 1) / 3
    if cutoff < c.zBin then false
    else
      let surv18Opt : Option Int :=
        if cutoff == c.zBin then some SW18
        else if cutoff ≤ 8 * c.stepInv then
          -- Exact upper bound: multiply `(p-2)/(p-1)` over primes strictly guaranteed inside `(exp(z), exp(cut)]`,
          -- i.e. `(expCeilNatHi z, expFloorNatLo cut]`!
          let loN := expCeilNatHi c.zBin c.stepInv
          let hiN := expFloorNatLo cutoff c.stepInv
          let ps := enumOddPrimesIoc loN hiN
          some (ps.foldl (fun a p => ceilDiv (a * ((p - 2 : Nat) : Int)) ((p - 1 : Nat) : Int)) SW18)
        else
          let rec prodSurv : Nat → Nat → Int → Option Int
            | 0, _, acc18 => some acc18
            | f + 1, j, acc18 =>
              match grid.bins.get j with
              | none => none
              | some box =>
                if bltInt box.survivalHi 0 then none
                else prodSurv f (j + 1) (ceilDiv (acc18 * box.survivalHi) SCALE)
          prodSurv (cutoff - c.zBin) (c.zBin + 1) SW18
      match surv18Opt, missingFactorHi18 c cutoff missPrimes with
      | some surv18, some mf18 =>
        SwSci18.le18ScaleHi (mulHi18 surv18 mf18) g.volumeRatioHi
      | _, _ => false

/-- Linear-pass `O(cap)` Rosser gap DP on `SW18` matching `add_gap_bin` & `RosserBinDP`. -/
def swMinCap (side r cost : Nat) : Nat :=
  if side == 0 then (2 * ((r - 1) / 2) + 3) * cost + 1
  else if r == 1 then cost
  else (2 * ((r - 2) / 2) + 4) * cost + 1

def swBinElemCoeffs18 (massHi18 maxW18 : Int) (rMax : Nat) : List Int :=
  let rec go : Nat → Nat → Int → List Int → List Int
    | 0, _, _, acc => acc.reverse
    | f + 1, r, topPrev, acc =>
      let topR := ceilDiv (topPrev * massHi18) (SW18 * (r : Int))
      go f (r + 1) topR (topR :: acc)
  let _ := maxW18
  go rMax 1 SW18 []

def swUpdGapRow18 (coeffHi : Int) (kStart shift addFirst addStop : Nat) (cur old : List Int) : List Int :=
  let rec go (k : Nat) (cs os : List Int) (acc : List Int) : List Int :=
    match cs with
    | [] => acc.reverse
    | cVal :: cs' =>
      let osNext := if k < shift then os else os.drop 1
      let v1 :=
        if kStart ≤ k then
          match os with
          | [] => cVal
          | oVal :: _ => cVal + ceilDiv (coeffHi * oVal) SW18
        else cVal
      let v2 := if addFirst ≤ k && k < addStop then v1 + coeffHi else v1
      go (k + 1) cs' osNext (v2 :: acc)
  go 0 cur old []

/-- Exact elementary symmetric polynomials `e_1, ..., e_{min(rMax, ps.length)}` of `1/(p-1)` for `p ∈ ps`. -/
def exactElemTail18 (ps : List Nat) (rMax : Nat) : List Int :=
  if rMax == 0 || ps.isEmpty then []
  else
    let init : List Int := SW18 :: List.replicate rMax 0
    let final := ps.foldl (fun coeffs p =>
      let w := ceilDiv SW18 ((p - 1 : Nat) : Int)
      let shifted := (0 : Int) :: coeffs.take rMax
      (coeffs.zip shifted).map fun (c, prev) => c + ceilDiv (prev * w) SW18) init
    final.drop 1

def swAddGapBin18 (st0 st1 : List Int) (cost : Nat) (coeffsTail : List Int) (survLo18 : Int) :
    List Int × List Int :=
  let size := st0.length
  if cost == 0 || size == 0 || bleInt survLo18 0 then (st0, st1)
  else
    let (raw0, raw1) := coeffsTail.foldl (fun ((c0, c1), r) coeffHi =>
      if coeffHi == 0 then ((c0, c1), r + 1)
      else
        let shift := r * cost
        let k0 := swMinCap 0 r cost
        let k1 := swMinCap 1 r cost
        let addEnd := min size ((r + 2) * cost + 1)
        let old0 := if r % 2 == 1 then st1 else st0
        let old1 := if r % 2 == 1 then st0 else st1
        let (f0, e0) :=
          if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost, addEnd)
          else (size, 0)
        let (f1, e1) :=
          if r % 2 == 0 then (swMinCap 1 (r - 1) cost, addEnd)
          else (size, 0)
        let n0 := swUpdGapRow18 coeffHi k0 shift f0 e0 c0 old0
        let n1 := swUpdGapRow18 coeffHi k1 shift f1 e1 c1 old1
        ((n0, n1), r + 1)) ((st0, st1), 1) |>.1
    (raw0.map (fun v => divHi18 v survLo18), raw1.map (fun v => divHi18 v survLo18))

/-- Outward `SW18` Rosser upper gap `(rosserExpectedGap gAll allPrimes).1 cap` using exact small bins
    for `j ≤ 8 * grid.stepInv` (`p ≤ e^8 ≈ 2980`) and `grid.bins` beyond! -/
def runSwGapDp18 (grid : SharedPrimeGrid) (cutoff cap : Nat) : Option Int :=
  let init := List.replicate (cap + 1) (0 : Int)
  let rec loop : Nat → Nat → List Int → List Int → Option (List Int × List Int)
    | 0, _, st0, st1 => some (st0, st1)
    | f + 1, j, st0, st1 =>
      if j ≤ 8 * grid.stepInv then
        -- Exact odd primes in bin `j`: `(⌊exp((j-1)/stepInv)⌋, ⌈exp(j/stepInv)⌉]`
        let loN := if j == 1 then 1 else expFloorNatLo (j - 1) grid.stepInv
        let hiN := expCeilNatHi j grid.stepInv
        -- Note: to stay strictly disjoint across adjacent bins while sound, use exact `⌊exp(j/stepInv)⌋` when
        -- `expFloorNatLo = expCeilNatHi - 1`, or conservatively include all primes in `(loN, hiN]`:
        let ps := enumOddPrimesIoc loN hiN
        if ps.isEmpty then loop f (j + 1) st0 st1
        else
          let rMax := min (cap / j) ps.length
          let coeffs := exactElemTail18 ps rMax
          let survLo18 := ps.foldl (fun a p => (a * ((p - 2 : Nat) : Int)) / ((p - 1 : Nat) : Int)) SW18
          let (n0, n1) := swAddGapBin18 st0 st1 j coeffs survLo18
          loop f (j + 1) n0 n1
      else
        match grid.bins.get j with
        | none => none
        | some box =>
          if bleInt box.massHi 0 then loop f (j + 1) st0 st1
          else
            let rMax := cap / j
            let mass18 := box.massHi * SW18_TO_10
            let survLo18 := box.survivalLo * SW18_TO_10
            let coeffs := swBinElemCoeffs18 mass18 SW18 rMax
            let (n0, n1) := swAddGapBin18 st0 st1 j coeffs survLo18
            loop f (j + 1) n0 n1
  match loop cutoff 1 init init with
  | none => none
  | some (st0, _) => st0[cap]?

/-- Outward `SwSci18` Rosser weighted-support update (`add_weighted_count_bin` in `O(cap)` list pass). -/
def swUpdWeightedRow18 (coeff : SwSci18) (kStart shift : Nat) (offsetZ : Int)
    (curB curD oldB oldD : List SwSci18) : List SwSci18 × List SwSci18 :=
  let rec go (k : Nat) (cBs cDs oBs oDs : List SwSci18) (aB aD : List SwSci18) :
      List SwSci18 × List SwSci18 :=
    match cBs, cDs with
    | cb :: cBs', cd :: cDs' =>
      let oBsNext := if k < shift then oBs else oBs.drop 1
      let oDsNext := if k < shift then oDs else oDs.drop 1
      if kStart ≤ k then
        match oBs, oDs with
        | ob :: _, od :: _ =>
          let addB := coeff.mul ob
          let addD := coeff.mul (od.add (ob.mulNat offsetZ.toNat))
          go (k + 1) cBs' cDs' oBsNext oDsNext (cb.add addB :: aB) (cd.add addD :: aD)
        | _, _ => go (k + 1) cBs' cDs' oBsNext oDsNext (cb :: aB) (cd :: aD)
      else go (k + 1) cBs' cDs' oBsNext oDsNext (cb :: aB) (cd :: aD)
    | _, _ => (aB.reverse, aD.reverse)
  go 0 curB curD oldB oldD [] []

def swAddWeightedBin18 (b0 b1 d0 d1 : List SwSci18) (cost : Nat) (coeffs : List SwSci18) :
    (List SwSci18 × List SwSci18) × (List SwSci18 × List SwSci18) :=
  if cost == 0 || b0.isEmpty then ((b0, b1), (d0, d1))
  else
    coeffs.foldl (fun (((cb0, cb1), (cd0, cd1)), r) coeff =>
      let shift := r * cost
      let k0 := swMinCap 0 r cost
      let k1 := swMinCap 1 r cost
      let (ob0, od0) := if r % 2 == 1 then (b1, d1) else (b0, d0)
      let (ob1, od1) := if r % 2 == 1 then (b0, d0) else (b1, d1)
      let (nb0, nd0) := swUpdWeightedRow18 coeff k0 shift shift cb0 cd0 ob0 od0
      let (nb1, nd1) := swUpdWeightedRow18 coeff k1 shift shift cb1 cd1 ob1 od1
      (((nb0, nb1), (nd0, nd1)), r + 1)) (((b0, b1), (d0, d1)), 1) |>.1

/-- Pre-verified folded-head seed rows for one `(stepInv, foldPrime, sigma, prim)` configuration:
    `headBins` is the number of initial bins folded, `rows0` / `rows1` are `(massSci, degSci)`
    indexed by capacity `0 .. maxK`, and `princMass` is the `u = ∅` principal mass subtracted at `cap`. -/
structure SwHeadSeed where
  headBins : Nat
  rows0    : List (SwSci18 × SwSci18)
  rows1    : List (SwSci18 × SwSci18)
  princLo  : Int  -- `SW18`-scaled lower bound on `|signed[0]| / denom` (0 if omitted conservatively)
  deriving DecidableEq, Repr

/-- Compute `r`-th weighted bin coefficient for bin `j` at exponent `sigmaNum / 4` (`sigmaNum ∈ {0..4}`). -/
def swWeightedBinCoeffs (stepInv j cap sigmaNum : Nat) (box : PrimeBinData) : List SwSci18 :=
  let rMax := cap / j
  if rMax == 0 then []
  else if sigmaNum == 0 then
    -- At `σ = 0`, `coeff_r = C(count, r)` using `box.countSci` (or `count^r / r!` upper bound)
    let cnt := SwSci18.ofSciHi box.countSci
    let rec go : Nat → Nat → SwSci18 → List SwSci18 → List SwSci18
      | 0, _, _, acc => acc.reverse
      | f + 1, r, cur, acc =>
        let nxt := (cur.mul cnt).divNatCeil r
        go f (r + 1) nxt (nxt :: acc)
    go rMax 1 SwSci18.one []
  else
    -- `e_r * exp((1 - σ) * r * j / stepInv)` where `e_r ≤ mass^r / r!`
    let mass18 := box.massHi * SW18_TO_10
    let coeffs := swBinElemCoeffs18 mass18 SW18 rMax
    coeffs.zipIdx.map fun (e18, idx) =>
      let r := idx + 1
      let expFac := expPosHiSci18 ((4 - sigmaNum) * r * j) (4 * stepInv)
      (SwSci18.of18 e18).mul expFac

/-- Run `weighted_support` DP for `σ = sigmaNum / 4` (`sigmaNum ∈ {0, 1, 2, 3, 4}`), returning
    `(countSci, logCountSci)` at capacity `cap`! -/
def runSwWeightedDp18 (grid : SharedPrimeGrid) (cutoff cap sigmaNum : Nat)
    (seedOpt : Option SwHeadSeed) : Option (SwSci18 × SwSci18) :=
  let (beginJ, b0, b1, d0, d1) :=
    match seedOpt with
    | none =>
      let ones := List.replicate (cap + 1) SwSci18.one
      let zeros := List.replicate (cap + 1) SwSci18.zero
      (1, ones, ones, zeros, zeros)
    | some sd =>
      let pad (rows : List (SwSci18 × SwSci18)) : List SwSci18 × List SwSci18 :=
        let last := rows.getLastD (SwSci18.one, SwSci18.zero)
        let padded := (List.range (cap + 1)).map fun k => rows.getD k last
        (padded.map Prod.fst, padded.map Prod.snd)
      let (sb0, sd0) := pad sd.rows0
      let (sb1, sd1) := pad sd.rows1
      (sd.headBins + 1, sb0, sb1, sd0, sd1)
  let rec loop : Nat → Nat → List SwSci18 → List SwSci18 → List SwSci18 → List SwSci18 →
      Option (List SwSci18 × List SwSci18)
    | 0, _, cb0, _, cd0, _ => some (cb0, cd0)
    | f + 1, j, cb0, cb1, cd0, cd1 =>
      match grid.bins.get j with
      | none => none
      | some box =>
        if bleInt box.massHi 0 then loop f (j + 1) cb0 cb1 cd0 cd1
        else
          let coeffs := swWeightedBinCoeffs grid.stepInv j cap sigmaNum box
          let ((nb0, nb1), (nd0, nd1)) := swAddWeightedBin18 cb0 cb1 cd0 cd1 j coeffs
          loop f (j + 1) nb0 nb1 nd0 nd1
  match loop (cutoff + 1 - beginJ) beginJ b0 b1 d0 d1 with
  | none => none
  | some (finalB, finalD) =>
    match finalB[cap]?, finalD[cap]? with
    | some cVal, some dVal =>
      let princLo := match seedOpt with | none => SW18 | some sd => sd.princLo
      some (cVal.sub18Lo princLo, dVal.divNatCeil grid.stepInv)
    | _, _ => none

/-- Geometry & certificate witness for one family inside a `SwitchGroupCert`. -/
structure SwitchFamSpec where
  qLo          : RatQ
  qHi          : RatQ
  rLo          : RatQ
  rHi          : RatQ
  sLo          : RatQ
  sHi          : RatQ
  trans        : RatQ
  midRamp      : RatQ
  longRamp     : RatQ
  longUpRamp   : RatQ
  isOuter      : Bool
  qrSpec       : QrCertSpec
  envSpecs     : List (Nat × EnvCertSpec)  -- `(envIdx, spec)` for every `EnvTab` index used by this family
  deriving DecidableEq, Repr

/-- Complete geometry & witness metadata for one `SwitchGroupCert`. -/
structure SwitchGroupMetaSpec where
  firstFineBin   : Nat
  lastFineBin    : Nat
  includeZeroMed : Bool
  missPrimes     : List Nat
  seed0          : Option SwHeadSeed
  seedQuarter    : Option SwHeadSeed
  seedHalf       : Option SwHeadSeed
  seed3Quarter   : Option SwHeadSeed
  seed1          : Option SwHeadSeed
  famSpecs       : List SwitchFamSpec
  deriving DecidableEq, Repr

/-- Outward `SW22` evaluation of `middle_ramp_mass` matching `verify_42p83_to_661.py` lines 1613–1630. -/
def middleRampMassHi22 (c : FiniteCellCert) (fs : SwitchFamSpec) (facDen : Nat) : Int :=
  let bQ : RatQ := ⟨c.bNum, c.bDen⟩
  let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  let expansion : RatQ := match c.mode with | .quad => RatQ.ofNat 0 | .linear => ⟨1, 1000⟩
  let qmass := harmonicsHi22 fs.qLo fs.qHi
  let strip1 := harmonicsHi22 (fs.rLo.sub fs.midRamp) fs.rLo
  let compLong := fs.trans.isPos && RatQ.lt fs.rHi fs.sLo
  let firstLongRamp := if compLong then fs.trans else fs.longRamp
  let firstLong := fs.sLo.sub firstLongRamp
  let topR := ((bQ.add expansion).sub fs.qLo).sub firstLong
  let strip :=
    if !fs.trans.isPos && RatQ.lt fs.rHi topR then
      strip1 + harmonicsHi22 fs.rHi (fs.rHi.add fs.midRamp)
    else strip1
  let zrec := expNegHi22 zQ.num.toNat zQ.den
  let removal :=
    if bleInt SW22 (2 * zrec) then SW22 * 10
    else SW22 + ceilDiv (zrec * SW22) (SW22 - 2 * zrec)
  let moment :=
    match c.mode with
    | .quad => 6 * betaMomentUpper18 firstLong bQ 0 * 10000
    | .linear => 2 * primeMomentCeiling22 firstLong
  let exp2 := ceilDiv (expPosHi28 (2 * expansion.num.toNat) expansion.den) 1000000
  let bfQ := bQ.div (RatQ.ofNat facDen)
  let bf22 := ceilDiv (bfQ.num * SW22) (bfQ.den : Int)
  let prod1 := mulHi22 bf22 qmass
  let prod2 := mulHi22 (mulHi22 prod1 strip) moment
  mulHi22 (mulHi22 prod2 removal) exp2

/-- Outward `SW18` evaluation of `middle_ramp_mass` matching `verify_42p83_to_661.py` lines 1613–1630. -/
def middleRampMassHi18 (c : FiniteCellCert) (fs : SwitchFamSpec) (facDen : Nat) : Int :=
  ceilDiv (middleRampMassHi22 c fs facDen) 10000

/-- Outward `SW18` evaluation of `smoothed_mass` strips + repeats + removal + `exp(2*expansion)`
    combined with the `triple_mass` center `centre18`. -/
def smoothedMassWithCentre18 (c : FiniteCellCert) (g : SwitchGroupCert)
    (famSpecs : List SwitchFamSpec) (centre18 : Int) : Int :=
  let bQ : RatQ := ⟨c.bNum, c.bDen⟩
  let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let expansion : RatQ := match c.mode with | .quad => RatQ.ofNat 0 | .linear => ⟨1, 1000⟩
  let top := bQ.add expansion
  let facOf : FamilyWitness → Nat
    | .single d _ _ => d
    | .double d _ _ _ _ => d
    | .hybrid d _ _ _ _ _ => d
  let stripsRaw22 := (g.families.zip famSpecs).foldl (fun acc (fw, fs) =>
    let compLong := fs.trans.isPos && RatQ.lt fs.rHi fs.sLo
    if compLong then acc
    else
      let s1 := harmonicsHi22 (fs.sLo.sub fs.longRamp) fs.sLo
      let s2 :=
        if !fs.trans.isPos && RatQ.lt fs.sHi ((top.sub fs.qLo).sub fs.rLo) then
          harmonicsHi22 fs.sHi (fs.sHi.add fs.longRamp)
        else 0
      let fQ := harmonicsHi22 fs.qLo fs.qHi
      acc + ceilDiv (mulHi22 fQ (s1 + s2)) ((facOf fw : Nat) : Int)) 0
  let moment22 :=
    match c.mode with
    | .quad => 6 * betaMomentUpper18 yQ bQ 0 * 10000
    | .linear => 2 * primeMomentCeiling22 yQ
  let b22 := ceilDiv (bQ.num * SW22) (bQ.den : Int)
  let strips22 := mulHi22 (mulHi22 stripsRaw22 b22) moment22
  let yrec22 := expNegHi22 yQ.num.toNat yQ.den
  let repCoeff : RatQ := match c.mode with | .quad => ⟨9, 2⟩ | .linear => RatQ.ofNat 6
  let repB22 := ceilDiv ((repCoeff.mul bQ).num * SW22) ((repCoeff.mul bQ).den : Int)
  let repeats22 :=
    if bleInt SW22 yrec22 then SW22 * 10
    else mulHi22 repB22 (ceilDiv (yrec22 * SW22) (SW22 - yrec22))
  let zrec22 := expNegHi22 zQ.num.toNat zQ.den
  let removal22 :=
    if bleInt SW22 (2 * zrec22) then SW22 * 10
    else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
  let exp2_22 := ceilDiv (expPosHi28 (2 * expansion.num.toNat) expansion.den) 1000000
  ceilDiv (mulHi22 (centre18 * 10000 + mulHi22 (strips22 + repeats22) removal22) exp2_22) 10000

/-- Check all `EnvTab` & `QrTab` entries referenced by a `FamilyWitness` plus `extraMainHi`. -/
def checkFamilyWitnessMeta (c : FiniteCellCert) (envTab : EnvTab) (qrTab : QrTab)
    (pmHi : Int) (fw : FamilyWitness) (fs : SwitchFamSpec) : Bool :=
  let checkEnvs := fs.envSpecs.all fun (idx, espec) =>
    match envTab.get idx with
    | none => false
    | some e => checkEnvEntryCert espec e
  let checkExtra (facDen : Nat) (extraMainHi : Int) : Bool :=
    let mrm18 := middleRampMassHi18 c fs facDen
    let prod18 := ceilDiv (mrm18 * pmHi) SCALE
    SwSci18.le18ScaleHi prod18 extraMainHi
  match fw with
  | .single _ qrIdx _ =>
    match qrTab.get qrIdx with
    | none => false
    | some qr => checkQrEntryCert fs.qrSpec qr && checkEnvs
  | .double facDen qrIdx _ _ extraMainHi =>
    match qrTab.get qrIdx with
    | none => false
    | some qr => checkQrEntryCert fs.qrSpec qr && checkEnvs && checkExtra facDen extraMainHi
  | .hybrid facDen sharp qrIdx _ _ extraMainHi =>
    match qrTab.get qrIdx with
    | none => false
    | some qr =>
      checkQrEntryCert fs.qrSpec qr && checkEnvs &&
      (if sharp then extraMainHi == 0 else checkExtra facDen extraMainHi)

/-- **Pure-Init Master Switch-Group Metadata Checker (`checkSwitchGroupMetaCert`)**:
    Verifies `swNormSci`, `endHi`, `volumeRatioHi`, `sieveGapHi`, Rosser conductor moments
    `m0..m1`, every `EnvTab` & `QrTab` entry referenced by `g.families`, and `extraMainHi`!
    (Takes an externally certified `centre18` for `triple_mass` over the fine grid, or `checkSmoothedMass`.) -/
def checkSwitchGroupMetaCert (c : FiniteCellCert) (grid : SharedPrimeGrid)
    (envTab : EnvTab) (qrTab : QrTab) (g : SwitchGroupCert)
    (metaSpec : SwitchGroupMetaSpec) (centre18 : Int) : Bool :=
  if g.families.length != metaSpec.famSpecs.length then false
  else
    let cutoff := (g.cap - 1) / 3
    let v18 := swComputeVolLo18 grid c.zBin
    let okNorm := checkSwNormCert c v18
    let okEnd := checkEndFeeCert c g
    let okVR := checkVolumeRatioCert c grid g metaSpec.missPrimes
    let okGap :=
      match runSwGapDp18 grid cutoff g.cap with
      | none => false
      | some gap18 => SwSci18.le18ScaleHi gap18 g.sieveGapHi
    let checkMomPair (sigmaNum : Nat) (seedOpt : Option SwHeadSeed) (target : SciHi × SciHi) : Bool :=
      -- Skip `mQuarter`/`mThreeQuarter` when zero (non-hybrid groups leave them `(0, 0)`)
      if target.1 == SciHi.zero && target.2 == SciHi.zero then true
      else match runSwWeightedDp18 grid cutoff g.cap sigmaNum seedOpt with
        | none => false
        | some (cSci, lSci) => cSci.leSciHi target.1 && lSci.leSciHi target.2
    let okMoms :=
      checkMomPair 0 metaSpec.seed0 g.m0 &&
      checkMomPair 1 metaSpec.seedQuarter g.mQuarter &&
      checkMomPair 2 metaSpec.seedHalf g.mHalf &&
      checkMomPair 3 metaSpec.seed3Quarter g.mThreeQuarter &&
      checkMomPair 4 metaSpec.seed1 g.m1
    let pmHi := ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE
    let okFams := (g.families.zip metaSpec.famSpecs).all fun (fw, fs) =>
      checkFamilyWitnessMeta c envTab qrTab pmHi fw fs
    let sm18 := smoothedMassWithCentre18 c g metaSpec.famSpecs centre18
    let okSM := SwSci18.le18ScaleHi sm18 g.smoothedMassHi
    okNorm && okEnd && okVR && okGap && okMoms && okFams && okSM

/-! ## Section 7: Full 28-Digit `SwBin18` Checkers (Zero-Drift Across 500-Bin Rosser DP) -/

/-- High-precision (`SW28 = 10^28`) prime-bin enclosure matching `PrimeBin` in `verify_42p83_to_661.py`
    and `PrimeBin18` in `OrdinaryCertCheck.lean` (zero drift across 500-bin Rosser DP). -/
structure SwBin18 where
  small        : List Nat
  exactCount   : Nat
  restCountSci : SwSci18
  restMassHi28 : Int
  survLo28     : Int
  survHi28     : Int
  deriving DecidableEq, Repr, Inhabited

/-- Compute certified `SW28`-scaled volume lower bound `∏_{j=1}^{zBin} survLo28_j / SW28`. -/
def computeVolLo28 (binOf : Nat → SwBin18) (zBin : Nat) : Int :=
  let rec loop : Nat → Nat → Int → Int
    | 0, _, acc => acc
    | f + 1, j, acc =>
      let b := binOf j
      loop f (j + 1) ((acc * b.survLo28) / SW28)
  loop zBin 1 SW28

/-- Certified `SW28` upper bound on `missing_factor` matching `verify_42p83_to_661.py` lines 1088–1106. -/
def missingFactorHi28 (c : FiniteCellCert) (cutoff : Nat) (missPrimes : List Nat) : Option Int :=
  if cutoff == c.zBin then some SW28
  else if c.stepInv == 0 || c.bDen == 0 || c.zBin == 0 then none
  else
    let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    if !missPrimes.isEmpty then
      let (eZHi, eZExp) := expPosHi20 c.zBin c.stepInv
      let ezSci := SwSci18.normPos eZHi eZExp
      let gtExpZ (p : Nat) : Bool := ezSci.ltNat p
      let rec checkPrimes (prev : Nat) (ps : List Nat) (prodAcc : Nat) (massAcc : Int) : Option (Nat × Nat × Int) :=
        match ps with
        | [] => none
        | [pLast] =>
          if Nat.ble 3 pLast && prev < pLast && (prev > 0 || gtExpZ pLast) then
            some (pLast, prodAcc * pLast, massAcc)
          else none
        | p :: rest =>
          if Nat.ble 3 p && prev < p && (prev > 0 || gtExpZ p) then
            let m' := ceilDiv (massAcc * ((p - 1 : Nat) : Int)) ((p - 2 : Nat) : Int)
            checkPrimes p rest (prodAcc * p) m'
          else none
      match checkPrimes 0 missPrimes 1 SW28 with
      | none => none
      | some (pLast, prodStop, mass28) =>
        let (eBHi, eBExp) := expPosHi20 c.bNum c.bDen
        let ebSci := SwSci18.normPos eBHi eBExp
        let (eCutHi, eCutExp) := expPosHi20 cutoff c.stepInv
        let eCutSci := SwSci18.normPos eCutHi eCutExp
        if ebSci.leNat prodStop || eCutSci.ltNat pLast then some mass28 else none
    else
      -- Analytic `missing_factor_analytic_bound`: `exp((b / zlog) * exp(-zlog) / (1 - 2 * exp(-zlog)))`
      let szHi := expNegHi22 c.zBin c.stepInv
      if bleInt SW22 (2 * szHi) then none
      else
        let ratio := ceilDiv (szHi * SW22) (SW22 - 2 * szHi)
        let bz22 := ceilDiv ((bQ.div zQ).num * SW22) ((bQ.div zQ).den : Int)
        let expo := mulHi22 bz22 ratio
        if bleInt (SW22 * 4000) expo then none
        else some (expPosHi28 expo.toNat SW_PREC)

/-- Full 28-digit verification of `g.volumeRatioHi` using `SwBin18.survHi28` and `missingFactorHi28`. -/
def checkVolumeRatioCert28 (c : FiniteCellCert) (binOf : Nat → SwBin18) (g : SwitchGroupCert)
    (missPrimes : List Nat) : Bool :=
  if c.stepInv == 0 || bltInt g.volumeRatioHi 0 then false
  else
    let cutoff := (g.cap - 1) / 3
    if cutoff < c.zBin then false
    else
      let rec prodSurv : Nat → Nat → Int → Int
        | 0, _, acc => acc
        | f + 1, j, acc =>
          let b := binOf j
          prodSurv f (j + 1) (mulHi28 acc b.survHi28)
      let surv28 := prodSurv (cutoff - c.zBin) (c.zBin + 1) SW28
      match missingFactorHi28 c cutoff missPrimes with
      | none => false
      | some mf28 =>
        bleInt (ceilDiv (mulHi28 surv28 mf28) SW18) g.volumeRatioHi

/-- Exact `SW28`-scaled elementary symmetric polynomials `e_1, ..., e_{min(rMax, ps.length)}` of `1/(p-1)`. -/
def exactElemTail28 (ps : List Nat) (rMax : Nat) : List Int :=
  if rMax == 0 || ps.isEmpty then []
  else
    let init : List Int := SW28 :: List.replicate (min rMax ps.length) 0
    let final := ps.foldl (fun coeffs p =>
      let prevs := (0 : Int) :: coeffs.take (coeffs.length - 1)
      (coeffs.zip prevs).map fun (c, prev) =>
        c + ceilDiv prev ((p - 1 : Nat) : Int)) init
    final.drop 1

/-- Outward `SW28` moment upper bounds `mass^r / r!` (`r = 1 .. rMax`). -/
def swBinElemCoeffs28 (massHi28 : Int) (rMax : Nat) : List Int :=
  if rMax == 0 || bleInt massHi28 0 then []
  else
    let rec go : Nat → Nat → Int → List Int → List Int
      | 0, _, _, acc => acc.reverse
      | f + 1, r, topPrev, acc =>
        let topR := ceilDiv (topPrev * massHi28) (SW28 * (r : Int))
        go f (r + 1) topR (topR :: acc)
    go rMax 1 SW28 []

/-- Exact convolution of `small` and `rest` elementary symmetric tails (`SW28`-scaled) up to `rMax`. -/
def convolveElem28 (smallTail restTail : List Int) (rMax : Nat) : List Int :=
  if rMax == 0 then []
  else if smallTail.isEmpty then restTail.take rMax
  else if restTail.isEmpty then smallTail.take rMax
  else
    let sArr := (SW28 :: smallTail).toArray
    let rArr := (SW28 :: restTail).toArray
    let maxR := min rMax (smallTail.length + restTail.length)
    (List.range maxR).map fun idx =>
      let r := idx + 1
      let lo := if r ≤ restTail.length then 0 else r - restTail.length
      let hi := min r smallTail.length
      let rec sumLoop (fuel k : Nat) (acc : Int) : Int :=
        match fuel with
        | 0 => acc
        | f + 1 =>
          if hi < k then acc
          else
            let term := mulHi28 (sArr.getD k 0) (rArr.getD (r - k) 0)
            sumLoop f (k + 1) (acc + term)
      sumLoop (hi + 1 - lo) lo 0

def swUpdGapRow28 (coeffHi : Int) (kStart shift addFirst addStop : Nat) (cur old : List Int) : List Int :=
  let rec go (k : Nat) (cs os : List Int) (acc : List Int) : List Int :=
    match cs with
    | [] => acc.reverse
    | cVal :: cs' =>
      let osNext := if k < shift then os else os.drop 1
      let v1 :=
        if kStart ≤ k then
          match os with
          | [] => cVal
          | oVal :: _ => cVal + mulHi28 coeffHi oVal
        else cVal
      let v2 := if addFirst ≤ k && k < addStop then v1 + coeffHi else v1
      go (k + 1) cs' osNext (v2 :: acc)
  go 0 cur old []

def swAddGapBin28 (st0 st1 : List Int) (cost : Nat) (coeffsTail : List Int) (survLo28 : Int) :
    List Int × List Int :=
  let size := st0.length
  if cost == 0 || size == 0 || bleInt survLo28 0 then (st0, st1)
  else
    let (raw0, raw1) := coeffsTail.foldl (fun ((c0, c1), r) coeffHi =>
      if coeffHi == 0 then ((c0, c1), r + 1)
      else
        let shift := r * cost
        let k0 := swMinCap 0 r cost
        let k1 := swMinCap 1 r cost
        let addEnd := min size ((r + 2) * cost + 1)
        let old0 := if r % 2 == 1 then st1 else st0
        let old1 := if r % 2 == 1 then st0 else st1
        let (f0, e0) :=
          if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost, addEnd)
          else (size, 0)
        let (f1, e1) :=
          if r % 2 == 0 then (swMinCap 1 (r - 1) cost, addEnd)
          else (size, 0)
        let n0 := swUpdGapRow28 coeffHi k0 shift f0 e0 c0 old0
        let n1 := swUpdGapRow28 coeffHi k1 shift f1 e1 c1 old1
        ((n0, n1), r + 1)) ((st0, st1), 1) |>.1
    (raw0.map (fun v => divHi28 v survLo28), raw1.map (fun v => divHi28 v survLo28))

/-- Full 28-digit Rosser upper gap DP using `SwBin18` (`0` rounding drift across 500 bins). -/
def runSwGapDp28 (binOf : Nat → SwBin18) (cutoff cap : Nat) : Option Int :=
  let init := List.replicate (cap + 1) (0 : Int)
  let rec loop : Nat → Nat → List Int → List Int → List Int × List Int
    | 0, _, st0, st1 => (st0, st1)
    | f + 1, j, st0, st1 =>
      let b := binOf j
      let rMax := cap / j
      if rMax == 0 || (b.small.isEmpty && bleInt b.restMassHi28 0) then
        loop f (j + 1) st0 st1
      else
        let sTail := exactElemTail28 b.small rMax
        let rTail := swBinElemCoeffs28 b.restMassHi28 rMax
        let coeffs := convolveElem28 sTail rTail rMax
        let (n0, n1) := swAddGapBin28 st0 st1 j coeffs b.survLo28
        loop f (j + 1) n0 n1
  (loop cutoff 1 init init).1[cap]?

/-- Outward `SwSci18` binomial coefficients `C(cnt, 1), ..., C(cnt, min(cnt, rMax))` (normalized at every step!). -/
def exactCombCoeffs (cnt rMax : Nat) : List SwSci18 :=
  let lim := min cnt rMax
  let rec go : Nat → Nat → SwSci18 → List SwSci18 → List SwSci18
    | 0, _, _, acc => acc.reverse
    | f + 1, r, cur, acc =>
      let nxt := (cur.mulNat (cnt + 1 - r)).divNatCeil r
      go f (r + 1) nxt (nxt :: acc)
  go lim 1 SwSci18.one []

/-- Exact `SwBin18`-backed weighted-support bin coefficients at `σ = sigmaNum / 4`. -/
def swWeightedBinCoeffsOf (stepInv j cap sigmaNum : Nat) (b : SwBin18) : List SwSci18 :=
  let rMax := cap / j
  if rMax == 0 then []
  else if sigmaNum == 0 then
    if b.exactCount > 0 then exactCombCoeffs b.exactCount rMax
    else
      let cnt := (SwSci18.ofNat b.small.length).add b.restCountSci
      if bleInt cnt.mant 0 then []
      else if bleInt (-25) cnt.exp10 && bleInt cnt.exp10 0 then
        -- Exact integer ceiling `cNat` (`≤ 10^19`) so `C(cNat, r)` matches `comb(count_upper, r)` exactly!
        let cNat := (ceilDiv cnt.mant (swPow10Int (-cnt.exp10).toNat)).toNat
        exactCombCoeffs cNat rMax
      else
        let rec go : Nat → Nat → SwSci18 → List SwSci18 → List SwSci18
          | 0, _, _, acc => acc.reverse
          | f + 1, r, cur, acc =>
            let nxt := (cur.mul cnt).divNatCeil r
            go f (r + 1) nxt (nxt :: acc)
        go rMax 1 SwSci18.one []
  else
    let sTail := exactElemTail28 b.small rMax
    let rTail := swBinElemCoeffs28 b.restMassHi28 rMax
    let coeffs := convolveElem28 sTail rTail rMax
    coeffs.zipIdx.map fun (e28, idx) =>
      let r := idx + 1
      let expFac := expPosHiSci18 ((4 - sigmaNum) * r * j) (4 * stepInv)
      (SwSci18.normPos e28 (-28)).mul expFac

/-- Fast `Array`-backed `weighted_support` DP using `SwBin18` (identical outward arithmetic to `swAddWeightedBin18`,
    O(1) random access with zero list-copying overhead on `cap ≤ 7400`). -/
def swAddWeightedBinArr (b0 b1 d0 d1 : Array SwSci18) (cost : Nat) (coeffs : List SwSci18) :
    (Array SwSci18 × Array SwSci18) × (Array SwSci18 × Array SwSci18) := Id.run do
  let sz := b0.size
  if cost == 0 || sz == 0 then return ((b0, b1), (d0, d1))
  let mut cb0 := b0
  let mut cb1 := b1
  let mut cd0 := d0
  let mut cd1 := d1
  let mut r := 1
  for coeff in coeffs do
    let shift := r * cost
    let k0 := swMinCap 0 r cost
    let k1 := swMinCap 1 r cost
    let (ob0, od0) := if r % 2 == 1 then (b1, d1) else (b0, d0)
    let (ob1, od1) := if r % 2 == 1 then (b0, d0) else (b1, d1)
    if k0 < sz then
      for k in [k0:sz] do
        let ob := ob0.getD (k - shift) SwSci18.zero
        let od := od0.getD (k - shift) SwSci18.zero
        cb0 := cb0.set! k ((cb0.getD k SwSci18.zero).add (coeff.mul ob))
        cd0 := cd0.set! k ((cd0.getD k SwSci18.zero).add (coeff.mul (od.add (ob.mulNat shift))))
    if k1 < sz then
      for k in [k1:sz] do
        let ob := ob1.getD (k - shift) SwSci18.zero
        let od := od1.getD (k - shift) SwSci18.zero
        cb1 := cb1.set! k ((cb1.getD k SwSci18.zero).add (coeff.mul ob))
        cd1 := cd1.set! k ((cd1.getD k SwSci18.zero).add (coeff.mul (od.add (ob.mulNat shift))))
    r := r + 1
  return ((cb0, cb1), (cd0, cd1))

/-- Full high-precision `weighted_support` DP using `SwBin18` (`0` drift across 500 bins). -/
def runSwWeightedDp18Of (stepInv : Nat) (binOf : Nat → SwBin18) (cutoff cap sigmaNum : Nat)
    (seedOpt : Option SwHeadSeed) : Option (SwSci18 × SwSci18) := Id.run do
  let sz := cap + 1
  let (beginJ, cb0Init, cb1Init, cd0Init, cd1Init) :=
    match seedOpt with
    | none =>
      let ones := Array.replicate sz SwSci18.one
      let zeros := Array.replicate sz SwSci18.zero
      (1, ones, ones, zeros, zeros)
    | some sd =>
      let pad (rows : List (SwSci18 × SwSci18)) : Array SwSci18 × Array SwSci18 :=
        let arr := rows.toArray
        let last := arr.back?.getD (SwSci18.one, SwSci18.zero)
        let rb := Array.ofFn (n := sz) fun i => (arr.getD i.1 last).1
        let rd := Array.ofFn (n := sz) fun i => (arr.getD i.1 last).2
        (rb, rd)
      let (sb0, sd0) := pad sd.rows0
      let (sb1, sd1) := pad sd.rows1
      (sd.headBins + 1, sb0, sb1, sd0, sd1)
  let mut cb0 := cb0Init
  let mut cb1 := cb1Init
  let mut cd0 := cd0Init
  let mut cd1 := cd1Init
  for j in [beginJ:cutoff + 1] do
    let b := binOf j
    if !(b.small.isEmpty && bleInt b.restMassHi28 0 && b.exactCount == 0 && bleInt b.restCountSci.mant 0) then
      let coeffs := swWeightedBinCoeffsOf stepInv j cap sigmaNum b
      let ((nb0, nb1), (nd0, nd1)) := swAddWeightedBinArr cb0 cb1 cd0 cd1 j coeffs
      cb0 := nb0; cb1 := nb1; cd0 := nd0; cd1 := nd1
  let princLo := match seedOpt with | none => SW18 | some sd => sd.princLo
  return some ((cb0.getD cap SwSci18.zero).sub18Lo princLo, (cd0.getD cap SwSci18.zero).divNatCeil stepInv)

end BuchstabSwitchingK2.FiniteSlabs
