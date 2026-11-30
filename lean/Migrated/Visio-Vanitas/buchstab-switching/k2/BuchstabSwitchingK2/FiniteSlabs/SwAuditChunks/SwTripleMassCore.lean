import BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvBMaxFix
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrAll

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fast `O(1)`-per-`j` Pure-Kernel GMP-`Nat` Switched Triple-Mass Engine (`SwTripleMassCore.lean`)

Zero-Mathlib (`Init`-only), zero-`Array.getD`, zero-per-`j`-`RatQ`, zero-per-`j`-Taylor-`exp`,
all-`Nat` GMP-primitive inner loop (`Nat.add`/`Nat.mul`/`Nat.div`/`Nat.sub`) certifying
`smoothedMass ≤ g.smoothedMassHi / SCALE` across all 18 chunks (`4e18` to `10^1600`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. Pure-`Nat` GMP `SW18` Arithmetic & Sign-Aware Interval Arithmetic -/

def S18N : Nat := 1000000000000000000

@[inline] def mulLoN (a b : Nat) : Nat := (a * b) / S18N
@[inline] def mulHiN (a b : Nat) : Nat := (a * b + S18N - 1) / S18N
@[inline] def ceilDivN (a b : Nat) : Nat := (a + b - 1) / b
@[inline] def divHiN (a b : Nat) : Nat := (a * S18N + b - 1) / b
@[inline] def absDiffN (a b : Nat) : Nat := if a ≤ b then b - a else a - b

def ceilDivS (x d : Int) : Int :=
  match x, d with
  | .ofNat a, .ofNat b => .ofNat (ceilDivN a b)
  | .negSucc a, .ofNat b => -(.ofNat ((a + 1) / b))
  | _, _ => if bleInt 0 x then (x + d - 1) / d else -((-x) / d)

def floorDivS (x d : Int) : Int :=
  match x, d with
  | .ofNat a, .ofNat b => .ofNat (a / b)
  | .negSucc a, .ofNat b => -(.ofNat (ceilDivN (a + 1) b))
  | _, _ => if bleInt 0 x then x / d else -((-x + d - 1) / d)

/-- Direct GMP-`Nat` signed `SW18` outward upper product (zero `Int.mul`/`Int.tdiv`!). -/
def mulHi18S (a b : Int) : Int :=
  match a, b with
  | .ofNat x, .ofNat y => .ofNat (mulHiN x y)
  | .negSucc x, .negSucc y => .ofNat (mulHiN (x + 1) (y + 1))
  | .ofNat x, .negSucc y => -(.ofNat (mulLoN x (y + 1)))
  | .negSucc x, .ofNat y => -(.ofNat (mulLoN (x + 1) y))

/-- Direct GMP-`Nat` signed `SW18` outward lower product (zero `Int.mul`/`Int.tdiv`!). -/
def mulLo18S (a b : Int) : Int :=
  match a, b with
  | .ofNat x, .ofNat y => .ofNat (mulLoN x y)
  | .negSucc x, .negSucc y => .ofNat (mulLoN (x + 1) (y + 1))
  | .ofNat x, .negSucc y => -(.ofNat (mulHiN x (y + 1)))
  | .negSucc x, .ofNat y => -(.ofNat (mulHiN (x + 1) y))

def absInt (x : Int) : Int :=
  match x with | .ofNat a => .ofNat a | .negSucc a => .ofNat (a + 1)

structure IntIv where
  lo : Int
  hi : Int

def IntIv.add (x y : IntIv) : IntIv := ⟨x.lo + y.lo, x.hi + y.hi⟩
def IntIv.sub (x y : IntIv) : IntIv := ⟨x.lo - y.hi, x.hi - y.lo⟩

/-- Fast sign-aware outward `SW18` interval product using GMP `mulLo18S`/`mulHi18S`. -/
def IntIv.mul18 (x y : IntIv) : IntIv :=
  match x.lo, x.hi with
  | .ofNat xl, .ofNat xh =>
    match y.lo, y.hi with
    | .ofNat yl, .ofNat yh => ⟨.ofNat (mulLoN xl yl), .ofNat (mulHiN xh yh)⟩
    | .negSucc yl, .negSucc yh => ⟨-(.ofNat (mulHiN xh (yl + 1))), -(.ofNat (mulLoN xl (yh + 1)))⟩
    | .negSucc yl, .ofNat yh => ⟨-(.ofNat (mulHiN xh (yl + 1))), .ofNat (mulHiN xh yh)⟩
    | _, _ => ⟨mulLo18S x.hi y.lo, mulHi18S x.hi y.hi⟩
  | .negSucc xl, .negSucc xh =>
    match y.lo, y.hi with
    | .ofNat yl, .ofNat yh => ⟨-(.ofNat (mulHiN (xl + 1) yh)), -(.ofNat (mulLoN (xh + 1) yl))⟩
    | .negSucc yl, .negSucc yh => ⟨.ofNat (mulLoN (xh + 1) (yh + 1)), .ofNat (mulHiN (xl + 1) (yl + 1))⟩
    | .negSucc yl, .ofNat yh => ⟨-(.ofNat (mulHiN (xl + 1) yh)), .ofNat (mulHiN (xl + 1) (yl + 1))⟩
    | _, _ => ⟨mulLo18S x.lo y.hi, mulHi18S x.lo y.lo⟩
  | _, _ =>
    let p1 := mulLo18S x.lo y.lo
    let p2 := mulLo18S x.lo y.hi
    let p3 := mulLo18S x.hi y.lo
    let p4 := mulLo18S x.hi y.hi
    let q1 := mulHi18S x.lo y.lo
    let q2 := mulHi18S x.lo y.hi
    let q3 := mulHi18S x.hi y.lo
    let q4 := mulHi18S x.hi y.hi
    ⟨min (min p1 p2) (min p3 p4), max (max q1 q2) (max q3 q4)⟩

def IntIv.scaleNat (x : IntIv) (c : Nat) : IntIv :=
  ⟨x.lo * (c : Int), x.hi * (c : Int)⟩

/-- Exact `SW18` upper bound on the uniform Abel error from `PrimeGridMidSound`:
    `(199 / 5000) * ((3*u + 6)*exp(-u/2) - (v + 6)*exp(-v/2)) + 6 / (u * exp u)` for `19 ≤ u ≤ v`. -/
def abelDeltaHi18 (u v : RatQ) : Nat :=
  if !u.isPos || !v.isPos then S18N
  else
    let t1 := mulHiN (((RatQ.ofNat 3).mul u).add (RatQ.ofNat 6)).to18Hi.toNat
                     (expNegHi18 u.num.toNat (2 * u.den)).toNat
    let t2 := mulLoN (v.add (RatQ.ofNat 6)).to18Lo.toNat
                     (expNegLo18 v.num.toNat (2 * v.den)).toNat
    let diff := t1 - t2
    let main := ceilDivN (199 * diff) 5000
    let tail := mulHiN ((RatQ.ofNat 6).div u).to18Hi.toNat (expNegHi18 u.num.toNat u.den).toNat
    main + tail

/-- Zero-`RatQ`, zero-`exp` pure-`Nat` `abelDelta` from precomputed `t1U`, `tailU`, `vLo18`, `eHalfVLo`. -/
@[inline] def abelDeltaFromPre18 (t1U tailU vLo18 eHalfVLo : Nat) : Nat :=
  let t2 := mulLoN (vLo18 + 6 * S18N) eHalfVLo
  ceilDivN (199 * (t1U - t2)) 5000 + tailU

/-- Fast 5-term pure-`Nat` `SW18` enclosure of `log(k / (k - 1)) = -log(1 - 1 / k)` for `k ≥ 2`. -/
def fastLogRatioLo18 (k : Nat) : Nat :=
  if k ≤ 1 then 0
  else
    let k2 := k * k
    let k3 := k2 * k
    let k4 := k2 * k2
    S18N / k + S18N / (2 * k2) + S18N / (3 * k3) + S18N / (4 * k4)

def fastLogRatioHi18 (k : Nat) : Nat :=
  if k ≤ 1 then 0
  else
    let k2 := k * k
    let k3 := k2 * k
    let k4 := k2 * k2
    ceilDivN S18N k + ceilDivN S18N (2 * k2) + ceilDivN S18N (3 * k3) +
      ceilDivN S18N (4 * k4) + ceilDivN S18N (5 * k4 * (k - 1))

/-- Keep exact `Int` signature for `SwInv128Sound.sumInv128Group_valid`. -/
def sumInv128Group (inv128 : Nat → Int) (base : Nat) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => sumInv128Group inv128 (base + 1) n (acc + inv128 base)

def sumInv128GroupNat (inv128 : Nat → Int) (base : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => sumInv128GroupNat inv128 (base + 1) n (acc + (inv128 base).toNat)

@[inline] def gridBinMassBoundsN (inv128 : Nat → Int) (fsi k : Nat) : Nat × Nat :=
  if k ≤ 19 * fsi then
    let step := 128 / fsi
    let m := sumInv128GroupNat inv128 ((k - 1) * step + 1) step 0
    (m, m)
  else
    (fastLogRatioLo18 k, fastLogRatioHi18 k)

/-! ## 2. Exact Rational `Quad` Coefficients & Pure-`Nat` `normPrimePowerNat18` -/

structure QuadCoeff4 where
  a1 : RatQ
  a2 : RatQ
  a3 : RatQ
  a4 : RatQ

structure QuadCoeff4Nat where
  a1Hi : Nat
  a2Hi : Nat
  a3Hi : Nat
  a4Hi : Nat

def addQuadP (power : Nat) (mult : RatQ) (isUp : Bool) (A : QuadCoeff4) : QuadCoeff4 :=
  let q : RatQ := RatQ.ofNat (power + 1)
  let q2 := q.mul q
  let q3 := q2.mul q
  let q4 := q3.mul q
  let c4 : RatQ := RatQ.ofNat (if isUp then 8 else 6)
  ⟨A.a1.add (mult.div q), A.a2.add (mult.div q2),
   A.a3.add ((mult.mul (RatQ.ofNat 2)).div q3), A.a4.add ((mult.mul c4).div q4)⟩

def quadRatCoeffs (bQ : RatQ) : QuadCoeff4 :=
  let invB := (RatQ.ofNat 1).div bQ
  let negInvB (j : Nat) : RatQ :=
    let p := invB.div (RatQ.ofNat j)
    ⟨-p.num, p.den⟩
  let A0 : QuadCoeff4 := ⟨⟨0,1⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨0,1⟩⟩
  let A1 := addQuadP 1 ⟨1,1⟩ true A0
  let A2 := addQuadP 2 ⟨-1,1⟩ false A1
  let A3 := addQuadP 3 (invB.div ⟨1,1⟩) true (addQuadP 2 (negInvB 1) false A2)
  let A4 := addQuadP 4 (invB.div ⟨2,1⟩) true (addQuadP 3 (negInvB 2) false A3)
  let A5 := addQuadP 5 (invB.div ⟨3,1⟩) true (addQuadP 4 (negInvB 3) false A4)
  addQuadP 6 (invB.div ⟨4,1⟩) true (addQuadP 5 (negInvB 4) false A5)

def quadCeQ (bQ : RatQ) : RatQ :=
  let term (jj : Nat) : RatQ :=
    let p1 := jj + 2
    let p2 := jj + 1
    let t1 : RatQ := ⟨(4 * p1 + 1 : Int), 25 * (2 * p1 + 1)⟩
    let t2 : RatQ := ⟨(4 * p2 + 1 : Int), 25 * (2 * p2 + 1)⟩
    (t1.add t2).div (bQ.mul (RatQ.ofNat jj))
  let base : RatQ := (⟨5, 75⟩ : RatQ).add ⟨9, 125⟩
  (((base.add (term 1)).add (term 2)).add (term 3)).add (term 4)

def quadC2Hi18 (bQ uMin : RatQ) : Nat :=
  let invB18 := ((RatQ.ofNat 1).div bQ).to18Hi.toNat
  let uM8 := uMin.sub (RatQ.ofNat 8)
  let e1 := if uM8.isNonneg then (expNegHi18 uM8.num.toNat uM8.den).toNat else S18N
  let e2 := mulHiN e1 e1
  let e3 := mulHiN e2 e1
  let e4 := mulHiN e3 e1
  let e5 := mulHiN e4 e1
  let s1 := mulHiN (2 * (e2 + e1)) invB18
  let s2 := mulHiN (ceilDivN (2 * (e3 + e2)) 2) invB18
  let s3 := mulHiN (ceilDivN (2 * (e4 + e3)) 3) invB18
  let s4 := mulHiN (ceilDivN (2 * (e5 + e4)) 4) invB18
  2 * S18N + 2 * e1 + s1 + s2 + s3 + s4

/-- Pure-`Nat` upper bound on `kept(u)` given `uLo18 > 0` (`uLo18 / SW18 ≤ u`)! -/
def keptBoundNat18 (Ai : QuadCoeff4Nat) (isLin : Bool) (expAtUmin18 uLo18 : Nat) : Nat :=
  if uLo18 == 0 then 0
  else
    let inv1 := divHiN S18N uLo18
    let inv2 := mulHiN inv1 inv1
    let inv3 := mulHiN inv2 inv1
    let rat :=
      if isLin then
        mulHiN Ai.a1Hi inv1 + mulHiN Ai.a2Hi inv2 + mulHiN Ai.a3Hi inv3
      else
        let inv4 := mulHiN inv2 inv2
        mulHiN Ai.a1Hi inv1 + mulHiN Ai.a2Hi inv2 + mulHiN Ai.a3Hi inv3 + mulHiN Ai.a4Hi inv4
    rat + expAtUmin18

/-- Pure-`Nat` GMP `normPrimePowerBounds18` at `rl = rNum / fsiR` (`rNum > 0`)! -/
@[inline] def normPrimePowerNat18 (rNum fsiR power eHalfHi eM8PowHi : Nat) : Nat × Nat :=
  let dNum := (power + 1) * rNum
  let invDLo := (fsiR * S18N) / dNum
  let invDHi := ceilDivN (fsiR * S18N) dNum
  let invD2Lo := mulLoN invDLo invDLo
  let invD2Hi := mulHiN invDHi invDHi
  let invD3Lo := mulLoN invD2Lo invDLo
  let invD3Hi := mulHiN invD2Hi invDHi
  let invD4Lo := mulLoN invD2Lo invD2Lo
  let invD4Hi := mulHiN invD2Hi invD2Hi
  let mainLo := invDLo + invD2Lo + 2 * invD3Lo + 6 * invD4Lo
  let mainHi := invDHi + invD2Hi + 2 * invD3Hi + 8 * invD4Hi
  let facRlHi := ceilDivN ((4 * power + 1) * rNum * S18N) (25 * (2 * power + 1) * fsiR)
  let err := mulHiN facRlHi eHalfHi + 2 * eM8PowHi
  (mainLo - err, mainHi + err)

/-! ## 3. All-`Nat` 1D `r`-Grid Cumulative Table (`RRow`) & Two-Pointer `List` Zipper -/

structure Pm7 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat

def Pm7.zero : Pm7 := ⟨0, 0, 0, 0, 0, 0, 0⟩

structure RRow where
  k : Nat
  pk0 : Nat
  pk1Pos : Nat
  pk1Neg : Nat
  pe0 : Nat
  pe1 : Nat
  pmH : Pm7
  pmL : Pm7
  pr1B : Nat
  pr2B : Nat
  p1LoAt : Nat
  p2HiAt : Nat
  eHalfKLo : Nat

def RRow.zero (k0 : Nat) : RRow :=
  ⟨k0, 0, 0, 0, 0, 0, Pm7.zero, Pm7.zero, 0, 0, 0, 0, 0⟩

structure RTable where
  fsiR : Nat
  kStart : Nat
  kEnd : Nat
  blkSize : Nat
  rRef : RatQ
  rScaleNat : Nat
  rScale : RatQ
  isLin : Bool
  monoOk : Bool
  fwdRows : List RRow
  revRows : List RRow

/-- Step one linear row in pure `Nat` GMP arithmetic (destructuring `prev` to prevent thunk chains!). -/
def stepRRowLin (inv128 : Nat → Int) (fsiR kStart blkSize tDen : Nat)
    (s4Lo s4Hi snHalfHi snHalfLo sn2Hi : Nat)
    (k prevBlk : Nat) (prev : RRow)
    (e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi : Nat) (monoOk : Bool) :
    RRow × Nat × Nat × Nat × Nat × Nat × Nat × Bool :=
  let (mLo, mHi) := gridBinMassBoundsN inv128 fsiR k
  let dk := k - kStart
  let t1H := ceilDivN (dk * S18N) tDen
  let t1L := (dk * S18N) / tDen
  let t2H := mulHiN t1H t1H; let t2L := mulLoN t1L t1L
  let t3H := mulHiN t2H t1H; let t3L := mulLoN t2L t1L
  let t4H := mulHiN t3H t1H; let t4L := mulLoN t3L t1L
  let t5H := mulHiN t4H t1H; let t5L := mulLoN t4L t1L
  let t6H := mulHiN t5H t1H; let t6L := mulLoN t5L t1L
  let ⟨h0, h1, h2, h3, h4, h5, h6⟩ := prev.pmH
  let ⟨l0, l1, l2, l3, l4, l5, l6⟩ := prev.pmL
  let pmH' : Pm7 := ⟨h0 + mHi, h1 + mulHiN mHi t1H, h2 + mulHiN mHi t2H, h3 + mulHiN mHi t3H,
    h4 + mulHiN mHi t4H, h5 + mulHiN mHi t5H, h6 + mulHiN mHi t6H⟩
  let pmL' : Pm7 := ⟨l0 + mLo, l1 + mulLoN mLo t1L, l2 + mulLoN mLo t2L, l3 + mulLoN mLo t3L,
    l4 + mulLoN mLo t4L, l5 + mulLoN mLo t5L, l6 + mulLoN mLo t6L⟩
  let bIdx := (k - 1) / blkSize
  let isNewBlk := (k == kStart) || (bIdx != prevBlk)
  let cur4Lo := if isNewBlk then (if k == kStart then e4Lo else S18N) else e4Lo
  let cur4Hi := if isNewBlk then (if k == kStart then e4Hi else S18N) else e4Hi
  let rNum := k - 1
  let invRLo := (fsiR * S18N) / rNum
  let invRHi := ceilDivN (fsiR * S18N) rNum
  let invR2Lo := mulLoN invRLo invRLo
  let invR2Hi := mulHiN invRHi invRHi
  let invR3Lo := mulLoN invR2Lo invRLo
  let invR3Hi := mulHiN invR2Hi invRHi
  let errL := mulHiN (ceilDivN (rNum * S18N) (15 * fsiR)) eHalfN + 8000000 * e2N
  let kl := ceilDivN invRHi 2 + ceilDivN invR2Hi 4 + ceilDivN (13 * invR3Hi) 40 + errL
  let fl := (invRLo / 2 + invR2Lo / 4 + invR3Lo / 4) - errL
  let g1Lo := mulLoN cur4Lo fl
  let g1Hi := mulHiN cur4Hi fl
  let mOk := if !isNewBlk && k > 19 * fsiR then monoOk && decide (prevG1Hi ≤ g1Lo) else monoOk
  let basePr1 := if isNewBlk then 0 else prev.pr1B
  let row : RRow := ⟨k, prev.pk0 + mulHiN mHi kl, 0, 0, 0, 0, pmH', pmL',
    basePr1 + mulLoN mLo g1Lo, 0, fl, 0, eHalfKLo⟩
  (row, mulLoN cur4Lo s4Lo, mulHiN cur4Hi s4Hi, mulHiN eHalfN snHalfHi,
   mulLoN eHalfKLo snHalfLo, mulHiN e2N sn2Hi, g1Hi, mOk)

/-- Step one quad row in pure `Nat` GMP arithmetic. -/
def stepRRowQuad (inv128 : Nat → Int) (fsiR kStart blkSize tDen : Nat)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : Nat)
    (k prevBlk : Nat) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : Nat)
    (prevG1Hi prevG2Hi prevG2Lo : Nat) (monoOk : Bool) :
    RRow × (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Bool) :=
  let (mLo, mHi) := gridBinMassBoundsN inv128 fsiR k
  let dk := k - kStart
  let t1H := ceilDivN (dk * S18N) tDen
  let t1L := (dk * S18N) / tDen
  let t2H := mulHiN t1H t1H; let t2L := mulLoN t1L t1L
  let t3H := mulHiN t2H t1H; let t3L := mulLoN t2L t1L
  let t4H := mulHiN t3H t1H; let t4L := mulLoN t3L t1L
  let t5H := mulHiN t4H t1H; let t5L := mulLoN t4L t1L
  let t6H := mulHiN t5H t1H; let t6L := mulLoN t5L t1L
  let ⟨h0, h1, h2, h3, h4, h5, h6⟩ := prev.pmH
  let ⟨l0, l1, l2, l3, l4, l5, l6⟩ := prev.pmL
  let pmH' : Pm7 := ⟨h0 + mHi, h1 + mulHiN mHi t1H, h2 + mulHiN mHi t2H, h3 + mulHiN mHi t3H,
    h4 + mulHiN mHi t4H, h5 + mulHiN mHi t5H, h6 + mulHiN mHi t6H⟩
  let pmL' : Pm7 := ⟨l0 + mLo, l1 + mulLoN mLo t1L, l2 + mulLoN mLo t2L, l3 + mulLoN mLo t3L,
    l4 + mulLoN mLo t4L, l5 + mulLoN mLo t5L, l6 + mulLoN mLo t6L⟩
  let bIdx := (k - 1) / blkSize
  let isNewBlk := (k == kStart) || (bIdx != prevBlk)
  let cur4Lo := if isNewBlk then (if k == kStart then e4Lo else S18N) else e4Lo
  let cur4Hi := if isNewBlk then (if k == kStart then e4Hi else S18N) else e4Hi
  let cur6Lo := if isNewBlk then (if k == kStart then e6Lo else S18N) else e6Lo
  let cur6Hi := if isNewBlk then (if k == kStart then e6Hi else S18N) else e6Hi
  let cur2NegHi := if isNewBlk then (if k == kStart then e2NegHi else S18N) else e2NegHi
  let rNum := k - 1
  let em2 := mulHiN eM8 eM8
  let em3 := mulHiN em2 eM8
  let em4 := mulHiN em3 eM8
  let em5 := mulHiN em4 eM8
  let em6 := mulHiN em5 eM8
  let em7 := mulHiN em6 eM8
  let p1 := normPrimePowerNat18 rNum fsiR 1 eHalfN em2
  let p2 := normPrimePowerNat18 rNum fsiR 2 eHalfN em3
  let p3 := normPrimePowerNat18 rNum fsiR 3 eHalfN em4
  let p4 := normPrimePowerNat18 rNum fsiR 4 eHalfN em5
  let p5 := normPrimePowerNat18 rNum fsiR 5 eHalfN em6
  let p6 := normPrimePowerNat18 rNum fsiR 6 eHalfN em7
  let b0 := p1.2 - p2.1
  let b1I : Int :=
    ((p3.2 : Int) - (p2.1 : Int)) +
    ceilDivS ((p4.2 : Int) - (p3.1 : Int)) 2 +
    ceilDivS ((p5.2 : Int) - (p4.1 : Int)) 3 +
    ceilDivS ((p6.2 : Int) - (p5.1 : Int)) 4
  let (pk1P', pk1N') :=
    match b1I with
    | .ofNat v => (prev.pk1Pos + mulHiN mHi v, prev.pk1Neg)
    | .negSucc v => (prev.pk1Pos, prev.pk1Neg + mulLoN mLo (v + 1))
  let (p1Eff, p2Eff) :=
    if 3 * p2.2 ≤ 2 * p1.1 then (p1.1, p2.2)
    else if 19 * p2.2 ≤ 15 * p1.1 && 0 < p2.2 then
      let d := 3 * p2.2 - 2 * p1.1
      let dip := ceilDivN (d * d * (3 * p2.2 + p1.1)) (27 * p2.2 * p2.2)
      (p1.1 - ceilDivN (9 * dip) 4, p2.2)
    else if p2.2 ≤ p1.1 then (3 * (p1.1 - p2.2), 2 * (p1.1 - p2.2))
    else (0, 0)
  let g1Lo := mulLoN cur4Lo p1Eff
  let g1Hi := mulHiN cur4Hi p1Eff
  let g2Lo := mulLoN cur6Lo p2Eff
  let g2Hi := mulHiN cur6Hi p2Eff
  let mOk :=
    if !isNewBlk && k > 19 * fsiR then
      monoOk && decide (prevG1Hi ≤ g1Lo) && decide (prevG2Hi ≤ g2Lo) &&
        decide (mulHiN cur2NegHi (g2Hi - prevG2Lo) ≤ g1Lo - prevG1Hi)
    else monoOk
  let basePr1 := if isNewBlk then 0 else prev.pr1B
  let basePr2 := if isNewBlk then 0 else prev.pr2B
  let rhLo18 := (k * S18N) / fsiR
  let row : RRow := ⟨k, prev.pk0 + mulHiN mHi b0, pk1P', pk1N',
    prev.pe0 + mulHiN mHi ehHi, prev.pe1 + mulLoN mLo (mulLoN rhLo18 ehLo),
    pmH', pmL', basePr1 + mulLoN mLo g1Lo, basePr2 + mulHiN mHi g2Hi,
    p1Eff, p2Eff, eHalfKLo⟩
  (row,
   (mulLoN cur4Lo s4Lo, mulHiN cur4Hi s4Hi, mulLoN cur6Lo s6Lo, mulHiN cur6Hi s6Hi,
    mulHiN cur2NegHi sn2Hi, mulLoN ehLo shLo, mulHiN ehHi shHi,
    mulHiN eHalfN snHalfHi, mulLoN eHalfKLo snHalfLo, mulHiN eM8 sn1Hi),
   (g1Hi, g2Hi, g2Lo, mOk))

def buildRTableLinLoop (inv128 : Nat → Int) (fsiR kStart blkSize tDen : Nat)
    (s4Lo s4Hi snHalfHi snHalfLo sn2Hi : Nat) :
    Nat → Nat → Nat → RRow → Nat → Nat → Nat → Nat → Nat → Nat → Bool → List RRow → Bool × List RRow
  | 0, _, _, _, _, _, _, _, _, _, monoOk, revAcc => (monoOk, revAcc)
  | f' + 1, k, prevBlk, prev, e4Lo, e4Hi, eHalfN, eHalfKLo, e2N, prevG1Hi, monoOk, revAcc =>
    let (row, n4L, n4H, nHN, nHK, n2N, g1H, mOk) :=
      stepRRowLin inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
        k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi monoOk
    buildRTableLinLoop inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      f' (k + 1) ((k - 1) / blkSize) row n4L n4H nHN nHK n2N g1H mOk (row :: revAcc)

def buildRTableQuadLoop (inv128 : Nat → Int) (fsiR kStart blkSize tDen : Nat)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : Nat) :
    Nat → Nat → Nat → RRow →
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) →
    (Nat × Nat × Nat × Bool) → List RRow → Bool × List RRow
  | 0, _, _, _, _, (_, _, _, monoOk), revAcc => (monoOk, revAcc)
  | f' + 1, k, prevBlk, prev, (e4Lo, e4Hi, e6Lo, e6Hi, e2NegHi, ehLo, ehHi, eHalfN, eHalfKLo, eM8),
      (prevG1Hi, prevG2Hi, prevG2Lo, monoOk), revAcc =>
    let (row, st', mo') :=
      stepRRowQuad inv128 fsiR kStart blkSize tDen s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
        k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
        prevG1Hi prevG2Hi prevG2Lo monoOk
    buildRTableQuadLoop inv128 fsiR kStart blkSize tDen s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      f' (k + 1) ((k - 1) / blkSize) row st' mo' (row :: revAcc)

/-- Pure-`Nat` GMP `buildRTable` for `k ∈ [kStart .. kEnd]`. -/
def buildRTable (inv128 : Nat → Int) (fsiR kStart kEnd : Nat) (isLin : Bool) : RTable :=
  let blkSize := 2 * fsiR
  let rRef : RatQ := ⟨(kStart : Int), fsiR⟩
  let spanNat0 := if kEnd ≤ kStart then 1 else (kEnd - kStart + fsiR - 1) / fsiR
  let rScaleNat := if spanNat0 == 0 then 1 else spanNat0
  let rScale : RatQ := RatQ.ofNat rScaleNat
  let tDen := fsiR * rScaleNat
  let initRow := RRow.zero (kStart - 1)
  let s4Lo := (expPosLo18 4 fsiR).toNat
  let s4Hi := (expPosHi18 4 fsiR).toNat
  let s6Lo := (expPosLo18 6 fsiR).toNat
  let s6Hi := (expPosHi18 6 fsiR).toNat
  let shLo := (expPosLo18 1 (2 * fsiR)).toNat
  let shHi := (expPosHi18 1 (2 * fsiR)).toNat
  let snHalfHi := (expNegHi18 1 (2 * fsiR)).toNat
  let snHalfLo := (expNegLo18 1 (2 * fsiR)).toNat
  let sn1Hi := (expNegHi18 1 fsiR).toNat
  let sn2Hi := (expNegHi18 2 fsiR).toNat
  let bIdx0 := (kStart - 1) / blkSize
  let off0 := (kStart - 1) - bIdx0 * blkSize
  let e4Lo0 := if off0 == 0 then S18N else (expPosLo18 (4 * off0) fsiR).toNat
  let e4Hi0 := if off0 == 0 then S18N else (expPosHi18 (4 * off0) fsiR).toNat
  let e6Lo0 := if off0 == 0 then S18N else (expPosLo18 (6 * off0) fsiR).toNat
  let e6Hi0 := if off0 == 0 then S18N else (expPosHi18 (6 * off0) fsiR).toNat
  let e2NegHi0 := if off0 == 0 then S18N else (expNegHi18 (2 * off0) fsiR).toNat
  let eHalfN0 := (expNegHi18 (kStart - 1) (2 * fsiR)).toNat
  let eHalfKLo0 := (expNegLo18 kStart (2 * fsiR)).toNat
  let eM8_0 := if kStart - 1 ≥ 8 * fsiR then (expNegHi18 (kStart - 1 - 8 * fsiR) fsiR).toNat else S18N
  let e2N0 := (expNegHi18 (2 * (kStart - 1)) fsiR).toNat
  let steps := if kEnd < kStart then 0 else kEnd - kStart + 1
  let res :=
    if isLin then
      buildRTableLinLoop inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
        steps kStart bIdx0 initRow e4Lo0 e4Hi0 eHalfN0 eHalfKLo0 e2N0 0 true [initRow]
    else
      buildRTableQuadLoop inv128 fsiR kStart blkSize tDen s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
        steps kStart bIdx0 initRow
        (e4Lo0, e4Hi0, e6Lo0, e6Hi0, e2NegHi0, S18N, S18N, eHalfN0, eHalfKLo0, eM8_0)
        (0, 0, 0, true) [initRow]
  ⟨fsiR, kStart, kEnd, blkSize, rRef, rScaleNat, rScale, isLin, res.1, res.2.reverse, res.2⟩

def seekRev (target : Nat) : List RRow → List RRow
  | [] => []
  | r :: rs => if r.k ≤ target then r :: rs else seekRev target rs

def seekFwd (target : Nat) : List RRow → List RRow
  | [] => []
  | r :: rs => if target ≤ r.k then r :: rs else seekFwd target rs

def headRow (l : List RRow) : RRow :=
  match l with | r :: _ => r | [] => RRow.zero 0

/-! ## 4. Degree-6 Polynomial Coefficients & Horner Evaluation -/

structure Poly7Iv where
  c0 : IntIv
  c1 : IntIv
  c2 : IntIv
  c3 : IntIv
  c4 : IntIv
  c5 : IntIv
  c6 : IntIv

def ratPow (x : RatQ) : Nat → RatQ
  | 0 => ⟨1, 1⟩
  | n + 1 => (ratPow x n).mul x

def combNat : Nat → Nat → Nat
  | 1, _ => 1
  | 2, m => m + 1
  | 3, m => (m + 1) * (m + 2) / 2
  | 4, m => (m + 1) * (m + 2) * (m + 3) / 6
  | _, _ => 0

def poly7Coeffs (A : QuadCoeff4) (isLin : Bool) (uMin uMax rScale : RatQ) : Poly7Iv :=
  let u0 := (uMin.add uMax).div (RatQ.ofNat 2)
  let delta := (uMax.sub uMin).div (uMax.add uMin)
  let omd := (RatQ.ofNat 1).sub delta
  let d2 := delta.mul delta
  let d3 := d2.mul delta
  let q1 : RatQ := ⟨1, 1⟩
  let q2 : RatQ := (RatQ.ofNat 7).add ((RatQ.ofNat 6).mul delta)
  let q3 : RatQ := ((RatQ.ofNat 28).add ((RatQ.ofNat 48).mul delta)).add ((RatQ.ofNat 21).mul d2)
  let q4 : RatQ := (((RatQ.ofNat 84).add ((RatQ.ofNat 216).mul delta)).add ((RatQ.ofNat 189).mul d2)).add ((RatQ.ofNat 56).mul d3)
  let coeffM (m : Nat) : IntIv :=
    let rsM := ratPow rScale m
    let t1 := ((A.a1.mul (RatQ.ofNat (combNat 1 m))).mul rsM).div (ratPow u0 (1 + m))
    let t2 := ((A.a2.mul (RatQ.ofNat (combNat 2 m))).mul rsM).div (ratPow u0 (2 + m))
    let t3 := ((A.a3.mul (RatQ.ofNat (combNat 3 m))).mul rsM).div (ratPow u0 (3 + m))
    let t4 := if isLin then ⟨0, 1⟩ else ((A.a4.mul (RatQ.ofNat (combNat 4 m))).mul rsM).div (ratPow u0 (4 + m))
    let sumQ := ((t1.add t2).add t3).add t4
    let signedQ : RatQ := if m % 2 == 0 then sumQ else ⟨-sumQ.num, sumQ.den⟩
    ⟨signedQ.to18Lo, signedQ.to18Hi⟩
  let rs6 := ratPow rScale 6
  let s1 := ((A.a1.mul q1).mul rs6).div ((ratPow u0 7).mul omd)
  let s2 := ((A.a2.mul q2).mul rs6).div ((ratPow u0 8).mul (ratPow omd 2))
  let s3 := ((A.a3.mul q3).mul rs6).div ((ratPow u0 9).mul (ratPow omd 3))
  let s4 := if isLin then ⟨0, 1⟩ else ((A.a4.mul q4).mul rs6).div ((ratPow u0 10).mul (ratPow omd 4))
  let c6Hi := (((s1.add s2).add s3).add s4).to18Hi
  ⟨coeffM 0, coeffM 1, coeffM 2, coeffM 3, coeffM 4, coeffM 5, ⟨c6Hi, c6Hi⟩⟩

/-- Horner evaluation of `cd0..cd6` using GMP `Nat` `Pm7` differences! -/
def evalPoly7Diff (cs : Poly7Iv) (x : IntIv) (pmHiSp pmHi0 pmLoSp pmLo0 : Pm7) : Int :=
  let pick (cdHi : Int) (dH dL : Nat) : Int :=
    match cdHi with
    | .ofNat v => .ofNat (mulHiN v dH)
    | .negSucc v => -(.ofNat (mulLoN (v + 1) dL))
  let cd0 := cs.c0.add (x.mul18 (cs.c1.add (x.mul18 (cs.c2.add (x.mul18
    (cs.c3.add (x.mul18 (cs.c4.add (x.mul18 (cs.c5.add (x.mul18 cs.c6)))))))))))
  let p1 := cs.c1.add (x.mul18 ((cs.c2.scaleNat 2).add (x.mul18 ((cs.c3.scaleNat 3).add (x.mul18
    ((cs.c4.scaleNat 4).add (x.mul18 ((cs.c5.scaleNat 5).add (x.mul18 (cs.c6.scaleNat 6))))))))))
  let cd2 := cs.c2.add (x.mul18 ((cs.c3.scaleNat 3).add (x.mul18 ((cs.c4.scaleNat 6).add (x.mul18
    ((cs.c5.scaleNat 10).add (x.mul18 (cs.c6.scaleNat 15))))))))
  let p3 := cs.c3.add (x.mul18 ((cs.c4.scaleNat 4).add (x.mul18
    ((cs.c5.scaleNat 10).add (x.mul18 (cs.c6.scaleNat 20))))))
  let cd4 := cs.c4.add (x.mul18 ((cs.c5.scaleNat 5).add (x.mul18 (cs.c6.scaleNat 15))))
  let p5 := cs.c5.add (x.mul18 (cs.c6.scaleNat 6))
  pick cd0.hi   (pmHiSp.p0 - pmHi0.p0) (pmLoSp.p0 - pmLo0.p0) +
  pick (-p1.lo) (pmHiSp.p1 - pmHi0.p1) (pmLoSp.p1 - pmLo0.p1) +
  pick cd2.hi   (pmHiSp.p2 - pmHi0.p2) (pmLoSp.p2 - pmLo0.p2) +
  pick (-p3.lo) (pmHiSp.p3 - pmHi0.p3) (pmLoSp.p3 - pmLo0.p3) +
  pick cd4.hi   (pmHiSp.p4 - pmHi0.p4) (pmLoSp.p4 - pmLo0.p4) +
  pick (-p5.lo) (pmHiSp.p5 - pmHi0.p5) (pmLoSp.p5 - pmLo0.p5) +
  pick cs.c6.hi (pmHiSp.p6 - pmHi0.p6) (pmLoSp.p6 - pmLo0.p6)

/-! ## 5. All-`Nat` Stepped Block `rem` State -/

structure RemBlkExp where
  bMax : Nat
  e2Lo1 : Nat
  e3Hi1 : Nat
  e2Lo0 : Nat
  e3Hi0 : Nat
  e2HiB0 : Nat

def computeBlkPairNat (isLin : Bool) (dNum : Int) (dDen : Nat) : Nat × Nat :=
  match dNum with
  | .negSucc _ => (0, 0)
  | .ofNat n =>
    if 30 * dDen ≤ n then (0, 0)
    else
      let e2 := (expNegLo18 (2 * n) dDen).toNat
      let e3 := if isLin then 0 else (expNegHi18 (3 * n) dDen).toNat
      (e2, e3)

def initRemBlkExpNat (isLin : Bool) (bMax : Nat) (bSubQNum : Int) (bDenF : Nat) : RemBlkExp :=
  let d1Num := bSubQNum - (4 * bMax * bDenF : Nat)
  let p1 := computeBlkPairNat isLin d1Num bDenF
  let e2H0 :=
    match d1Num with
    | .negSucc _ => S18N
    | .ofNat n => (expNegHi18 (2 * n) bDenF).toNat
  let p0 :=
    if bMax > 0 then
      let d0Num := bSubQNum - (4 * (bMax - 1) * bDenF : Nat)
      computeBlkPairNat isLin d0Num bDenF
    else (0, 0)
  ⟨bMax, p1.1, p1.2, p0.1, p0.2, e2H0⟩

def stepRemBlkExpNat (isLin : Bool) (st : RemBlkExp) (bMax : Nat) (bSubQNum : Int) (bDenF : Nat)
    (s2Lo s2Hi s3Hi : Nat) : RemBlkExp :=
  if bMax != st.bMax then
    initRemBlkExpNat isLin bMax bSubQNum bDenF
  else
    let d1Num := bSubQNum - (4 * bMax * bDenF : Nat)
    let (e2Lo1', e3Hi1', e2HiB0') :=
      match d1Num with
      | .negSucc _ => (0, 0, S18N)
      | .ofNat n =>
        if st.e2Lo1 == 0 && n < 30 * bDenF then
          let p1 := computeBlkPairNat isLin d1Num bDenF
          (p1.1, p1.2, (expNegHi18 (2 * n) bDenF).toNat)
        else (mulLoN st.e2Lo1 s2Lo, if isLin then 0 else mulHiN st.e3Hi1 s3Hi, mulHiN st.e2HiB0 s2Hi)
    let (e2Lo0', e3Hi0') :=
      if bMax == 0 then (0, 0)
      else
        let d0Num := bSubQNum - (4 * (bMax - 1) * bDenF : Nat)
        match d0Num with
        | .negSucc _ => (0, 0)
        | .ofNat n =>
          if st.e2Lo0 == 0 && n < 30 * bDenF then
            computeBlkPairNat isLin d0Num bDenF
          else (mulLoN st.e2Lo0 s2Lo, if isLin then 0 else mulHiN st.e3Hi0 s3Hi)
    ⟨bMax, e2Lo1', e3Hi1', e2Lo0', e3Hi0', e2HiB0'⟩

@[inline] def evalBlockRemFromExp (isLin : Bool) (bIdx blkSize kStart loK hiK : Nat)
    (rLoPrev rHi : RRow) (e2Lo e3Hi h4fLo h4fHi : Nat) : Nat :=
  if hiK < loK || e2Lo == 0 then 0
  else
    let isStart := (loK == bIdx * blkSize + 1) || (loK == kStart)
    let s1 := if isStart then rHi.pr1B else rHi.pr1B - rLoPrev.pr1B
    let s2 := if isStart then rHi.pr2B else rHi.pr2B - rLoPrev.pr2B
    if isLin then
      mulLoN e2Lo s1
    else
      mulLoN h4fLo (mulLoN e2Lo s1) - mulHiN h4fHi (mulHiN e3Hi s2)

/-! ## 6. Single-Profile Evaluation (`O(1)` per `j`, Pure-`Nat` GMP Inner Loop!) -/

structure QBinOut where
  j : Nat
  valNoM : Nat
  amt : Nat

structure ProfOut where
  ok : Bool
  zeroMed18 : Nat
  oneMed : List QBinOut

def evalProfileFast (inv128 : Nat → Int) (rt : RTable)
    (fsiQ zf yf yfR : Nat) (aQ bQ zQ yQ : RatQ) : ProfOut :=
  let isLin := rt.isLin
  let fsiR := rt.fsiR
  let blkSize := rt.blkSize
  let uMin := yQ
  let uMax0 := (aQ.sub zQ).sub yQ
  let uMax := if RatQ.lt uMin uMax0 then uMax0 else uMin.add ⟨1, 1⟩
  let u0 := (uMin.add uMax).div (RatQ.ofNat 2)
  let delta := (uMax.sub uMin).div (uMax.add uMin)
  if !rt.monoOk || !aQ.isPos || !bQ.isPos || !yQ.isPos || !RatQ.lt delta ⟨1, 1⟩ then
    ⟨false, 0, []⟩
  else
    let invB := (RatQ.ofNat 1).div bQ
    let invBHi := invB.to18Hi.toNat
    let invBLo := invB.to18Lo.toNat
    let A : QuadCoeff4 :=
      if isLin then ⟨⟨1, 2⟩, ⟨1, 4⟩, ⟨13, 40⟩, ⟨0, 1⟩⟩
      else quadRatCoeffs bQ
    let Ai : QuadCoeff4Nat := ⟨A.a1.to18Hi.toNat, A.a2.to18Hi.toNat, A.a3.to18Hi.toNat, A.a4.to18Hi.toNat⟩
    let cs := poly7Coeffs A isLin uMin uMax rt.rScale
    let ce18 := if isLin then 0 else (quadCeQ bQ).to18Hi.toNat
    let c2_18 := if isLin then 0 else quadC2Hi18 bQ uMin
    let eHalfUmin := (expNegHi18 uMin.num.toNat (2 * uMin.den)).toNat
    let ceUmin18 := if isLin then 0 else mulHiN ce18 (mulHiN uMin.to18Hi.toNat eHalfUmin)
    let c2E2Umin18 := if isLin then 0 else
      let uM8 := uMin.sub (RatQ.ofNat 8)
      let e2U := if uM8.isNonneg then (expNegHi18 (2 * uM8.num.toNat) uM8.den).toNat else S18N
      mulHiN c2_18 e2U
    let expAtUmin18 :=
      if isLin then
        mulHiN (uMin.div (RatQ.ofNat 15)).to18Hi.toNat eHalfUmin +
        8000000 * (expNegHi18 (2 * uMin.num.toNat) uMin.den).toNat
      else
        ceUmin18 + c2E2Umin18
    let h4fQ := (RatQ.ofNat 1).sub ((⟨25, 12⟩ : RatQ).mul invB)
    let h4fLo := if h4fQ.isNonneg then h4fQ.to18Lo.toNat else 0
    let h4fHi := if h4fQ.isNonneg then h4fQ.to18Hi.toNat else 0
    let norm18 := ((RatQ.ofNat (if isLin then 2 else 6)).mul bQ).to18Hi.toNat
    let lastQ := (bQ.num.toNat * fsiQ) / (3 * bQ.den) + 1
    let maxJQ := max lastQ yf
    let pK0Init := seekFwd yfR rt.fwdRows
    let rowYfR := headRow pK0Init
    let k19R := 19 * fsiR
    let k19Q := 19 * fsiQ
    let kA0_yf := max (yfR + 1) (k19R + 1)
    let rA0_yf : RatQ := ⟨(kA0_yf - 1 : Int), fsiR⟩
    let t1_yf := mulHiN (((RatQ.ofNat 3).mul rA0_yf).add (RatQ.ofNat 6)).to18Hi.toNat
                        (expNegHi18 rA0_yf.num.toNat (2 * rA0_yf.den)).toNat
    let tail_yf := mulHiN ((RatQ.ofNat 6).div rA0_yf).to18Hi.toNat
                          (expNegHi18 rA0_yf.num.toNat rA0_yf.den).toNat
    let sExp1Hi := (expPosHi18 1 (2 * fsiQ)).toNat
    let sRem2Lo := (expPosLo18 2 fsiQ).toNat
    let sRem2Hi := (expPosHi18 2 fsiQ).toNat
    let sRem3Hi := (expPosHi18 3 fsiQ).toNat
    let qh0 : RatQ := ⟨(zf + 1 : Int), fsiQ⟩
    let arg1_0 := (aQ.sub qh0).sub rt.rRef
    let exp1_0 := if isLin then 0 else
      if arg1_0.isNonneg then (expNegHi18 arg1_0.num.toNat (2 * arg1_0.den)).toNat
      else (expPosHi18 (-arg1_0.num).toNat (2 * arg1_0.den)).toNat
    let xs0Q := (((aQ.sub qh0).sub rt.rRef).sub u0).div rt.rScale
    let xs0Lo : Int := xs0Q.to18Lo
    let xs0Hi : Int := xs0Q.to18Hi
    let xsStepDen := fsiQ * rt.rScaleNat
    let stepXsLo : Int := .ofNat (S18N / xsStepDen)
    let stepXsHi : Int := .ofNat (ceilDivN S18N xsStepDen)
    let aDenF := aQ.den * fsiQ
    let bDenF := bQ.den * fsiQ
    let bNumF : Int := bQ.num * (fsiQ : Int)
    let aNumF : Int := aQ.num * (fsiQ : Int)
    let initBlkSt : RemBlkExp := ⟨999999999, 0, 0, 0, 0, 0⟩
    let rec loopJ (remSteps j : Nat)
        (pMax pSp pBlk1 pBlk0 pK0 : List RRow)
        (exp1 : Nat) (blkSt : RemBlkExp)
        (excMain prevZero tvZero : Nat) (hasZeroA : Bool) (zFirstA zLastA : Nat)
        (revOut : List QBinOut) (okAcc : Bool) : ProfOut :=
      match remSteps with
      | 0 =>
        let excErr :=
          if hasZeroA then
            let tvTot := tvZero + prevZero
            let dltQ := abelDeltaHi18 ⟨(zFirstA - 1 : Int), fsiQ⟩ ⟨(zLastA : Int), fsiQ⟩
            mulHiN tvTot dltQ
          else 0
        ⟨okAcc, excMain + excErr, revOut.reverse⟩
      | rem' + 1 =>
        let nxtExp1 := if isLin then 0 else mulHiN exp1 sExp1Hi
        let bSubQNum : Int := bNumF - ((j - 1) * bQ.den : Nat)
        if bleInt bSubQNum 0 then
          let revOut' := if j ≤ yf then (⟨j, 0, 0⟩ : QBinOut) :: revOut else revOut
          loopJ rem' (j + 1) pMax pSp pBlk1 pBlk0 pK0 nxtExp1 blkSt excMain prevZero tvZero hasZeroA zFirstA zLastA revOut' okAcc
        else
          let k0 :=
            if j ≤ yf then yfR + 1
            else max (yfR + 1) ((j * fsiR) / fsiQ + 1)
          let kmax := (bSubQNum.toNat * fsiR - 1) / (2 * bDenF) + 1
          let inBounds := (k0 > kmax) || (rt.kStart ≤ k0 && kmax ≤ rt.kEnd)
          let ok' := okAcc && inBounds
          let pK0' := if j ≤ yf then pK0Init else seekFwd (k0 - 1) pK0
          let row0 := if j ≤ yf then rowYfR else headRow pK0'
          let pMax' := if k0 ≤ kmax then seekRev kmax pMax else pMax
          let rowMax := headRow pMax'
          let (_, mQHi) := gridBinMassBoundsN inv128 fsiQ j
          let diagS : Nat :=
            if j > yf && 3 * (j - 1) * bQ.den < bQ.num.toNat * fsiQ then
              let ql : RatQ := ⟨(j - 1 : Int), fsiQ⟩
              let qh : RatQ := ⟨(j : Int), fsiQ⟩
              let aSub := aQ.sub (qh.mul (RatQ.ofNat 2))
              let uLoD := if RatQ.le ql aSub then aSub else ql
              let uHiD := bQ.sub (ql.mul (RatQ.ofNat 2))
              let keptD := keptBoundNat18 Ai isLin expAtUmin18 uLoD.to18Lo.toNat
              let remD :=
                if isLin then
                  let diff := uHiD.sub ql
                  if diff.isNonneg then mulLoN (primeMomentFloor18 ql).toNat (expNegLo18 (2 * diff.num.toNat) diff.den).toNat
                  else 0
                else (betaPrefixLower18 ql uLoD uHiD bQ 4).toNat
              let diffD := keptD - remD
              let qDiagBound := if j ≤ k19Q then mQHi else (harmonicsHi18 ql qh).toNat
              ceilDivN (qDiagBound * diffD) (2 * S18N)
            else 0
          let (pSp', pBlk1', pBlk0', blkSt', offS) :=
            if k0 ≤ kmax then
              let aSubNum : Int := aNumF - (j * aQ.den : Nat)
              let ksplit :=
                match aSubNum with
                | .negSucc _ => k0
                | .ofNat aN =>
                  if aN == 0 then k0
                  else
                    let rhs := ceilDivN (aN * fsiR) aDenF
                    let ks := (rhs + 2) / 2
                    max k0 (min (kmax + 1) ks)
              let pSp1 := seekRev (ksplit - 1) pSp
              let rowSp := headRow pSp1
              let kept1 : Nat :=
                if ksplit ≤ kmax then
                  if isLin then rowMax.pk0 - rowSp.pk0
                  else
                    let d0 := rowMax.pk0 - rowSp.pk0
                    let d1P := rowMax.pk1Pos - rowSp.pk1Pos
                    let d1N := rowMax.pk1Neg - rowSp.pk1Neg
                    if d1N ≤ d1P then d0 + mulHiN (d1P - d1N) invBHi
                    else d0 - mulLoN (d1N - d1P) invBLo
                else 0
              let kept2 : Nat :=
                if k0 < ksplit then
                  let dj : Int := .ofNat (j - zf - 1)
                  let xsIv : IntIv := ⟨xs0Lo - dj * stepXsHi, xs0Hi - dj * stepXsLo⟩
                  let polySum := evalPoly7Diff cs xsIv rowSp.pmH row0.pmH rowSp.pmL row0.pmL
                  let dPm0 := rowSp.pmH.p0 - row0.pmH.p0
                  if isLin then
                    (polySum + .ofNat (mulHiN expAtUmin18 dPm0)).toNat
                  else
                    let sE0 := rowSp.pe0 - row0.pe0
                    let sE1 := rowSp.pe1 - row0.pe1
                    let tE1Co := mulHiN ceUmin18 dPm0
                    let tE1 :=
                      match aSubNum with
                      | .negSucc _ => 0
                      | .ofNat aN =>
                        let aSubHi18 := ceilDivN (aN * S18N) aDenF
                        let prod1 := mulHiN aSubHi18 sE0
                        let tE1Ex := if sE1 < prod1 then mulHiN (mulHiN ce18 exp1) (prod1 - sE1) else 0
                        min tE1Ex tE1Co
                    let tE2 := mulHiN c2E2Umin18 dPm0
                    (polySum + .ofNat (tE1 + tE2)).toNat
                else 0
              let bMax := (kmax - 1) / blkSize
              let blkSt1 := stepRemBlkExpNat isLin blkSt bMax bSubQNum bDenF sRem2Lo sRem2Hi sRem3Hi
              let blk1End := bMax * blkSize
              let pBlk1_1 := seekRev blk1End pBlk1
              let rowBlk1 := headRow pBlk1_1
              let loB1 := max k0 (blk1End + 1)
              let rLoPrev1 := if k0 > blk1End + 1 then row0 else rowBlk1
              let rem1 := evalBlockRemFromExp isLin bMax blkSize rt.kStart loB1 kmax rLoPrev1 rowMax blkSt1.e2Lo1 blkSt1.e3Hi1 h4fLo h4fHi
              let (pBlk0_1, rem0) :=
                if bMax > 0 && k0 ≤ blk1End then
                  let blk0Start := (bMax - 1) * blkSize
                  let pB0 := seekRev blk0Start pBlk0
                  let rowBlk0 := headRow pB0
                  let loB0 := max k0 (blk0Start + 1)
                  let rLoPrev0 := if k0 > blk0Start + 1 then row0 else rowBlk0
                  (pB0, evalBlockRemFromExp isLin (bMax - 1) blkSize rt.kStart loB0 blk1End rLoPrev0 rowBlk1 blkSt1.e2Lo0 blkSt1.e3Hi0 h4fLo h4fHi)
                else (pBlk0, 0)
              let remTot := rem1 + rem0
              let kA0 := max k0 (k19R + 1)
              let abelErrR : Nat :=
                if kA0 ≤ kmax then
                  let rA1Lo18 := (kmax * S18N) / fsiR
                  let dlt :=
                    if j ≤ yf then abelDeltaFromPre18 t1_yf tail_yf rA1Lo18 rowMax.eHalfKLo
                    else abelDeltaHi18 ⟨(kA0 - 1 : Int), fsiR⟩ ⟨(kmax : Int), fsiR⟩
                  let aSubLo18 : Nat :=
                    match aSubNum with | .ofNat aN => (aN * S18N) / aDenF | .negSucc _ => 0
                  let (facTV, uPeakLo18) :=
                    if ksplit ≤ kA0 then (1, ((kA0 - 1) * S18N) / fsiR)
                    else if ksplit > kmax then (2, aSubLo18 - ceilDivN (kmax * S18N) fsiR)
                    else
                      let rSLo18 := ((ksplit - 1) * S18N) / fsiR
                      let rSHi18 := ceilDivN ((ksplit - 1) * S18N) fsiR
                      (2, min rSLo18 (aSubLo18 - rSHi18))
                  let vPeak := keptBoundNat18 Ai isLin expAtUmin18 uPeakLo18
                  let remErr :=
                    if isLin then
                      let f1 := rowMax.p1LoAt
                      let f0 := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then
                          mulHiN blkSt1.e2HiB0 rowBlk1.p1LoAt
                        else 0
                      mulHiN (f1 + f0) dlt
                    else
                      let gMaxOf (rw : RRow) : Nat :=
                        if 3 * rw.p2HiAt ≤ 2 * rw.p1LoAt then rw.p1LoAt - rw.p2HiAt
                        else rw.p1LoAt
                      let g1Max := gMaxOf rowMax
                      let g0Max := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then
                          mulHiN blkSt1.e2HiB0 (gMaxOf rowBlk1)
                        else 0
                      mulHiN (mulHiN h4fHi (g1Max + g0Max)) dlt
                  mulHiN (facTV * vPeak) dlt + remErr
                else 0
              let netPos := (kept1 + kept2) - remTot
              (pSp1, pBlk1_1, pBlk0_1, blkSt1, netPos + abelErrR)
            else (pSp, pBlk1, pBlk0, blkSt, 0)
          let sJ := diagS + offS
          let valNoM := mulHiN norm18 sJ
          let amt := mulHiN mQHi valNoM
          if j ≤ yf then
            loopJ rem' (j + 1) pMax' pSp' pBlk1' pBlk0' pK0' nxtExp1 blkSt'
              excMain prevZero tvZero hasZeroA zFirstA zLastA (⟨j, valNoM, amt⟩ :: revOut) ok'
          else
            let (prevZ', tvZ', hasZA', zF', zL') :=
              if j > k19Q then
                if !hasZeroA then (valNoM, 0, true, j, j)
                else (valNoM, tvZero + absDiffN prevZero valNoM, true, zFirstA, j)
              else (prevZero, tvZero, hasZeroA, zFirstA, zLastA)
            loopJ rem' (j + 1) pMax' pSp' pBlk1' pBlk0' pK0' nxtExp1 blkSt'
              (excMain + amt) prevZ' tvZ' hasZA' zF' zL' revOut ok'
    let totalSteps := if maxJQ < zf + 1 then 0 else maxJQ - zf
    loopJ totalSteps (zf + 1) rt.revRows rt.revRows rt.revRows rt.revRows pK0Init exp1_0 initBlkSt 0 0 0 false 0 0 [] true

/-! ## 7. Per-Group Centre Extraction (`groupCentreFromProfs`) & `groupSmoothedMass18` -/

def groupSharpFromProf (po : ProfOut) (fsiQ fq lq cutF : Nat) (incZero : Bool) : Nat :=
  let k19Q := 19 * fsiQ
  let cutLim := min cutF lq
  let sXHi := (expNegHi18 1 fsiQ).toNat
  let xInit := if fq < cutLim then (expNegHi18 fq fsiQ).toNat else 0
  let rec go (l : List QBinOut)
      (medAcc prevM tvM : Nat) (hasMA : Bool) (mF mL : Nat)
      (spcAcc prevS tvS : Nat) (hasSA : Bool) (sF sL : Nat)
      (xCur : Nat) : Nat × Nat :=
    match l with
    | [] =>
      let mErr := if hasMA then mulHiN (tvM + prevM) (abelDeltaHi18 ⟨(mF - 1 : Int), fsiQ⟩ ⟨(mL : Int), fsiQ⟩) else 0
      let sErr := if hasSA then mulHiN (tvS + prevS) (abelDeltaHi18 ⟨(sF - 1 : Int), fsiQ⟩ ⟨(sL : Int), fsiQ⟩) else 0
      (medAcc + mErr, spcAcc + sErr)
    | b :: bs =>
      if b.j ≤ fq then go bs medAcc prevM tvM hasMA mF mL spcAcc prevS tvS hasSA sF sL xCur
      else if b.j > lq then
        let mErr := if hasMA then mulHiN (tvM + prevM) (abelDeltaHi18 ⟨(mF - 1 : Int), fsiQ⟩ ⟨(mL : Int), fsiQ⟩) else 0
        let sErr := if hasSA then mulHiN (tvS + prevS) (abelDeltaHi18 ⟨(sF - 1 : Int), fsiQ⟩ ⟨(sL : Int), fsiQ⟩) else 0
        (medAcc + mErr, spcAcc + sErr)
      else
        let (prevM', tvM', hasMA', mF', mL') :=
          if b.j > k19Q then
            if !hasMA then (b.valNoM, 0, true, b.j, b.j)
            else (b.valNoM, tvM + absDiffN prevM b.valNoM, true, mF, b.j)
          else (prevM, tvM, hasMA, mF, mL)
        if b.j ≤ cutLim then
          let x := xCur
          let sAmt := if 2 * x < S18N then divHiN (mulHiN b.amt x) (S18N - 2 * x) else b.amt
          let sNoM := if 2 * x < S18N then divHiN (mulHiN b.valNoM x) (S18N - 2 * x) else b.valNoM
          let (prevS', tvS', hasSA', sF', sL') :=
            if b.j > k19Q then
              if !hasSA then (sNoM, 0, true, b.j, b.j)
              else (sNoM, tvS + absDiffN prevS sNoM, true, sF, b.j)
            else (prevS, tvS, hasSA, sF, sL)
          go bs (medAcc + b.amt) prevM' tvM' hasMA' mF' mL'
            (spcAcc + sAmt) prevS' tvS' hasSA' sF' sL' (mulHiN xCur sXHi)
        else
          go bs (medAcc + b.amt) prevM' tvM' hasMA' mF' mL' spcAcc prevS tvS hasSA sF sL xCur
  let ms := go po.oneMed 0 0 0 false 0 0 0 0 0 false 0 0 xInit
  let zeroC := if incZero then po.zeroMed18 else 0
  zeroC + ceilDivN (ms.1 + ms.2) 2

def groupCentreFromProfs (c : FiniteCellCert) (profs : List (RatQ × ProfOut))
    (fsiQ fq lq cutF : Nat) (incZero : Bool) : Bool × Int :=
  match profs with
  | [] => (false, 0)
  | [(_, po0)] =>
    (po0.ok, .ofNat (groupSharpFromProf po0 fsiQ fq lq cutF incZero))
  | (_, po0) :: rest =>
    let s0 := groupSharpFromProf po0 fsiQ fq lq cutF incZero
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let tickQ : RatQ := (⟨(LOG2_LO22 / 10000 : Nat), SW18_NAT⟩ : RatQ).div bQ
    let tickLo := tickQ.to18Lo
    let rec checkRest (l : List (RatQ × ProfOut)) (okA : Bool) (diffSum : Nat) : Bool × Nat :=
      match l with
      | [] => (okA, diffSum)
      | (ni, poi) :: rs =>
        let si := mulHiN ni.to18Hi.toNat (groupSharpFromProf poi fsiQ fq lq cutF incZero)
        let ok' := okA && poi.ok && decide (si ≤ s0)
        checkRest rs ok' (diffSum + (s0 - si))
    let r := checkRest rest po0.ok 0
    let okFinal := r.1 && bleInt 0 tickLo
    (okFinal, .ofNat (s0 - mulLoN tickLo.toNat r.2))

def evalCellProfs (inv128 : Nat → Int) (rt : RTable) (c : FiniteCellCert) (fsiQ : Nat) :
    List (RatQ × ProfOut) :=
  let aQ : RatQ := ⟨c.aNum, c.aDen⟩
  let bQ : RatQ := ⟨c.bNum, c.bDen⟩
  let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let zf := (c.zBin * fsiQ) / c.stepInv
  let yf := (c.yBin * fsiQ) / c.stepInv
  let yfR := (c.yBin * rt.fsiR) / c.stepInv
  match c.mode with
  | .quad =>
    [(⟨1, 1⟩, evalProfileFast inv128 rt fsiQ zf yf yfR aQ bQ zQ yQ)]
  | .linear =>
    let deltaQ : RatQ := ⟨1, 1000⟩
    if c.primeLogSteps == 0 then
      [(⟨1, 1⟩, evalProfileFast inv128 rt fsiQ zf yf yfR (aQ.add deltaQ) (bQ.add deltaQ) zQ yQ)]
    else
      let p0 := (⟨1, 1⟩, evalProfileFast inv128 rt fsiQ zf yf yfR (aQ.add deltaQ) (bQ.add deltaQ) zQ yQ)
      let rec mkRest (i rem pow2 : Nat) : List (RatQ × ProfOut) :=
        match rem with
        | 0 => []
        | rem' + 1 =>
          let p2 := pow2 * 2
          let scQ : RatQ := ⟨(p2 - 1 : Int), p2⟩
          let shLo : RatQ := ⟨-logPosHi18 p2 (p2 - 1), SW18_NAT⟩
          let shHi : RatQ := ⟨-logPosLo18 p2 (p2 - 1), SW18_NAT⟩
          let aP := (aQ.add deltaQ).add shLo
          let bP := (bQ.add deltaQ).add shHi
          let normQ := ((scQ.mul scQ).mul aQ).div (RatQ.min aQ aP)
          (normQ, evalProfileFast inv128 rt fsiQ zf yf yfR aP bP zQ yQ) :: mkRest (i + 1) rem' p2
      p0 :: mkRest 1 c.primeLogSteps 1

def pairsOfFW : List FamilyWitness → List (FamilyWitness × FamilyWitness)
  | a :: b :: rest => (a, b) :: pairsOfFW rest
  | _ => []

def fwQrIdx : FamilyWitness → Nat
  | .single _ q _ => q
  | .double _ q _ _ _ => q
  | .hybrid _ _ q _ _ _ => q

def fwFacDen : FamilyWitness → Nat
  | .single d .. => d
  | .double d .. => d
  | .hybrid d .. => d

def fwSWinIdx : FamilyWitness → Nat
  | .single _ _ s => s
  | .double _ _ _ s _ => s
  | .hybrid _ _ _ br0 _ _ => br0.idxPack % 4096

def groupSmoothedMass18 (k : Nat) (c : FiniteCellCert) (g : SwitchGroupCert) (centre18 : Int) : Int :=
  let bQ : RatQ := ⟨c.bNum, c.bDen⟩
  let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
  let top := bQ.add expansion
  let stripsRaw22 : Int := (pairsOfFW g.families).foldl (fun (acc : Int) (pr : FamilyWitness × FamilyWitness) =>
    let f0 := pr.1
    let qi := fwQrIdx f0
    let fd := fwFacDen f0
    match (qrTreeOfChunk k).get qi, envLookupBMax k (fwSWinIdx f0) with
    | some (sp, _), some (w0, _, _) =>
      let st1 := harmonicsHi22 (w0.2.1.sub w0.2.2.2.1) w0.2.1
      let st2 :=
        if !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo) then
          harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2)
        else 0
      let qm22 := harmonicsHi22 sp.qLo sp.qHi
      acc + ceilDiv (mulHi22 qm22 (st1 + st2)) (fd : Int)
    | _, _ => acc + SW22 * 100) 0
  let moment22 : Int := match c.mode with
    | .quad => 6 * betaMomentUpper18 yQ bQ 0 * 10000
    | .linear => 2 * primeMomentCeiling22 yQ
  let b22 := ceilDiv (bQ.num * SW22) (bQ.den : Int)
  let strips22 := mulHi22 (mulHi22 stripsRaw22 b22) moment22
  let yrec22 := expNegHi22 yQ.num.toNat yQ.den
  let repCoeff : RatQ := match c.mode with | .quad => ⟨9, 2⟩ | .linear => RatQ.ofNat 6
  let repB := repCoeff.mul bQ
  let repB22 := ceilDiv (repB.num * SW22) (repB.den : Int)
  let repeats22 :=
    if bleInt SW22 yrec22 then SW22 * 10
    else mulHi22 repB22 (ceilDiv (yrec22 * SW22) (SW22 - yrec22))
  let zrec22 := expNegHi22 zQ.num.toNat zQ.den
  let removal22 :=
    if bleInt SW22 (2 * zrec22) then SW22 * 10
    else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
  let exp2_22 := ceilDiv (expPosHi28 (2 * expansion.num.toNat) expansion.den) 1000000
  ceilDiv (mulHi22 (centre18 * 10000 + mulHi22 (strips22 + repeats22) removal22) exp2_22) 10000

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
