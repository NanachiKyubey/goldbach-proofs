import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvFast2

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def to22Hi (q : RatQ) : Int :=
  if q.den == 0 then 0 else ceilDiv (q.num * SW22) (q.den : Int)

def to22Lo (q : RatQ) : Int :=
  if q.den == 0 then 0 else (q.num * SW22) / (q.den : Int)

def divHi22 (a b : Int) : Int :=
  if bleInt b 0 then 0 else ceilDiv (a * SW22) b

def mulLo22 (a b : Int) : Int := (a * b) / SW22

def logRatHi22 (a b : RatQ) : Int :=
  if !a.isPos || !b.isPos then 0
  else logPosHi22 (a.num.toNat * b.den) (a.den * b.num.toNat)

def windowIntegralHi22 (a b wLo wHi : RatQ) : Int :=
  let lo := a.sub wLo
  let hi := b.add wHi
  if !lo.isPos || !a.isPos || !b.isPos || !wLo.isPos || !wHi.isPos then 0
  else
    let t1 := logRatHi22 b a
    let rHi := hi.div wHi
    let t2 := ceilDiv (rHi.num * logRatHi22 hi b) (rHi.den : Int)
    let rLo := lo.div wLo
    let t3 := (rLo.num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat)) / (rLo.den : Int)
    let area := t1 + t2 - t3
    let fallback := logRatHi22 hi lo
    let res := if bleInt area fallback then area else fallback
    if bleInt 0 res then res else 0

@[inline] def trapEnvFast22 (zero22 first22 second22 m1 m2 m3 v1 v2 v3 : Int) (p q : Nat) : Int :=
  if p == 0 then zero22
  else
    let pI : Int := (p : Int); let qI : Int := (q : Int)
    let e1 := ceilDiv (first22 * qI) pI
    let e2 := ceilDiv (second22 * qI * qI) (pI * pI)
    let env0 := if bleInt e1 e2 then e1 else e2
    let env1 := if bleInt zero22 env0 then zero22 else env0
    let w1 := ceilDiv (v1 * qI) pI; let p1 := if bleInt m1 w1 then m1 else w1
    let w2 := ceilDiv (v2 * qI) pI; let p2 := if bleInt m2 w2 then m2 else w2
    let w3 := ceilDiv (v3 * qI) pI; let p3 := if bleInt m3 w3 then m3 else w3
    let pe := ceilDiv ((p1 + p2 + p3) * qI) pI
    if bleInt env1 pe then env1 else pe

def mapHeightsFast22 (zero22 first22 second22 m1 m2 m3 v1 v2 v3 : Int) :
    List (Nat × Nat × Int × RatQ) → List Int
  | [] => []
  | (p, q, _, _) :: rest =>
    trapEnvFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 p q ::
      mapHeightsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 rest

def foldCumAbelFast22 : List (Nat × Nat × Int × RatQ) → List Int → Int → Int → Int × Int
  | [(_, _, sh18, c)], [h], s, l =>
    let wgt := ceilDiv (c.num * h) (c.den : Int)
    (s + wgt, l + mulHi22 wgt (sh18 * 10000))
  | (_, _, sh18, c) :: rs, h1 :: h2 :: hs, s, l =>
    let dh := if bleInt h2 h1 then h1 - h2 else 0
    let wgt := ceilDiv (c.num * dh) (c.den : Int)
    foldCumAbelFast22 rs (h2 :: hs) (s + wgt) (l + mulHi22 wgt (sh18 * 10000))
  | _, _, s, l => (s, l)

def foldWideRowsFast22 (zero22 first22 second22 m1 m2 m3 v1 v2 v3 : Int) :
    List (Nat × Nat × Int × RatQ) → Int → Int → Int × Int
  | [], s, l => (s, l)
  | (p, q, sh18, c) :: rest, s, l =>
    let env := trapEnvFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 p q
    let wgt := ceilDiv (c.num * env) (c.den : Int)
    foldWideRowsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 rest
      (s + wgt) (l + mulHi22 wgt (sh18 * 10000))

/-- High-precision `SW22` check for boundary entries (`c, s, A` at `10^22` scale, using `SwSci18.normPos v (-22)`!). -/
def checkEnvFast22 (i : Nat) (w : EnvWin) (e : SciHi × SciHi × SciHi) : Bool :=
  let ch := swEnvChoice i
  let tc := swChoiceTail i
  let bCell := w.1; let a := w.2.1; let b := w.2.2.1; let wLo := w.2.2.2.1; let wHi := w.2.2.2.2
  let lo := a.sub wLo; let hi := b.add wHi
  if !wLo.isPos || !wHi.isPos || !bCell.isPos || !RatQ.le ⟨8, 1⟩ lo || !RatQ.le a b || ch.zkMode == 0 then false
  else
    let zero22 := windowIntegralHi22 a b wLo wHi
    let first22 := to22Hi ((RatQ.ofNat 2).div a)
    let invLo := (RatQ.ofNat 1).div lo; let invA := (RatQ.ofNat 1).div a
    let invB := (RatQ.ofNat 1).div b; let invHi := (RatQ.ofNat 1).div hi
    let jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
    let var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
    let var2 := (invA.mul invA).sub (invB.mul invB)
    let var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
    let secondQ := jumps.add ((var1.add var2).add var3)
    let second22 := to22Hi secondQ
    let m1 := to22Hi invA; let m2 := to22Hi invB; let m3 := to22Hi (invA.sub invB)
    let v1 := to22Hi ((RatQ.ofNat 2).div (wLo.mul lo))
    let v2 := to22Hi ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b))))
    let v3 := to22Hi ((RatQ.ofNat 2).mul (invA.mul invA))
    let eHalfLo22 := expNegHi22 lo.num.toNat (2 * lo.den)
    let eTwoLo22 := expNegHi22 (2 * lo.num.toNat) lo.den
    let trivial22 := if bleInt SW22 eTwoLo22 then SW22 else mulHi22 zero22 (divHi22 eHalfLo22 (SW22 - eTwoLo22))
    let harmHalf22 := ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2 * 10000
    let hpp22 := higherPrimePowerFeeHi18 lo * 10000
    let omit22 := divHi22 eHalfLo22 (to22Lo lo)
    let bOmit22 := mulHi22 (to22Hi bCell) omit22
    let sumPair : Int × Int :=
      if ch.zkMode == 1 then
        let s0 := mulHi22 zero22 (ch.short0Mul18 * 10000)
        foldWideRowsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 ch.wideRows s0 0
      else
        let hs := mapHeightsFast22 zero22 first22 second22 m1 m2 m3 v1 v2 v3 ch.wideRows
        if !checkCumAbelOkFast ch.wideRows hs then (-1, -1)
        else foldCumAbelFast22 ch.wideRows hs 0 0
    if bltInt sumPair.1 0 then false
    else
      let ts22 := to22Hi (tc.tsMulQ.mul secondQ)
      let endLo22 := to22Lo ch.endQ
      let end2Lo22 := mulLo22 endLo22 endLo22
      let logEnd22 := logRatHi22 ch.endQ (RatQ.ofNat 1)
      let shT := divHi22 ts22 endLo22
      let lgT := mulHi22 ts22 (divHi22 (logEnd22 + SW22) endLo22 + divHi22 (to22Hi ((RatQ.ofNat 1).add ch.halfW)) (2 * end2Lo22))
      let A22 := sumPair.1 + shT
      let B0_22 := sumPair.2 + lgT
      let c22 := mulHi22 (ch.gAlpha18 * 10000) A22 + B0_22 + trivial22 + harmHalf22 + hpp22 + bOmit22
      let s22 := A22 + omit22
      (SwSci18.normPos c22 (-22)).leSciHi e.1 &&
      (SwSci18.normPos s22 (-22)).leSciHi e.2.1 &&
      (SwSci18.normPos A22 (-22)).leSciHi e.2.2

/-- Unified Env entry checker: fast `SW18` grid path first, automatic `SW22` fallback on ~0.1% boundary entries! -/
def checkEnvEntryFastAny (i : Nat) (w : EnvWin) (e : SciHi × SciHi × SciHi) : Bool :=
  if checkEnvFast3 i w e then true else checkEnvFast22 i w e

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
