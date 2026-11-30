import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvFees

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-- Fixed grid index lookup guaranteeing `feeGridRat (feeIdxOfFixed lo) ≤ lo` for all `lo ≥ 15`. -/
def feeIdxOfFixed (lo : RatQ) : Nat :=
  let q4 : Nat := (4 * lo.num.toNat) / lo.den
  if q4 < 60 then 0
  else if q4 ≤ 100 then q4 - 60
  else if q4 < 104 then 40
  else
    let q1 : Nat := lo.num.toNat / lo.den
    if q1 ≤ 50 then 41 + (q1 - 26)
    else if q1 < 60 then 65
    else if q1 < 80 then 66
    else if q1 < 100 then 67
    else 68

/-- Certified `SW22` lower bound on `log(num / den)` for `num ≥ den > 0`. -/
def logPosLo22 (num den : Nat) : Int :=
  if den == 0 || num ≤ den then 0
  else
    let (d2k, k) := swLog2Floor 1024 num den 0
    let u := num - d2k
    let w := num + d2k
    ((k * LOG2_LO22 + atanh2Lo22 u w : Nat) : Int)

/-- High-precision (`SW22` internal, exact rational ramp factors) `SW18` upper bound on `windowIntegral`. -/
def windowIntegralFast18 (a b wLo wHi : RatQ) : Int :=
  let lo := a.sub wLo
  let hi := b.add wHi
  if !lo.isPos || !a.isPos || !b.isPos || !wLo.isPos || !wHi.isPos then 0
  else
    let t1 := logPosHi22 (b.num.toNat * a.den) (b.den * a.num.toNat)
    let rHi := hi.div wHi
    let t2 := ceilDiv (rHi.num * logPosHi22 (hi.num.toNat * b.den) (hi.den * b.num.toNat)) (rHi.den : Int)
    let rLo := lo.div wLo
    let t3 := (rLo.num * logPosLo22 (a.num.toNat * lo.den) (a.den * lo.num.toNat)) / (rLo.den : Int)
    let area := ceilDiv (t1 + t2 - t3) 10000
    let fallback := logRatHi18 hi lo
    let res := if bleInt area fallback then area else fallback
    if bleInt 0 res then res else 0

/-- Unrolled 3-piece `trapEnvAt18`: zero list allocation, bit-for-bit identical to
    `trapEnvAt18 zero18 first18 second18 [m1, m2, m3] [v1, v2, v3] p q` in `SwitchedCertCheck`. -/
@[inline] def trapEnvFast18 (zero18 first18 second18 m1 m2 m3 v1 v2 v3 : Int) (p q : Nat) : Int :=
  if p == 0 then zero18
  else
    let pI : Int := (p : Int)
    let qI : Int := (q : Int)
    let e1 := ceilDiv (first18 * qI) pI
    let e2 := ceilDiv (second18 * qI * qI) (pI * pI)
    let env0 := if bleInt e1 e2 then e1 else e2
    let env1 := if bleInt zero18 env0 then zero18 else env0
    let w1 := ceilDiv (v1 * qI) pI; let p1 := if bleInt m1 w1 then m1 else w1
    let w2 := ceilDiv (v2 * qI) pI; let p2 := if bleInt m2 w2 then m2 else w2
    let w3 := ceilDiv (v3 * qI) pI; let p3 := if bleInt m3 w3 then m3 else w3
    let pe := ceilDiv ((p1 + p2 + p3) * qI) pI
    if bleInt env1 pe then env1 else pe

def foldFixedRowsFast (zero18 first18 second18 m1 m2 m3 v1 v2 v3 multN multD : Int) :
    List (Nat × Nat × Int) → Int → Int → Int × Int
  | [], s, l => (s, l)
  | (p, q, sh) :: rest, s, l =>
    let env := trapEnvFast18 zero18 first18 second18 m1 m2 m3 v1 v2 v3 p q
    let wgt := ceilDiv (multN * env) multD
    foldFixedRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 multN multD rest
      (s + wgt) (l + mulHi18 wgt sh)

def foldWideRowsFast (zero18 first18 second18 m1 m2 m3 v1 v2 v3 : Int) :
    List (Nat × Nat × Int × RatQ) → Int → Int → Int × Int
  | [], s, l => (s, l)
  | (p, q, sh, c) :: rest, s, l =>
    let env := trapEnvFast18 zero18 first18 second18 m1 m2 m3 v1 v2 v3 p q
    let wgt := ceilDiv (c.num * env) (c.den : Int)
    foldWideRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 rest
      (s + wgt) (l + mulHi18 wgt sh)

def mapHeightsFast (zero18 first18 second18 m1 m2 m3 v1 v2 v3 : Int) :
    List (Nat × Nat × Int × RatQ) → List Int
  | [] => []
  | (p, q, _, _) :: rest =>
    trapEnvFast18 zero18 first18 second18 m1 m2 m3 v1 v2 v3 p q ::
      mapHeightsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 rest

def checkEnvFast3 (i : Nat) (w : EnvWin) (e : SciHi × SciHi × SciHi) : Bool :=
  let ch := swEnvChoice i
  let tc := swChoiceTail i
  let bCell := w.1; let a := w.2.1; let b := w.2.2.1; let wLo := w.2.2.2.1; let wHi := w.2.2.2.2
  let lo := a.sub wLo; let hi := b.add wHi
  let fIdx := feeIdxOfFixed lo
  if !wLo.isPos || !wHi.isPos || !bCell.isPos ||
     !RatQ.le (feeGridRat fIdx) lo || !RatQ.le ⟨8, 1⟩ (feeGridRat fIdx) || !RatQ.le a b then false
  else
    let zero18 := windowIntegralFast18 a b wLo wHi
    let first18 := ((RatQ.ofNat 2).div a).to18Hi
    let invLo := (RatQ.ofNat 1).div lo; let invA := (RatQ.ofNat 1).div a
    let invB := (RatQ.ofNat 1).div b; let invHi := (RatQ.ofNat 1).div hi
    let jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
    let var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
    let var2 := (invA.mul invA).sub (invB.mul invB)
    let var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
    let secondQ := jumps.add ((var1.add var2).add var3)
    let second18 := secondQ.to18Hi
    let m1 := invA.to18Hi
    let m2 := invB.to18Hi
    let m3 := (invA.sub invB).to18Hi
    let v1 := ((RatQ.ofNat 2).div (wLo.mul lo)).to18Hi
    let v2 := ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).to18Hi
    let v3 := ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi
    let eHalfLo := expNegHi18 lo.num.toNat (2 * lo.den)
    let eTwoLo := expNegHi18 (2 * lo.num.toNat) lo.den
    let trivial18 := if bleInt SW18 eTwoLo then SW18 else mulHi18 zero18 (divHi18 eHalfLo (SW18 - eTwoLo))
    let harmHalf18 := ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2
    let omit18 := divHi18 eHalfLo lo.to18Lo
    let bOmit18 := mulHi18 bCell.to18Hi omit18
    let sumPair : Int × Int :=
      if ch.zkMode == 0 then
        let s0 := mulHi18 zero18 ch.short0Mul18
        foldFixedRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3
          ch.multQ.num (ch.multQ.den : Int) ch.fixedRows s0 0
      else if ch.zkMode == 1 then
        let s0 := mulHi18 zero18 ch.short0Mul18
        foldWideRowsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows s0 0
      else
        let hs := mapHeightsFast zero18 first18 second18 m1 m2 m3 v1 v2 v3 ch.wideRows
        if !checkCumAbelOkFast ch.wideRows hs then (-1, -1)
        else foldCumAbelFast ch.wideRows hs 0 0
    if bltInt sumPair.1 0 then false
    else
      let ts18 := (tc.tsMulQ.mul secondQ).to18Hi
      let shT := divHi18 ts18 tc.endLo
      let lgT := mulHi18 ts18 (divHi18 (tc.logEnd + SW18) tc.endLo + divHi18 tc.oneHalf18 (2 * tc.end2Lo))
      let A18 := sumPair.1 + shT
      let B0_18 := sumPair.2 + lgT
      let cBase := mulHi18 ch.gAlpha18 A18 + B0_18 + trivial18 + harmHalf18 + bOmit18
      let s18 := A18 + omit18
      if !(SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2) then false
      else if SwSci18.le18SciHi (cBase + feeGridVal fIdx) e.1 then true
      else SwSci18.le18SciHi (cBase + higherPrimePowerFeeHi18 lo) e.1

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
