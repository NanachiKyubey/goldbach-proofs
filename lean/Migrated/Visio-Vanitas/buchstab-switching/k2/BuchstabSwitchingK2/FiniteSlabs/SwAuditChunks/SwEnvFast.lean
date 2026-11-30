import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvChoices

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-- Pure structurally-recursive Abel-summation monotonicity check (kernel-reducible, zero WF recursion). -/
def checkCumAbelOkFastGo (shPrev : Int) (cPrev : RatQ) (hPrev : Int) :
    List (Nat × Nat × Int × RatQ) → List Int → Bool
  | [], [] => true
  | (_, _, sh, c) :: rs, h :: hs =>
    bleInt 0 h && bleInt h hPrev && c.isPos && bleInt 0 sh &&
    RatQ.le cPrev c &&
    bleInt (cPrev.num * shPrev * (c.den : Int)) (c.num * sh * (cPrev.den : Int)) &&
    checkCumAbelOkFastGo sh c h rs hs
  | _, _ => false

def checkCumAbelOkFast : List (Nat × Nat × Int × RatQ) → List Int → Bool
  | (_, _, sh, c) :: rs, h :: hs =>
    bleInt 0 h && c.isPos && bleInt 0 sh && checkCumAbelOkFastGo sh c h rs hs
  | _, _ => false

def foldCumAbelFast : List (Nat × Nat × Int × RatQ) → List Int → Int → Int → Int × Int
  | [(_, _, sh, c)], [h], s, l =>
    let wgt := ceilDiv (c.num * h) (c.den : Int)
    (s + wgt, l + mulHi18 wgt sh)
  | (_, _, sh, c) :: rs, h1 :: h2 :: hs, s, l =>
    let dh := if bleInt h2 h1 then h1 - h2 else 0
    let wgt := ceilDiv (c.num * dh) (c.den : Int)
    foldCumAbelFast rs (h2 :: hs) (s + wgt) (l + mulHi18 wgt sh)
  | _, _, s, l => (s, l)

def checkEnvChoiceFast (ch : PrecompChoice) (w : EnvWin) (e : SciHi × SciHi × SciHi) : Bool :=
  let bCell := w.1
  let a := w.2.1
  let b := w.2.2.1
  let wLo := w.2.2.2.1
  let wHi := w.2.2.2.2
  if !wLo.isPos || !wHi.isPos || !RatQ.le ⟨8, 1⟩ (a.sub wLo) || !RatQ.le a b then false
  else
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
    let epMass := [((RatQ.ofNat 1).div (wLo.mul lo)).to18Hi, (invLo.sub invA).to18Hi,
                   (invA.sub invB).to18Hi, (invB.sub invHi).to18Hi]
    let epVar := [(invLo.div (wLo.mul lo)).to18Hi, ((RatQ.ofNat 2).mul (invLo.div (wLo.mul lo))).to18Hi,
                  ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi,
                  ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).to18Hi]
    let eHalfLo := expNegHi18 lo.num.toNat (2 * lo.den)
    let eTwoLo := expNegHi18 (2 * lo.num.toNat) lo.den
    let trivial18 := if bleInt SW18 eTwoLo then SW18 else mulHi18 zero18 (divHi18 eHalfLo (SW18 - eTwoLo))
    let powers18 := ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2 +
      higherPrimePowerFeeHi18 lo
    let omit18 := divHi18 eHalfLo lo.to18Lo
    let bOmit18 := mulHi18 bCell.to18Hi omit18
    let sumPair : Int × Int :=
      if ch.zkMode == 0 then
        let s0 := mulHi18 zero18 ch.short0Mul18
        ch.fixedRows.foldl (fun (acc : Int × Int) row =>
          let env := trapEnvAt18 zero18 first18 second18 epMass epVar row.1 row.2.1
          let wgt := ceilDiv (ch.multQ.num * env) (ch.multQ.den : Int)
          (acc.1 + wgt, acc.2 + mulHi18 wgt row.2.2)) (s0, 0)
      else if ch.zkMode == 1 then
        let s0 := mulHi18 zero18 ch.short0Mul18
        ch.wideRows.foldl (fun (acc : Int × Int) row =>
          let env := trapEnvAt18 zero18 first18 second18 epMass epVar row.1 row.2.1
          let wgt := ceilDiv (row.2.2.2.num * env) (row.2.2.2.den : Int)
          (acc.1 + wgt, acc.2 + mulHi18 wgt row.2.2.1)) (s0, 0)
      else
        let hs := ch.wideRows.map fun row =>
          trapEnvAt18 zero18 first18 second18 epMass epVar row.1 row.2.1
        if !checkCumAbelOkFast ch.wideRows hs then (-1, -1)
        else foldCumAbelFast ch.wideRows hs 0 0
    if bltInt sumPair.1 0 then false
    else
      let ts18 := ((ch.multQ.div ch.width).mul secondQ).to18Hi
      let endLo := ch.endQ.to18Lo
      let end2Lo := mulLo18 endLo endLo
      let logEnd := logRatHi18 ch.endQ (RatQ.ofNat 1)
      let shT := divHi18 ts18 endLo
      let lgT := mulHi18 ts18
        (divHi18 (logEnd + SW18) endLo + divHi18 ((RatQ.ofNat 1).add ch.halfW).to18Hi (2 * end2Lo))
      let A18 := sumPair.1 + shT
      let B0_18 := sumPair.2 + lgT
      let c18 := mulHi18 ch.gAlpha18 A18 + B0_18 + trivial18 + powers18 + bOmit18
      let s18 := A18 + omit18
      SwSci18.le18SciHi c18 e.1 && SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
