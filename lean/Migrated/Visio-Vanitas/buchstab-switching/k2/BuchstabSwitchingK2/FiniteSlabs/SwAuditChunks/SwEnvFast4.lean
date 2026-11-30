import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvHppAll

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fast Tag-Dispatched `EnvTab` Checker (`SwEnvFast4.lean`)

Zero-Mathlib (`Init`-only) `EnvTab` verifier with exact 3-mode dispatch:
- `tag = 0` (21,705 / 21,849 entries): uses certified 206-point degree-6 Taylor `hppPolyTab` (`0` `expNegHi18` calls!)
- `tag = 1` (124 entries): uses exact `checkEnvFast3` (`SW18` exact `higherPrimePowerFeeHi18`)
- `tag = 2` (20 entries): uses exact `checkEnvFast22` (`SW22` high-precision)
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-- Fast `SW18` envelope checker using precomputed `hppPolyTab` (zero `expNegHi18` calls!). -/
def checkEnvFast4 (i : Nat) (w : EnvWin) (e : SciHi × SciHi × SciHi) : Bool :=
  let ch := swEnvChoice i
  let tc := swChoiceTail i
  let bCell := w.1; let a := w.2.1; let b := w.2.2.1; let wLo := w.2.2.2.1; let wHi := w.2.2.2.2
  let lo := a.sub wLo; let hi := b.add wHi
  let gIdx := hppGridIdx lo
  if !wLo.isPos || !wHi.isPos || !bCell.isPos ||
     !RatQ.le (hppGridRat gIdx) lo || !RatQ.le ⟨8, 1⟩ (hppGridRat gIdx) || !RatQ.le a b then false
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
    let m1 := invA.to18Hi; let m2 := invB.to18Hi; let m3 := (invA.sub invB).to18Hi
    let v1 := ((RatQ.ofNat 2).div (wLo.mul lo)).to18Hi
    let v2 := ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).to18Hi
    let v3 := ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi
    let (hpp18, eHalfLo, eTwoLo) := evalHppPoly gIdx (hppPolyTab.get gIdx) lo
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
      SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2 && SwSci18.le18SciHi (cBase + hpp18) e.1

/-- Zero-overhead tagged dispatch (`0 => Fast4`, `1 => Fast3`, `_ => Fast22`): NO double evaluation! -/
def checkEnvTagged (tag i : Nat) (w : EnvWin) (e : SciHi × SciHi × SciHi) : Bool :=
  match tag with
  | 0 => checkEnvFast4 i w e
  | 1 => checkEnvFast3 i w e
  | _ => checkEnvFast22 i w e

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
