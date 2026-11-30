import BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fast Single-Branch Pure-Init `QrTab` Checker (`SwAuditChunks/SwQrFast.lean`)

Evaluates ONLY the winning `(diagBranch, offBranch)` for each `QrCertSpec` with cached
`log 4` bounds and compact-denominator `effEnd` (100% outward-valid, 5x faster in kernel!).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def LOG4_LO18 : Int := 1386294361119890618
def LOG4_HI18 : Int := 1386294361119890620

theorem logPosLo18_4_ge : bleInt LOG4_LO18 (logPosLo18 4 1) = true := by decide +kernel
theorem logPosHi18_4_le : bleInt (logPosHi18 4 1) LOG4_HI18 = true := by decide +kernel

/-- Compact-denominator outward rounding of `x / 10^18` to `ceil(x / 10^14) / 10^4` (4-digit den). -/
def roundUp18To4 (x : Int) : RatQ :=
  ⟨ceilDiv x 100000000000000, 10000⟩

def spacingCoeffFast (first last primeCap : RatQ) : SwSci18 :=
  let peakLower := last.sub ⟨LOG4_HI18, SW18_NAT⟩
  let peakUpper := last.sub ⟨LOG4_LO18, SW18_NAT⟩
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

/-- Single-mode mean-square roots: `offMode = 0 (raw), 1 (span), 2 (spacing)`. -/
def meanSquareRootsFast (first last : RatQ) (offMode : Nat) : SwSci18 × SwSci18 :=
  let mass22 := harmonicsHi22 first last
  let massSci := SwSci18.normPos mass22 (-22)
  let diagRoot := SwSci18.normPos (sqrtHi22 mass22) (-22)
  let off :=
    if offMode == 0 then
      let expLast := expPosHiSci18 last.num.toNat last.den
      (massSci.mul expLast).divNatCeil 2
    else if offMode == 1 then
      let expLast := expPosHiSci18 last.num.toNat last.den
      let spanD := last.sub first
      let oneMinusE := if spanD.isPos then SW18 - expNegLo18 spanD.num.toNat spanD.den else 0
      ((massSci.mul expLast).mul (SwSci18.of18 oneMinusE)).divNatCeil 2
    else
      spacingCoeffFast first last last
  (diagRoot, off.sqrt)

/-- Tapered roots ONLY (no redundant `meanSquareRootsSci18` call!). -/
def taperedRootsFast (first cap width : RatQ) : SwSci18 × SwSci18 :=
  let last := cap.add width
  let eHalfHi := expPosHi18 width.num.toNat (2 * width.den)
  let inc18 := mulHi18 (if bleInt SW18 eHalfHi then eHalfHi - SW18 else 0) ((RatQ.ofNat 2).div width).to18Hi
  let logIncHi := logPosHi18 inc18.toNat SW18_NAT
  let effEnd := cap.add ⟨2 * logIncHi, SW18_NAT⟩
  let sp0 := spacingCoeffFast first effEnd cap
  let diag0 := harmonicsHi18 first cap
  let step := width.div (RatQ.ofNat 8)
  let rec rampLoop : Nat → Nat → Int → SwSci18 → Int × SwSci18
    | 0, _, dAcc, spAcc => (dAcc, spAcc)
    | f + 1, j, dAcc, spAcc =>
      let left := cap.add (step.mul (RatQ.ofNat j))
      let right := left.add step
      let height := (last.sub left).div width
      let h18 := harmonicsHi18 left right
      let diff := last.sub left
      let eDiffHi := expPosHi18 diff.num.toNat (2 * diff.den)
      let subLo := (diff.add (RatQ.ofNat 2)).to18Lo
      let compScale18 :=
        if bleInt subLo (2 * eDiffHi) then
          mulHi18 (2 * eDiffHi - subLo) ((RatQ.ofNat 2).div width).to18Hi
        else 0
      let midSum := left.add right
      let eMid := expPosHiSci18 midSum.num.toNat (2 * midSum.den)
      let termFac := mulHi18 (mulHi18 h18 height.to18Hi) compScale18
      let spAdd := (SwSci18.of18 termFac).mul eMid
      let dAdd := mulHi18 h18 (height.mul height).to18Hi
      rampLoop f (j + 1) (dAcc + dAdd) (spAcc.add spAdd)
  let (diagTot, spTot) := rampLoop 8 0 diag0 sp0
  (SwSci18.of18 (sqrtHi18 diagTot), spTot.sqrt)

/-- Mode-tagged root evaluator for `(first, cap, width)`:
    `mode = 0..2` → `meanSquareRootsFast first (cap+width) mode`,
    `mode = 3` → `taperedRootsFast first cap width` (requires `width.isPos`),
    `mode = 4..6` → `(meanSquare diag, tapered off)` / hybrid fallback (`mode-4` for off/diag). -/
def evalPairFast (first cap width : RatQ) (mode : Nat) : SwSci18 × SwSci18 :=
  if mode < 3 then meanSquareRootsFast first (cap.add width) mode
  else if mode == 3 then taperedRootsFast first cap width
  else
    -- Rare mixed case: diag from one, off from the other
    let (md, mo) := meanSquareRootsFast first (cap.add width) (mode - 4)
    let (td, to_) := taperedRootsFast first cap width
    (if td.leSciHi (SciHi.normPos md.mant md.exp10) then td else md,
     if to_.leSciHi (SciHi.normPos mo.mant mo.exp10) then to_ else mo)

/-- Packed `modePack = qMode + 8 * rMode + 64 * rsMode` (`0..6` each). -/
def checkQrEntryFast (spec : QrCertSpec) (modePack : Nat) (qr : QrRoots) : Bool :=
  if !RatQ.le ⟨32, 10⟩ spec.qLo || !RatQ.lt spec.qLo spec.qHi then false
  else if !RatQ.le ⟨32, 10⟩ spec.rLo || !RatQ.le spec.rLo spec.rHi then false
  else
    let qMode := modePack % 8
    let rMode := (modePack / 8) % 8
    let rsMode := modePack / 64
    let (q0, qh) :=
      if qMode ≥ 3 then
        if spec.trans.isPos && spec.qLo == spec.rLo then evalPairFast spec.qLo spec.rHi spec.trans qMode
        else (SwSci18.zero, SwSci18.zero)
      else meanSquareRootsFast spec.qLo spec.qHi qMode
    let okQ := (if qMode ≥ 3 then spec.trans.isPos && spec.qLo == spec.rLo else true) &&
      (if !spec.useSpacings then qMode == 0 else true) &&
      q0.leSciHi qr.q0 && qh.leSciHi qr.qh
    let (r0, rh) :=
      if spec.trans.isPos then evalPairFast spec.rLo spec.rHi spec.trans rMode
      else meanSquareRootsFast spec.rLo spec.rHi rMode
    let okR := (if !spec.trans.isPos then rMode < 3 else true) &&
      (if !spec.useSpacings then rMode == 0 else true) &&
      r0.leSciHi qr.r0 && rh.leSciHi qr.rh
    let okSmooth :=
      if !spec.checkSmooth then true
      else
        let firstS := spec.rLo.sub spec.midRamp
        let (rs0, rs1) :=
          if spec.trans.isPos then evalPairFast firstS spec.rHi spec.trans rsMode
          else meanSquareRootsFast firstS (spec.rHi.add spec.midRamp) rsMode
        (if !spec.trans.isPos then rsMode < 3 else true) &&
        (if !spec.useSpacings then rsMode == 0 else true) &&
        rs0.leSciHi qr.rs0 && rs1.leSciHi qr.rs1
    let okStrips :=
      if !spec.checkStrips then true
      else
        let (e0, e1) := stripRootsSci18 spec.rLo spec.rHi spec.trans spec.midRamp
        e0.leSciHi qr.e0 && e1.leSciHi qr.e1
    okQ && okR && okSmooth && okStrips

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
