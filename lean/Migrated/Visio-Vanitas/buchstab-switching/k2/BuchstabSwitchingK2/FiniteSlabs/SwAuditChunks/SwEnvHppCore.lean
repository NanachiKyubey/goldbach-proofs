import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvFast22

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Certified Degree-6 Taylor Polynomial Core for `higherPrimePowerFee` (`SwEnvHppCore.lean`)

Zero-Mathlib (`Init`-only) precomputed Taylor-6 upper-bound envelope for `higherPrimePowerFeeReal`
and `exp(-lo/2)` across 206 grid points on `[15, 160]`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def hppGridRat (i : Nat) : RatQ :=
  if i < 60 then ⟨60 + (i : Int), 4⟩
  else if i < 130 then ⟨60 + ((i - 60 : Nat) : Int), 2⟩
  else if i < 185 then ⟨65 + ((i - 130 : Nat) : Int), 1⟩
  else if i < 205 then ⟨120 + 2 * ((i - 185 : Nat) : Int), 1⟩
  else ⟨160, 1⟩

def hppGridIdx (lo : RatQ) : Nat :=
  let q4 : Nat := (4 * lo.num.toNat) / lo.den
  if q4 < 60 then 0
  else if q4 < 120 then q4 - 60
  else
    let q2 : Nat := (2 * lo.num.toNat) / lo.den
    if q2 < 130 then 60 + (q2 - 60)
    else
      let q1 : Nat := lo.num.toNat / lo.den
      if q1 < 120 then 130 + (q1 - 65)
      else if q1 < 160 then 185 + (q1 - 120) / 2
      else 205

structure HppPoly where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  eHalfHi : Int
  eTwoHi  : Int
  deriving DecidableEq, Repr, Inhabited

def computeHppPoly (u0 : RatQ) : HppPoly :=
  let log2Lo := ((LOG2_LO22 / 10000 : Nat) : Int)
  let log2Rat : RatQ := ⟨log2Lo, SW18_NAT⟩
  let e25 := expNegHi18 (25 * log2Lo.toNat) (2 * SW18_NAT)
  let ratioHi := expNegHi18 log2Lo.toNat (2 * SW18_NAT)
  let oneMinusRatioLo := SW18 - ratioHi
  let tail := if bleInt oneMinusRatioLo 0 then SW18 else ceilDiv (27 * e25 * SW18) (23 * 25 * oneMinusRatioLo)
  let eHalfHi := expNegHi18 u0.num.toNat (2 * u0.den)
  let eHalfLo := expNegLo18 u0.num.toNat (2 * u0.den)
  let eTwoHi := expNegHi18 (2 * u0.num.toNat) u0.den
  let rec loop : Nat → Nat → Int → Int → Int → Int → Int → Int → Int → (Int × Int × Int × Int × Int × Int × Int)
    | 0, _, s0, s1, s2, s3, s4, s5, s6 => (s0, s1, s2, s3, s4, s5, s6)
    | f + 1, k, s0, s1, s2, s3, s4, s5, s6 =>
      let u0k := u0.div (RatQ.ofNat k)
      if RatQ.le log2Rat u0k then
        let e2Hi := expNegHi18 ((k - 2) * u0.num.toNat) (2 * k * u0.den)
        let e2Lo := expNegLo18 ((k - 2) * u0.num.toNat) (2 * k * u0.den)
        let km2 : Int := ((k - 2 : Nat) : Int)
        let kI : Int := (k : Int)
        let a0 := ceilDiv eHalfHi kI + ceilDiv (2 * e2Hi) (kI * km2)
        let a1 := eHalfLo / (2 * kI) + e2Lo / (kI * kI)
        let a2 := ceilDiv eHalfHi (8 * kI) + ceilDiv (km2 * e2Hi) (4 * kI * kI * kI)
        let a3 := eHalfLo / (48 * kI) + (km2 * km2 * e2Lo) / (24 * kI * kI * kI * kI)
        let a4 := ceilDiv eHalfHi (384 * kI) + ceilDiv (km2 * km2 * km2 * e2Hi) (192 * kI * kI * kI * kI * kI)
        let a5 := eHalfLo / (3840 * kI) + (km2 * km2 * km2 * km2 * e2Lo) / (1920 * kI * kI * kI * kI * kI * kI)
        let a6 := ceilDiv eHalfHi (46080 * kI) + ceilDiv (km2 * km2 * km2 * km2 * km2 * e2Hi) (23040 * kI * kI * kI * kI * kI * kI * kI)
        loop f (k + 1) (s0 + a0) (s1 + a1) (s2 + a2) (s3 + a3) (s4 + a4) (s5 + a5) (s6 + a6)
      else
        let e1 := expNegHi18 (k * log2Lo.toNat) (2 * SW18_NAT)
        let e2 := expNegHi18 ((k - 2) * log2Lo.toNat) (2 * SW18_NAT)
        let term := ceilDiv (e1 + ceilDiv (2 * e2) ((k - 2 : Nat) : Int)) (k : Int)
        loop f (k + 1) (s0 + term) s1 s2 s3 s4 s5 s6
  let (s0, s1, s2, s3, s4, s5, s6) := loop 22 3 tail 0 0 0 0 0 0
  ⟨s0, s1, s2, s3, s4, s5, s6, eHalfHi, eTwoHi⟩

inductive HppPolyTab : Type where
  | empty
  | node (v : HppPoly) (ev od : HppPolyTab)
  deriving DecidableEq, Repr

def HppPolyTab.get : HppPolyTab → Nat → HppPoly
  | .empty, _ => ⟨0,0,0,0,0,0,0,0,0⟩
  | .node v _ _, 0 => v
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

def evalHppPoly (i : Nat) (p : HppPoly) (lo : RatQ) : Int × Int × Int :=
  if i == 205 then (p.c0, p.eHalfHi, p.eTwoHi)
  else
    let u0 := hppGridRat i
    let d := lo.sub u0
    let dHi := d.to18Hi
    let dLo := d.to18Lo
    let d2Hi := mulHi18 dHi dHi; let d2Lo := mulLo18 dLo dLo
    let d3Lo := mulLo18 d2Lo dLo; let d4Hi := mulHi18 d2Hi d2Hi
    let d5Lo := mulLo18 d3Lo d2Lo; let d6Hi := mulHi18 d4Hi d2Hi
    let hpp := p.c0 - mulLo18 p.c1 dLo + mulHi18 p.c2 d2Hi - mulLo18 p.c3 d3Lo +
      mulHi18 p.c4 d4Hi - mulLo18 p.c5 d5Lo + mulHi18 p.c6 d6Hi
    let efac := SW18 - dLo / 2 + ceilDiv d2Hi 8 - d3Lo / 48 + ceilDiv d4Hi 384 - d5Lo / 3840 + ceilDiv d6Hi 46080
    let eHalf := mulHi18 p.eHalfHi efac
    (hpp, eHalf, p.eTwoHi)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
