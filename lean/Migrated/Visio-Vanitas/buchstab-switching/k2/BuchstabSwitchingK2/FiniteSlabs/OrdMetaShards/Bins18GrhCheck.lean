import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Regime 3 Checker (`BR` with `u > 19`, all `539` bins)

Zero-Mathlib executable verifier for all `539` bins of `bins18For` with `u > 19`:
- `si = 8`: `j = 153..174` (`22` bins)
- `si = 4`: `j = 77..132` (`56` bins)
- `si = 2`: `j = 39..170` (`132` bins)
- `si = 1`: `j = 20..348` (`329` bins)

Uses `M36 = 10^36` precision with normalized scientific `Sci36` tracking for BOTH `e^v` and
`e^{-u/2}` (zero underflow all the way to `u = 348`), plus the 13-term alternating Taylor
upper bound for `log(1 + 1/k)`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open BuchstabSwitchingK2.FiniteSlabs

def M36 : Nat := 1000000000000000000000000000000000000
def E8 : Nat := 100000000

def ceilDiv36 (a b : Nat) : Nat := (a + b - 1) / b

/-- `M36`-scaled outward bounds for `e^{1/s}`, `1 - e^{-1/s}`, and `e^{-1/(2s)}`. -/
def E1_HI36 : Nat := 2718281828459045235360287471352662498
def OM1_HI36 : Nat := 632120558828557678404476229838539133
def EM2_1_HI36 : Nat := 606530659712633423603799534991180454
def EM2_1_LO36 : Nat := 606530659712633423603799534991180453

def E2_HI36 : Nat := 1648721270700128146848650787814163572
def OM2_HI36 : Nat := 393469340287366576396200465008819547
def EM2_2_HI36 : Nat := 778800783071404868245170266978320648
def EM2_2_LO36 : Nat := 778800783071404868245170266978320647

def E4_HI36 : Nat := 1284025416687741484073420568062436459
def OM4_HI36 : Nat := 221199216928595131754829733021679353
def EM2_4_HI36 : Nat := 882496902584595402864892143229050737
def EM2_4_LO36 : Nat := 882496902584595402864892143229050736

def E8_HI36 : Nat := 1133148453066826316829007227811793873
def OM8_HI36 : Nat := 117503097415404597135107856770949264
def EM2_8_HI36 : Nat := 939413062813475786119710824622305085
def EM2_8_LO36 : Nat := 939413062813475786119710824622305084

structure Sci36 where
  mant : Nat
  exp10 : Int

def normSciUp36 (m : Nat) (e : Int) : Sci36 :=
  if Nat.ble (10 * M36) m then ⟨ceilDiv36 m 10, e + 1⟩ else ⟨m, e⟩

def normSciDown36 (m : Nat) (e : Int) : Sci36 :=
  if Nat.blt m M36 then ⟨m * 10, e - 1⟩ else ⟨m, e⟩

def stepEv36 (eHi : Nat) (ev : Sci36) : Sci36 :=
  normSciUp36 (ceilDiv36 (ev.mant * eHi) M36) ev.exp10

def stepEm36 (em2Hi : Nat) (em : Sci36) : Sci36 :=
  normSciDown36 (ceilDiv36 (em.mant * em2Hi) M36) em.exp10

/-- `M36`-scaled alternating Taylor upper bound for `log(1 + 1/k)` using `2*m + 1` terms. -/
def logOddHi36 (k : Nat) : Nat → Nat → Nat → Int → Int
  | 0, d, kp, acc => acc + (ceilDiv36 M36 (d * kp) : Int)
  | m + 1, d, kp, acc =>
    let kp2 := kp * k
    let acc' := acc + (ceilDiv36 M36 (d * kp) : Int) - ((M36 / ((d + 1) * kp2) : Nat) : Int)
    logOddHi36 k m (d + 2) (kp2 * k) acc'

def checkGrh18Box (stepInv j omHi em2Hi em2Lo : Nat) (ev emu emv : Sci36) (b : PrimeBin18) : Bool :=
  let k := j - 1
  let okEmpty := b.smallPrimes.isEmpty
  let okExpU := bleInt emu.exp10 (-36)
  let okExpV := bleInt emv.exp10 (-36)
  let shV := (-36 - emv.exp10).toNat
  let shU := (-36 - emu.exp10).toNat
  let p10V := 10 ^ shV
  let p10U := 10 ^ shU
  -- 1. Count check:
  let cntErr36 := ceilDiv36 (199 * emv.mant * (j * j * M36 + k * k * em2Hi))
    (5000 * stepInv * stepInv * M36 * p10V)
  let bMant := b.restCountHi.mant
  let bE10 := b.restCountHi.exp10
  let okCnt :=
    if bleInt 0 bMant then
      let lhs := ev.mant * (omHi + cntErr36) * stepInv
      let rhsBase := bMant.toNat * M36 * k
      if bleInt ev.exp10 bE10 then Nat.ble lhs (rhsBase * (10 ^ (bE10 - ev.exp10).toNat))
      else Nat.ble (lhs * (10 ^ (ev.exp10 - bE10).toNat)) rhsBase
    else false
  -- 2. Mass check:
  let aNum := (3 * k + 6 * stepInv) * M36 - (j + 6 * stepInv) * em2Lo
  let errPsi36 := ceilDiv36 (199 * emu.mant * aNum) (5000 * stepInv * M36 * p10U)
  let errDisc36 := ceilDiv36 (8 * stepInv * emu.mant * emu.mant) (k * M36 * p10U * p10U)
  let errHi36 := errPsi36 + errDisc36
  let logHi36 := logOddHi36 k 6 1 k 0
  let mHi36 : Int := logHi36 + (errHi36 : Int)
  let okMassNN := bleInt 0 b.restMassHi
  let okMass := bleInt mHi36 (b.restMassHi * (E8 : Int))
  -- 3. Survival check:
  let err3eu36 := ceilDiv36 (3 * emu.mant * emu.mant) (M36 * p10U * p10U)
  let errSLo36 := errHi36 + err3eu36
  let okSurvPos := bleInt 1 b.survLo18
  let okSurvR := Nat.ble errSLo36 M36
  let okSurv := bleInt (b.survLo18 * (j : Int) * (E8 : Int))
    ((k : Int) * ((M36 - errSLo36 : Nat) : Int))
  okEmpty && okExpU && okExpV && okCnt && okMassNN && okMass && okSurvPos && okSurvR && okSurv

def checkGrh18Range (stepInv jStart eHi omHi em2Hi em2Lo : Nat) :
    Nat → Nat → Sci36 → Sci36 → Bool
  | 0, _, _, _ => true
  | rem + 1, j, evPrev, emu =>
    let ev := stepEv36 eHi evPrev
    let emv := stepEm36 em2Hi emu
    let ok :=
      if Nat.ble jStart j then
        checkGrh18Box stepInv j omHi em2Hi em2Lo ev emu emv (bins18For stepInv j)
      else true
    if ok then checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo rem (j + 1) ev emv
    else false

def initSci36 : Sci36 := ⟨M36, -36⟩

theorem check_bins18_grh_8 :
    checkGrh18Range 8 153 E8_HI36 OM8_HI36 EM2_8_HI36 EM2_8_LO36 174 1 initSci36 initSci36 = true := by
  decide +kernel

theorem check_bins18_grh_4 :
    checkGrh18Range 4 77 E4_HI36 OM4_HI36 EM2_4_HI36 EM2_4_LO36 132 1 initSci36 initSci36 = true := by
  decide +kernel

theorem check_bins18_grh_2 :
    checkGrh18Range 2 39 E2_HI36 OM2_HI36 EM2_2_HI36 EM2_2_LO36 170 1 initSci36 initSci36 = true := by
  decide +kernel

theorem check_bins18_grh_1 :
    checkGrh18Range 1 20 E1_HI36 OM1_HI36 EM2_1_HI36 EM2_1_LO36 348 1 initSci36 initSci36 = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh
