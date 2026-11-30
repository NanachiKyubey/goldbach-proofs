import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Regime 1 Checker (`B0` + `BM`, `215` bins, `u ≤ 9` and mixed `u = 9` bins)

Zero-Mathlib executable verifier for all `215` small/mixed bins of `bins18For`:
- `si = 16`: `j = 1..76`
- `si = 8`: `j = 1..73` (`j = 73` mixed at `p ≤ 8191`)
- `si = 4`: `j = 1..37` (`j = 37` mixed at `p ≤ 8191`)
- `si = 2`: `j = 1..19` (`j = 19` mixed at `p ≤ 8191`)
- `si = 1`: `j = 1..10` (`j = 10` mixed at `p ≤ 8191`)

All primes up to `eps16 160 = 22026` lie in `segPrimeMask 1 11013`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

def S28Nat : Nat := 10000000000000000000000000000

def SMALL_MASK_W : Nat := 11013

def extractPrimesGo (pm : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n + 1 =>
    let rest := extractPrimesGo pm (i + 1) n
    if pm.testBit (i - 1) then (2 * i + 1) :: rest else rest

def extractPrimes (pm L0 L1 : Nat) : List Nat :=
  extractPrimesGo pm L0 (L1 - L0)

def checkSciCount18 (c : Nat) (h : SciHi18) : Bool :=
  if bleInt 0 h.mant then
    if bleInt 0 h.exp10 then
      Nat.ble c (h.mant.toNat * (10 ^ h.exp10.toNat))
    else
      Nat.ble (c * (10 ^ (-h.exp10).toNat)) h.mant.toNat
  else false

def restMass28Loop : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => restMass28Loop ps (acc + ceilDivNat S28Nat (p - 1))

def surv28Loop : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => surv28Loop ps ((acc * (p - 2)) / (p - 1))

def checkSmallBin (pm stride j : Nat) (b : PrimeBin18) : Bool :=
  let A := eps16 ((j - 1) * stride)
  let B := eps16 (j * stride)
  let L0 := (A + 1) / 2
  let L1 := (B + 1) / 2
  let ps := extractPrimes pm L0 L1
  let smallP := ps.filter (fun p => Nat.ble p 8191)
  let restP := ps.filter (fun p => Nat.blt 8191 p)
  let okSmall := b.smallPrimes == smallP
  let okCnt := checkSciCount18 restP.length b.restCountHi
  let rm := restMass28Loop restP 0
  let okMassNN := bleInt 0 b.restMassHi
  let okMass := bleInt (rm : Int) b.restMassHi
  let sv := surv28Loop ps S28Nat
  let okSurvPos := bleInt 1 b.survLo18
  let okSurv := bleInt b.survLo18 (sv : Int)
  okSmall && okCnt && okMassNN && okMass && okSurvPos && okSurv

def checkSmallRange (pm si stride : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, j =>
    if checkSmallBin pm stride j (bins18For si j) then
      checkSmallRange pm si stride n (j + 1)
    else false

theorem checkSmallRange_spec (pm si stride : Nat) :
    ∀ (n j0 : Nat), checkSmallRange pm si stride n j0 = true →
      ∀ j, j0 ≤ j → j < j0 + n → checkSmallBin pm stride j (bins18For si j) = true
  | 0, _, _, _, hj1, hj2 => False.elim (Nat.not_lt.mpr hj1 hj2)
  | n + 1, j0, hchk, j, hj1, hj2 => by
    unfold checkSmallRange at hchk
    cases hb : checkSmallBin pm stride j0 (bins18For si j0) with
    | false =>
      rw [hb] at hchk
      cases hchk
    | true =>
      rw [hb] at hchk
      simp only [↓reduceIte] at hchk
      cases Nat.eq_or_lt_of_le hj1 with
      | inl heq =>
        subst heq
        exact hb
      | inr hlt =>
        have hrec := checkSmallRange_spec pm si stride n (j0 + 1) hchk j hlt (by
          rw [Nat.add_right_comm]
          exact hj2)
        exact hrec

theorem eps16_160_eq : eps16 160 = 22026 := by decide +kernel

theorem check_bins18_small_16 :
    checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 76 1 = true := by
  decide +kernel

theorem check_bins18_small_8 :
    checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 73 1 = true := by
  decide +kernel

theorem check_bins18_small_4 :
    checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 4 4 37 1 = true := by
  decide +kernel

theorem check_bins18_small_2 :
    checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 2 8 19 1 = true := by
  decide +kernel

theorem check_bins18_small_1 :
    checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 1 16 10 1 = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small
