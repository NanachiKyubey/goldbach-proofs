import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCheck
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18SmallCheck
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS01
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS02
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS03
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS04
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS05
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS06
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS07
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS08
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS09
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS10
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS11
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassS12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Regime 2 Checker (`BR` with `9 < u ≤ 19`, all `146` bins)

Concatenates the 12 certified `P36` mass shards (`j16 = 147..304`) and verifies all `146`
bins (`si=8: 74..152`, `si=4: 38..76`, `si=2: 20..38`, `si=1: 11..19`) against both
`allShardSummaries` (count & survival) and `allMass36_147_304` (`P36` mass).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18U19

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small
open BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

def allMass36_147_304 : List Nat :=
  expectedMassS01 ++ expectedMassS02 ++ expectedMassS03 ++ expectedMassS04 ++ expectedMassS05 ++ expectedMassS06 ++
  expectedMassS07 ++ expectedMassS08 ++ expectedMassS09 ++ expectedMassS10 ++ expectedMassS11 ++ expectedMassS12

theorem evalMassShardRange_147_304 : evalMassShardRange 147 304 = allMass36_147_304 := by
  unfold allMass36_147_304
  rw [← cert_MassS01]
  rw [← cert_MassS02]
  rw [← cert_MassS03]
  rw [← cert_MassS04]
  rw [← cert_MassS05]
  rw [← cert_MassS06]
  rw [← cert_MassS07]
  rw [← cert_MassS08]
  rw [← cert_MassS09]
  rw [← cert_MassS10]
  rw [← cert_MassS11]
  rw [← cert_MassS12]
  rw [evalMassShardRange_append (a := 147) (b := 225) (c := 237) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 237) (c := 244) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 244) (c := 257) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 257) (c := 272) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 272) (c := 281) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 281) (c := 287) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 287) (c := 292) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 292) (c := 297) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 297) (c := 301) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 301) (c := 303) (by decide) (by decide)]
  rw [evalMassShardRange_append (a := 147) (b := 303) (c := 304) (by decide) (by decide)]

structure MassRest where
  sum : Nat
  rest : List Nat

def takeSumMass : Nat → List Nat → Nat → Option MassRest
  | 0, xs, acc => some ⟨acc, xs⟩
  | _ + 1, [], _ => none
  | k + 1, x :: xs, acc => takeSumMass k xs (acc + x)

def checkU19Box (s : ElemSummary) (m36 : Nat) (b : PrimeBin18) : Bool :=
  let okEmpty := b.smallPrimes.isEmpty
  let okCnt := checkSciCount18 s.cnt b.restCountHi
  let okMassNN := bleInt 0 b.restMassHi
  let okMass := bleInt (m36 : Int) (b.restMassHi * 100000000)
  let okSurvPos := bleInt 1 b.survLo18
  let okSurv := bleInt b.survLo18 (s.sLo * 100000000)
  okEmpty && okCnt && okMassNN && okMass && okSurvPos && okSurv

def checkU19Range (si stride : Nat) : Nat → Nat → List ElemSummary → List Nat → Bool
  | 0, _, _, _ => true
  | n + 1, j, xs, ms =>
    match takeMerge stride xs emptySummary with
    | none => false
    | some sr =>
      match takeSumMass stride ms 0 with
      | none => false
      | some mr =>
        if checkU19Box sr.1 mr.sum (bins18For si j) then
          checkU19Range si stride n (j + 1) sr.2 mr.rest
        else false

theorem check_bins18_u19_8 :
    checkU19Range 8 2 79 74 (allShardSummaries.drop 146) allMass36_147_304 = true := by
  decide +kernel

theorem check_bins18_u19_4 :
    checkU19Range 4 4 39 38 (allShardSummaries.drop 148) (allMass36_147_304.drop 2) = true := by
  decide +kernel

theorem check_bins18_u19_2 :
    checkU19Range 2 8 19 20 (allShardSummaries.drop 152) (allMass36_147_304.drop 6) = true := by
  decide +kernel

theorem check_bins18_u19_1 :
    checkU19Range 1 16 9 11 (allShardSummaries.drop 160) (allMass36_147_304.drop 14) = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.Bins18U19
