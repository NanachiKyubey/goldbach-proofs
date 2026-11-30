import BuchstabSwitchingK2.FiniteSlabs.SharedDataExt
import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard01
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard02
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard03
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard04
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard05
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard06
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard07
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard08
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard09
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard10
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard11
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard12
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard13
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard14
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard15
import BuchstabSwitchingK2.FiniteSlabs.PGridShards.Shard16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init `eps16` & `u ≤ 19` All-Grid Box Verifier (`PrimeBitmaskSieveCheck.lean`)

Zero-Mathlib (`Init` + `SharedDataExt` + `PrimeBitmaskSieveCore` + `Shard01..16` only)
computable verification of:
1. Outward `10^20`-scaled chain certifying `eps16 j = Nat.floor (exp (j / 16))` for all `0 ≤ j ≤ 304`;
2. Concatenation of all 16 parallel `decide +kernel` shards (`Shard01..16`) into `evalShardRange 1 304`;
3. Outward `checkElemBox` certification of ALL `589 / 589` (`570` in `SharedData` + `19` in `SharedDataExt`)
   prime bins with `u ≤ 19` across all five grids (`sharedGrid16`, `sharedGrid8`, `sharedGrid4`,
   `sharedGrid2`, `sharedGrid1`, and `sharedGridExt1`).

Keeping these `decide +kernel` checks in a pure-Init module ensures `< 1 GB` peak RSS and `< 2s` build time.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

open BuchstabSwitchingK2.FiniteSlabs

/-! ## Section 1: Pure-Init `eps16` Exponential Floor Chain (`0 ≤ j ≤ 304`) -/

def E16_LO : Nat := 106449445891785942956
def E16_HI : Nat := 106449445891785942957

/-- Outward `PREC20`-scaled verification of `eps16 k = ⌊e^{k/16}⌋` for `k = j, j+1, ..., j+steps`. -/
def checkEps16Loop : Nat → Nat → Nat → Nat → Bool
  | 0, j, lo, hi =>
    let a := eps16 j
    Nat.ble (a * PREC20) lo && Nat.blt hi ((a + 1) * PREC20)
  | steps + 1, j, lo, hi =>
    let a := eps16 j
    if Nat.ble (a * PREC20) lo && Nat.blt hi ((a + 1) * PREC20) then
      let lo' := (lo * E16_LO) / PREC20
      let hi' := ceilDivNat (hi * E16_HI) PREC20
      checkEps16Loop steps (j + 1) lo' hi'
    else false

theorem check_eps16_0_304 : checkEps16Loop 304 0 PREC20 PREC20 = true := by
  decide +kernel

theorem eps16_mono_0_304 :
    (List.range 304).all (fun j => Nat.ble (eps16 j) (eps16 (j + 1))) = true := by
  decide +kernel

theorem eps16_0_eq : eps16 0 = 1 := by decide +kernel
theorem eps16_224_eq : eps16 224 = 1202604 := by decide +kernel
theorem eps16_304_eq : eps16 304 = 178482300 := by decide +kernel

/-! ## Section 2: Concatenation of All 16 Certified Shards (`1..304`) -/

def allShardSummaries : List ElemSummary :=
  expectedShard01 ++ expectedShard02 ++ expectedShard03 ++ expectedShard04 ++
  expectedShard05 ++ expectedShard06 ++ expectedShard07 ++ expectedShard08 ++
  expectedShard09 ++ expectedShard10 ++ expectedShard11 ++ expectedShard12 ++
  expectedShard13 ++ expectedShard14 ++ expectedShard15 ++ expectedShard16

theorem evalShardRange_go_append (cur a b : Nat) :
    evalShardRange.go cur a ++ evalShardRange.go (cur + a) b =
      evalShardRange.go cur (a + b) := by
  induction a generalizing cur with
  | zero =>
    simp only [evalShardRange.go, List.nil_append, Nat.zero_add, Nat.add_zero]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [evalShardRange.go, List.cons_append]
    congr 1
    have hstep : cur + 1 + a = cur + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
    rw [← hstep]
    exact ih (cur + 1)

theorem evalShardRange_append {a b c : Nat} (hab : a ≤ b) (hbc : b < c) :
    evalShardRange a b ++ evalShardRange (b + 1) c = evalShardRange a c := by
  have h1 : ¬ (b < a) := Nat.not_lt.mpr hab
  have h2 : ¬ (c < b + 1) := Nat.not_lt.mpr hbc
  have h3 : ¬ (c < a) := Nat.not_lt.mpr (Nat.le_trans hab (Nat.le_of_lt hbc))
  simp only [evalShardRange, h1, h2, h3, ↓reduceIte]
  have hcur : a + (b - a + 1) = b + 1 := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hab]
  have hlen : (b - a + 1) + (c - (b + 1) + 1) = c - a + 1 := by
    apply Nat.add_left_cancel (n := a)
    have hle_ac : a ≤ c := Nat.le_trans hab (Nat.le_of_lt hbc)
    calc a + ((b - a + 1) + (c - (b + 1) + 1))
        = (a + (b - a) + 1) + (c - (b + 1)) + 1 := by
            rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
      _ = (b + 1) + (c - (b + 1)) + 1 := by rw [Nat.add_sub_of_le hab]
      _ = c + 1 := by rw [Nat.add_sub_of_le hbc]
      _ = a + (c - a) + 1 := by rw [Nat.add_sub_of_le hle_ac]
      _ = a + (c - a + 1) := by rw [Nat.add_assoc]
  have h := evalShardRange_go_append a (b - a + 1) (c - (b + 1) + 1)
  rw [hcur, hlen] at h
  exact h

private theorem shard_append_step {lo mid hi : Nat} {xs ys : List ElemSummary}
    (h1 : evalShardRange lo mid = xs) (h2 : evalShardRange (mid + 1) hi = ys)
    (hlo : lo ≤ mid) (hhi : mid < hi) :
    evalShardRange lo hi = xs ++ ys := by
  rw [← h1, ← h2]
  exact (evalShardRange_append hlo hhi).symm

theorem evalShardRange_1_304 : evalShardRange 1 304 = allShardSummaries := by
  unfold allShardSummaries
  have s02 := shard_append_step cert_Shard01 cert_Shard02 (by decide) (by decide)
  have s03 := shard_append_step s02 cert_Shard03 (by decide) (by decide)
  have s04 := shard_append_step s03 cert_Shard04 (by decide) (by decide)
  have s05 := shard_append_step s04 cert_Shard05 (by decide) (by decide)
  have s06 := shard_append_step s05 cert_Shard06 (by decide) (by decide)
  have s07 := shard_append_step s06 cert_Shard07 (by decide) (by decide)
  have s08 := shard_append_step s07 cert_Shard08 (by decide) (by decide)
  have s09 := shard_append_step s08 cert_Shard09 (by decide) (by decide)
  have s10 := shard_append_step s09 cert_Shard10 (by decide) (by decide)
  have s11 := shard_append_step s10 cert_Shard11 (by decide) (by decide)
  have s12 := shard_append_step s11 cert_Shard12 (by decide) (by decide)
  have s13 := shard_append_step s12 cert_Shard13 (by decide) (by decide)
  have s14 := shard_append_step s13 cert_Shard14 (by decide) (by decide)
  have s15 := shard_append_step s14 cert_Shard15 (by decide) (by decide)
  exact shard_append_step s15 cert_Shard16 (by decide) (by decide)

/-! ## Section 3: Pure-Init All-Grid Box Verification (`589 / 589` Bins with `u ≤ 19`) -/

/-- Outward integer verifier checking that an `ElemSummary` certifies a `PrimeBinData` box. -/
def checkElemBox (s : ElemSummary) (box : PrimeBinData) : Bool :=
  let bMant := box.countSci.mant
  let bE10 := box.countSci.exp10
  let okCnt :=
    if bleInt 0 bMant then
      if bleInt 0 bE10 then
        Nat.ble s.cnt (bMant.toNat * (10 ^ bE10.toNat))
      else
        Nat.ble (s.cnt * (10 ^ (-bE10).toNat)) bMant.toNat
    else false
  let okMass := bleInt (ceilDiv s.mHi (EXTRA10 : Int)) box.massHi
  let okSq := bleInt (ceilDiv s.sqHi (EXTRA10 : Int)) box.squareMassHi
  let okS0 := bleInt 0 box.survivalLo
  let okSLoNN := bleInt 0 s.sLo
  let okSLo := bleInt box.survivalLo (s.sLo / (EXTRA10 : Int))
  let okSHi := bleInt (ceilDiv s.sHi (EXTRA10 : Int)) box.survivalHi
  okCnt && okMass && okSq && okS0 && okSLoNN && okSLo && okSHi

/-- Merge the first `k` elementary summaries from `xs`, returning `(merged, rest)` if `xs.length ≥ k`. -/
def takeMerge : Nat → List ElemSummary → ElemSummary → Option (ElemSummary × List ElemSummary)
  | 0, xs, acc => some (acc, xs)
  | _ + 1, [], _ => none
  | k + 1, x :: xs, acc => takeMerge k xs (mergeSummary acc x)

/-- Check `numBins` consecutive coarse bins (starting at bin `j`, each merging `groupSize`
    elementary 1/16-bins from `xs`) against `bins : BinTab`. -/
def checkGridFromElems (groupSize : Nat) (bins : BinTab) :
    Nat → Nat → List ElemSummary → Bool
  | 0, _, _ => true
  | numBins + 1, j, xs =>
    match takeMerge groupSize xs emptySummary with
    | none => false
    | some (s, rest) =>
      match bins.get j with
      | none => false
      | some box =>
        if checkElemBox s box then
          checkGridFromElems groupSize bins numBins (j + 1) rest
        else false

theorem allShardSummaries_sLo_nonneg :
    allShardSummaries.all (fun s => bleInt 0 s.sLo) = true := by
  decide +kernel

theorem check_sharedGrid16_u19 :
    checkGridFromElems 1 SharedDataInternal.sharedGrid16.bins 285 1 allShardSummaries = true := by
  decide +kernel

theorem check_sharedGrid8_u19 :
    checkGridFromElems 2 SharedDataInternal.sharedGrid8.bins 152 1 allShardSummaries = true := by
  decide +kernel

theorem check_sharedGrid4_u19 :
    checkGridFromElems 4 SharedDataInternal.sharedGrid4.bins 76 1 allShardSummaries = true := by
  decide +kernel

theorem check_sharedGrid2_u19 :
    checkGridFromElems 8 SharedDataInternal.sharedGrid2.bins 38 1 allShardSummaries = true := by
  decide +kernel

theorem check_sharedGrid1_u19 :
    checkGridFromElems 16 SharedDataInternal.sharedGrid1.bins 19 1 allShardSummaries = true := by
  decide +kernel

theorem check_sharedGridExt1_u19 :
    checkGridFromElems 16 sharedGridExt1.bins 19 1 allShardSummaries = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
