import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Group Pair-Disjointness & `≤ 10000` Window-Endpoint Bounds (`SwGroupDisjointCore`)

Certifies across all 1,885 cells / 2,565 groups that:
1. Consecutive `oneMed` pairs in `pairsOfFW g.families` have non-overlapping `q`-intervals
   (`RatQ.le prevHi sp.qLo`), and each group has at most one `zeroMed` pair (`ratEq sp.qLo yQ`).
2. All `sp.qHi`, `sp.rHi`, `w0.b + w0.wHi`, `w1.a`, and (for `.double`) `wR.b + wR.wHi` are `≤ 10000`,
   discharging the `b.val < a.val * 2^200` precondition of `harmonicsHi22` soundness.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-- Check pair-disjointness (at most 1 `zeroMed`, non-overlapping `oneMed` `q`-intervals)
    and `≤ 10000` upper bounds on all strip/window endpoints for group `g`. -/
def checkGroupDisjointAndBnd (k : Nat) (c : FiniteCellCert) (g : SwitchGroupCert) : Bool :=
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let limQ : RatQ := RatQ.ofNat 10000
  let rec goPairs (ps : List (FamilyWitness × FamilyWitness))
      (hasOne : Bool) (prevHi : RatQ) (hasZero : Bool) : Bool :=
    match ps with
    | [] => true
    | (f0, f1) :: rest =>
      match (qrTreeOfChunk k).get (fwQrIdx f0),
            envLookupBMax k (fwSWinIdx f0),
            envLookupBMax k (fwSWinIdx f1) with
      | some (sp, _), some (w0, _, _), some (w1, _, _) =>
        let okBnd :=
          RatQ.le sp.qHi limQ &&
          RatQ.le sp.rHi limQ &&
          RatQ.le (w0.2.2.1.add w0.2.2.2.2) limQ &&
          RatQ.le w1.2.1 limQ
        if !okBnd then false
        else if ratEq sp.qLo yQ then
          if hasZero then false
          else goPairs rest hasOne prevHi true
        else
          if hasOne && !RatQ.le prevHi sp.qLo then false
          else goPairs rest true sp.qHi hasZero
      | _, _, _ => false
  let okDbl := g.families.all (fun f =>
    match f with
    | .double _ _ rIdx _ _ =>
      match envLookupBMax k rIdx with
      | some (wR, _, _) => RatQ.le (wR.2.2.1.add wR.2.2.2.2) limQ
      | none => false
    | _ => true)
  goPairs (pairsOfFW g.families) false ⟨0, 1⟩ false && okDbl

/-- Cell-level wrapper for `checkGroupDisjointAndBnd`. -/
def checkCellDisjointAndBnd (k : Nat) (c : FiniteCellCert) : Bool :=
  c.switchGroups.all (checkGroupDisjointAndBnd k c)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
