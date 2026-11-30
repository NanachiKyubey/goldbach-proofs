import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def headBinsForPure (si fp : Nat) : Nat :=
  if si == 16 && fp == 47 then 62
  else if si == 8 && fp == 47 then 31
  else if si == 8 && fp == 19 then 24
  else 0

def checkEnvCutLoPure (k idx : Nat) (cutQ : RatQ) : Bool :=
  match envLookupBMax k idx with
  | some (w, _, _) =>
    Nat.blt 0 w.1.den && Nat.blt 0 w.2.1.den && Nat.blt 0 w.2.2.1.den &&
    Nat.blt 0 w.2.2.2.1.den && Nat.blt 0 w.2.2.2.2.den &&
    RatQ.lt cutQ (w.2.1.sub w.2.2.2.1)
  | none => false

def swMomTargetNZPure (tgt : SciHi × SciHi) : Bool :=
  !(tgt.1 == SciHi.zero && tgt.2 == SciHi.zero)

def checkFamDecompExtraPure (k : Nat) (yQ cutQ : RatQ) (g : SwitchGroupCert) (f : FamilyWitness) : Bool :=
  match (qrTreeOfChunk k).get (fwQrIdx f) with
  | none => false
  | some (sp, _) =>
    let okSp := sp.qLo.isPos && sp.qHi.isPos && sp.rLo.isPos && sp.rHi.isPos &&
      sp.trans.isNonneg && sp.midRamp.isNonneg &&
      (!ratEq sp.qLo yQ || !sp.trans.isPos)
    match f with
    | .single _ _ sIdx =>
      okSp && checkEnvCutLoPure k sIdx cutQ &&
      swMomTargetNZPure g.m0 && swMomTargetNZPure g.mHalf && swMomTargetNZPure g.m1
    | .double _ _ rIdx sIdx _ =>
      okSp && checkEnvCutLoPure k rIdx cutQ && checkEnvCutLoPure k sIdx cutQ &&
      swMomTargetNZPure g.m0 && swMomTargetNZPure g.mHalf
    | .hybrid _ sharp _ br0 br1 _ =>
      let checkBr (br : HybridBranch) : Bool :=
        let p := unpack7 br.idxPack
        checkEnvCutLoPure k p.1 cutQ && checkEnvCutLoPure k p.2.1 cutQ && checkEnvCutLoPure k p.2.2.1 cutQ &&
        checkEnvCutLoPure k p.2.2.2.1 cutQ && checkEnvCutLoPure k p.2.2.2.2.1 cutQ &&
        checkEnvCutLoPure k p.2.2.2.2.2.1 cutQ && checkEnvCutLoPure k p.2.2.2.2.2.2 cutQ
      okSp && sharp && sp.checkStrips && checkBr br0 && checkBr br1 &&
      swMomTargetNZPure g.m0 && swMomTargetNZPure g.mQuarter && swMomTargetNZPure g.mHalf &&
      swMomTargetNZPure g.mThreeQuarter && swMomTargetNZPure g.m1

def checkGroupDecompExtraPure (k : Nat) (c : FiniteCellCert) (g : SwitchGroupCert) : Bool :=
  let cut := (g.cap - 1) / 3
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let cutQ : RatQ := ⟨cut, c.stepInv⟩
  g.families.all (checkFamDecompExtraPure k yQ cutQ g)

def checkCellDecompExtraPure (k : Nat) (c : FiniteCellCert) : Bool :=
  Nat.ble (headBinsForPure c.stepInv c.swFoldPrime) c.zBin &&
  (c.swFoldPrime != 0 || !c.swPrimMoments) &&
  c.switchGroups.all (checkGroupDecompExtraPure k c)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
