import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

abbrev ProfileOffResult := List RRow × List RRow × List RRow × RemBlkExp × Nat

def ProfileRunConfig.k0 (c : ProfileRunConfig) (j : ℕ) := profileK0 c.fsiQ c.fsiR c.yf c.yfR j
def ProfileRunConfig.km (c : ProfileRunConfig) (j : ℕ) := profileKMax c.bQ c.fsiQ c.fsiR j
def ProfileRunConfig.cap (c : ProfileRunConfig) (j : ℕ) := profileSplitCap c.aQ c.bQ c.fsiQ c.fsiR j
def ProfileRunConfig.idx (c : ProfileRunConfig) (j : ℕ) := (c.km j-1)/(2*c.fsiR)

def profileFwd (c : ProfileRunConfig) (s : ProfileRunState) (j : ℕ) :=
  if j ≤ c.yf then c.pK0Init else seekFwd (c.k0 j-1) s.pK0

def profileTop (c : ProfileRunConfig) (s : ProfileRunState) (j : ℕ) :=
  if c.k0 j ≤ c.km j then seekRev (c.km j) s.pMax else s.pMax

def profileBlkNext (c : ProfileRunConfig) (s : ProfileRunState) (j : ℕ) :=
  stepRemBlkExpNat c.isLin s.blkSt (c.idx j) (profileSubNum c.bQ c.fsiQ (j-1)) (c.bQ.den*c.fsiQ)
    (expPosLo18 2 c.fsiQ).toNat (expPosHi18 2 c.fsiQ).toNat (expPosHi18 3 c.fsiQ).toNat

def profileRunOff (c : ProfileRunConfig) (s : ProfileRunState) (j : ℕ) : ProfileOffResult :=
  if c.k0 j ≤ c.km j then
    let ksplit := profileSplitIndex (profileSubNum c.aQ c.fsiQ j) c.fsiR (c.aQ.den*c.fsiQ) (c.k0 j) (c.km j)
    let row0 := if j ≤ c.yf then headRow c.pK0Init else headRow (profileFwd c s j)
    profileOffRead c.isLin c.fsiR c.rt.kStart c.zf c.yf j (c.k0 j) (c.km j) ksplit (2*c.fsiR)
      (c.aQ.den*c.fsiQ) (profileSubNum c.aQ c.fsiQ j) c.invBHi c.invBLo c.ce18 c.ceUmin18 c.c2E2Umin18
      c.expAtUmin18 c.h4fLo c.h4fHi c.t1_yf c.tail_yf s.exp1 c.xs0Lo c.xs0Hi c.stepXsLo c.stepXsHi
      c.Ai c.cs (profileBlkNext c s j) row0 (headRow (profileTop c s j)) s.pSp s.pBlk1 s.pBlk0
  else (s.pSp,s.pBlk1,s.pBlk0,s.blkSt,0)

def profileStepFromOut (c : ProfileRunConfig) (s : ProfileRunState) (j : ℕ)
    (m : Nat × Nat) (out : ProfileOffResult) : ProfileRunActive :=
  let (_,mh) := m
  let (ps,p1,p0,bst,v) := out
  let diag := profileDiagValue c.isLin c.fsiQ j c.yf mh c.expAtUmin18 c.Ai c.aQ c.bQ
  let w := mulHiN c.norm18 (diag+v)
  ⟨⟨profileTop c s j,ps,p1,p0,profileFwd c s j, if c.isLin then 0 else mulHiN s.exp1 c.sExp1Hi,bst⟩,
    w,mulHiN mh w,decide (c.k0 j > c.km j) || (decide (c.rt.kStart ≤ c.k0 j) && decide (c.km j ≤ c.rt.kEnd))⟩

theorem profileRunActiveStep_eq {c : ProfileRunConfig} (e : ProfileConfigEquations c)
    (s : ProfileRunState) (j : ℕ) :
    profileRunActiveStep c s j = profileStepFromOut c s j (gridBinMassBoundsN inv128Val c.fsiQ j) (profileRunOff c s j) := by
  unfold profileRunActiveStep profileStepFromOut profileRunOff profileDiagValue
  dsimp only [profileRunBSub, ProfileRunConfig.k0, ProfileRunConfig.km, ProfileRunConfig.idx,
    profileK0,profileKMax,profileTop,profileFwd,profileBlkNext,profileSubNum,profileSplitIndex]
  rw [e.grid,e.k19Q,e.k19R,e.aNum,e.bNum,e.aDen,e.bDen,e.blk,e.base,e.rem2Lo,e.rem2Hi,e.rem3Hi]
  rfl

theorem profileStepFromOut_fields (c : ProfileRunConfig) (s : ProfileRunState) (j : ℕ)
    (m : Nat × Nat) (out : ProfileOffResult) :
    let r := profileStepFromOut c s j m out
    let diag := profileDiagValue c.isLin c.fsiQ j c.yf m.2 c.expAtUmin18 c.Ai c.aQ c.bQ
    r.next = ⟨profileTop c s j,out.1,out.2.1,out.2.2.1,profileFwd c s j,
      if c.isLin then 0 else mulHiN s.exp1 c.sExp1Hi,out.2.2.2.1⟩ ∧
    r.valNoM = mulHiN c.norm18 (diag+out.2.2.2.2) ∧
    (r.inBounds = true ↔ c.k0 j > c.km j ∨ c.rt.kStart ≤ c.k0 j ∧ c.km j ≤ c.rt.kEnd) := by
  rcases m with ⟨m0,m1⟩
  rcases out with ⟨ps,p1,p0,bs,w⟩
  simp [profileStepFromOut]
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
