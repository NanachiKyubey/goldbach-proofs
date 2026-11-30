import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore

set_option autoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def shiftedProfileA (a : RatQ) (i : Nat) : RatQ :=
  if i = 0 then a.add ⟨1,1000⟩ else
    (a.add ⟨1,1000⟩).add ⟨-logPosHi18 (2^i) (2^i-1), SW18_NAT⟩

def shiftedProfileB (b : RatQ) (i : Nat) : RatQ :=
  if i = 0 then b.add ⟨1,1000⟩ else
    (b.add ⟨1,1000⟩).add ⟨-logPosLo18 (2^i) (2^i-1), SW18_NAT⟩

def shiftedProfileNorm (a : RatQ) (i : Nat) : RatQ :=
  if i = 0 then ⟨1,1⟩ else
    let s : RatQ := ⟨((2^i : Nat) : Int)-1,2^i⟩
    ((s.mul s).mul a).div (a.min (shiftedProfileA a i))

def indexedLinearProfile (inv128 : Nat → Int) (rt : RTable) (f zf yf yr : Nat)
    (a b z y : RatQ) (i : Nat) : RatQ × ProfOut :=
  (shiftedProfileNorm a i,
   evalProfileFast inv128 rt f zf yf yr (shiftedProfileA a i) (shiftedProfileB b i) z y)

theorem evalCellProfs_mkRest_indexed (inv128 : Nat → Int) (rt : RTable) (f zf yf yr : Nat)
    (a b z y : RatQ) (n rem : Nat) :
    evalCellProfs.mkRest inv128 rt f a b z y zf yf yr ⟨1,1000⟩ (n+1) rem (2^n) =
      (List.range' (n+1) rem).map (indexedLinearProfile inv128 rt f zf yf yr a b z y) := by
  induction rem generalizing n with
  | zero => rfl
  | succ rem ih =>
    rw [evalCellProfs.mkRest.eq_def, List.range'_succ, List.map_cons]
    simp only [← Nat.pow_succ]
    rw [ih]
    simp only [indexedLinearProfile, shiftedProfileNorm, shiftedProfileA, shiftedProfileB,
      Nat.add_one_ne_zero, ↓reduceIte]

def cellLinearProfile (inv128 : Nat → Int) (rt : RTable) (c : FiniteCellCert) (f i : Nat) :=
  indexedLinearProfile inv128 rt f (c.zBin*f/c.stepInv) (c.yBin*f/c.stepInv)
    (c.yBin*rt.fsiR/c.stepInv) ⟨c.aNum,c.aDen⟩ ⟨c.bNum,c.bDen⟩
    ⟨c.zBin,c.stepInv⟩ ⟨c.yBin,c.stepInv⟩ i

private def selectProfiles {α : Type} (mode : WeightMode) (K : Nat) (quad base : α) (rest : List α) :=
  evalCellProfs.match_1 (fun _ => List α) mode (fun _ => [quad])
    (fun _ => if K == 0 then [base] else base :: rest)

private theorem selectProfiles_linear {α : Type} {mode : WeightMode} (K : Nat) (quad base : α)
    (rest : List α) (hm : mode = .linear) (hz : K = 0 → rest = []) :
    selectProfiles mode K quad base rest = base :: rest := by
  subst mode
  cases K with
  | zero => rw [hz rfl]; rfl
  | succ n => rfl

private theorem evalCellProfs_as_select (inv128 : Nat → Int) (rt : RTable) (c : FiniteCellCert) (f : Nat) :
    let a : RatQ := ⟨c.aNum,c.aDen⟩
    let b : RatQ := ⟨c.bNum,c.bDen⟩
    let z : RatQ := ⟨c.zBin,c.stepInv⟩
    let y : RatQ := ⟨c.yBin,c.stepInv⟩
    let zf := c.zBin*f/c.stepInv
    let yf := c.yBin*f/c.stepInv
    let yr := c.yBin*rt.fsiR/c.stepInv
    let run := evalCellProfs.mkRest inv128 rt f a b z y zf yf yr ⟨1,1000⟩ 1
    let e0 : RatQ × ProfOut := (⟨1,1⟩,evalProfileFast inv128 rt f zf yf yr (a.add ⟨1,1000⟩) (b.add ⟨1,1000⟩) z y)
    evalCellProfs inv128 rt c f = selectProfiles c.mode c.primeLogSteps (⟨1,1⟩,evalProfileFast inv128 rt f zf yf yr a b z y) e0 (run c.primeLogSteps 1) := by
  rfl

private theorem indexedLinearProfile_zero (inv128 : Nat → Int) (rt : RTable) (f zf yf yr : Nat) (a b z y : RatQ) :
    indexedLinearProfile inv128 rt f zf yf yr a b z y 0 =
    (⟨1,1⟩,evalProfileFast inv128 rt f zf yf yr (a.add ⟨1,1000⟩) (b.add ⟨1,1000⟩) z y) := by
  simp only [indexedLinearProfile, shiftedProfileA, shiftedProfileB, shiftedProfileNorm, ↓reduceIte]

theorem evalCellProfs_linear_indexed (inv128 : Nat → Int) (rt : RTable) (c : FiniteCellCert)
    (f : Nat) (hm : c.mode = .linear) :
    evalCellProfs inv128 rt c f =
      cellLinearProfile inv128 rt c f 0 :: (List.range' 1 c.primeLogSteps).map (cellLinearProfile inv128 rt c f) := by
  let a : RatQ := ⟨c.aNum,c.aDen⟩
  let b : RatQ := ⟨c.bNum,c.bDen⟩
  let z : RatQ := ⟨c.zBin,c.stepInv⟩
  let y : RatQ := ⟨c.yBin,c.stepInv⟩
  let zf := c.zBin*f/c.stepInv
  let yf := c.yBin*f/c.stepInv
  let yr := c.yBin*rt.fsiR/c.stepInv
  let K := c.primeLogSteps
  let run := evalCellProfs.mkRest inv128 rt f a b z y zf yf yr ⟨1,1000⟩ 1
  let e0 : RatQ × ProfOut := (⟨1,1⟩,evalProfileFast inv128 rt f zf yf yr (a.add ⟨1,1000⟩) (b.add ⟨1,1000⟩) z y)
  have hh := evalCellProfs_mkRest_indexed inv128 rt f zf yf yr a b z y 0 K
  have hsel := selectProfiles_linear K (⟨1,1⟩,evalProfileFast inv128 rt f zf yf yr a b z y)
    e0 (run K 1) hm (fun hk => by rw [hk]; rfl)
  have heq := (evalCellProfs_as_select inv128 rt c f).trans hsel
  have htail : run K 1 = (List.range' 1 K).map (cellLinearProfile inv128 rt c f) := hh
  exact (heq.trans (congrArg (List.cons e0) htail)).trans
    (congrArg (fun p => p :: (List.range' 1 K).map (cellLinearProfile inv128 rt c f))
       (indexedLinearProfile_zero inv128 rt f zf yf yr a b z y).symm)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
