import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
private theorem groupSharpRoundedGo_eq_of_low {fsiQ fq lq k19Q cutLim sXHi : Nat}
    (hcut : cutLim ≤ k19Q) (l : List QBinOut)
    (medAcc prevM tvM : Nat) (hasMA : Bool) (mF mL spcAcc prevS tvS : Nat) (hasSA : Bool)
    (sF sL xCur : Nat) :
    groupSharpFromProfRounded.go fsiQ fq lq k19Q cutLim sXHi l medAcc prevM tvM hasMA
      mF mL spcAcc prevS tvS hasSA sF sL xCur =
    groupSharpFromProf.go fsiQ fq lq k19Q cutLim sXHi l medAcc prevM tvM hasMA
      mF mL spcAcc prevS tvS hasSA sF sL xCur := by
  induction l generalizing medAcc prevM tvM hasMA mF mL spcAcc prevS tvS hasSA sF sL xCur with
  | nil => rfl
  | cons b bs ih =>
    by_cases hf : b.j ≤ fq
    · simpa only [groupSharpFromProfRounded.go, groupSharpFromProf.go, hf, ↓reduceIte] using
        ih medAcc prevM tvM hasMA mF mL spcAcc prevS tvS hasSA sF sL xCur
    by_cases hl : b.j > lq
    · simp only [groupSharpFromProfRounded.go, groupSharpFromProf.go, hf, hl, ↓reduceIte]
    by_cases hc : b.j ≤ cutLim
    · have hh : ¬ b.j > k19Q := Nat.not_lt_of_ge (Nat.le_trans hc hcut)
      simp only [groupSharpFromProfRounded.go, groupSharpFromProf.go, hf, hl, hc, hh, ↓reduceIte, ih]
    · by_cases hh : b.j > k19Q
      · cases hasMA <;> simp only [groupSharpFromProfRounded.go, groupSharpFromProf.go,
          hf, hl, hc, hh, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, ih]
      · simp only [groupSharpFromProfRounded.go, groupSharpFromProf.go, hf, hl, hc, hh, ↓reduceIte, ih]

theorem groupSharpFromProfRounded_eq_of_low (po : ProfOut) (fsiQ fq lq cutF : Nat) (incZero : Bool)
    (hc : min cutF lq ≤ 19 * fsiQ) :
    groupSharpFromProfRounded po fsiQ fq lq cutF incZero =
      groupSharpFromProf po fsiQ fq lq cutF incZero := by
  unfold groupSharpFromProfRounded groupSharpFromProf
  dsimp only
  rw [groupSharpRoundedGo_eq_of_low hc]

private def lowCentreRest (score : ProfOut → Nat) (s0 : Nat) : List (RatQ × ProfOut) → Bool → Nat → Bool × Nat
  | [], ok, d => (ok,d)
  | (r,p)::xs, ok, d =>
    let t := mulHiN r.to18Hi.toNat (score p)
    lowCentreRest score s0 xs (ok && p.ok && decide (t ≤ s0)) (d+(s0-t))

private theorem lowRest_old (f fq lq cf : Nat) (iz : Bool) (s0 : Nat) (xs : List (RatQ × ProfOut)) (ok : Bool) (d : Nat) :
    groupCentreFromProfs.checkRest f fq lq cf iz s0 xs ok d =
      lowCentreRest (fun p => groupSharpFromProf p f fq lq cf iz) s0 xs ok d := by
  induction xs generalizing ok d with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨r,po⟩
    rw [groupCentreFromProfs.checkRest.eq_def,lowCentreRest.eq_def]
    exact ih _ _

private theorem lowRest_new (f fq lq cf : Nat) (iz : Bool) (s0 : Nat) (xs : List (RatQ × ProfOut)) (ok : Bool) (d : Nat) :
    groupCentreFromProfsRounded.checkRest f fq lq cf iz s0 xs ok d =
      lowCentreRest (fun p => groupSharpFromProfRounded p f fq lq cf iz) s0 xs ok d := by
  induction xs generalizing ok d with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨r,po⟩
    rw [groupCentreFromProfsRounded.checkRest.eq_def,lowCentreRest.eq_def]
    exact ih _ _

private theorem groupCentreRoundedRest_eq (f fq lq cf : Nat) (iz : Bool)
    (h : min cf lq ≤ 19*f) (s0 : Nat) (xs : List (RatQ × ProfOut)) (ok : Bool) (d : Nat) :
    groupCentreFromProfsRounded.checkRest f fq lq cf iz s0 xs ok d =
    groupCentreFromProfs.checkRest f fq lq cf iz s0 xs ok d := by
  have hfun : (fun p => groupSharpFromProfRounded p f fq lq cf iz) = (fun p => groupSharpFromProf p f fq lq cf iz) :=
    funext (fun p => groupSharpFromProfRounded_eq_of_low p f fq lq cf iz h)
  exact (lowRest_new f fq lq cf iz s0 xs ok d).trans
    ((congrArg (fun fn => lowCentreRest fn s0 xs ok d) hfun).trans (lowRest_old f fq lq cf iz s0 xs ok d).symm)

private def groupCentreFinish (tick : Int) (s0 : Nat) (r : Bool × Nat) : Bool × Int :=
  (r.1 && bleInt 0 tick, .ofNat (s0-mulLoN tick.toNat r.2))

theorem groupCentreFromProfsRounded_eq_of_low (c : FiniteCellCert) (xs : List (RatQ × ProfOut))
    (f fq lq cf : Nat) (iz : Bool) (h : min cf lq ≤ 19*f) :
    groupCentreFromProfsRounded c xs f fq lq cf iz = groupCentreFromProfs c xs f fq lq cf iz := by
  cases xs with
  | nil => rfl
  | cons p ps =>
    rcases p with ⟨r,p⟩
    have he := groupSharpFromProfRounded_eq_of_low p f fq lq cf iz h
    cases ps with
    | nil => exact congrArg (fun t : Nat => (p.ok,Int.ofNat t)) he
    | cons x xs =>
      let tick := ((⟨(LOG2_LO22/10000 : Nat),SW18_NAT⟩ : RatQ).div ⟨c.bNum,c.bDen⟩).to18Lo
      let R := groupSharpFromProfRounded p f fq lq cf iz
      let O := groupSharpFromProf p f fq lq cf iz
      let N := fun s0 => groupCentreFromProfs.checkRest f fq lq cf iz s0 (x::xs) p.ok 0
      have hr := groupCentreRoundedRest_eq f fq lq cf iz h R (x::xs) p.ok 0
      exact (congrArg (groupCentreFinish tick R) hr).trans (congrArg (fun t => groupCentreFinish tick t (N t)) he)

private def groupRoundedLow (f : Nat) (c : FiniteCellCert) (g : SwitchGroupCert) : Bool :=
  decide (min (((g.cap-1)/3)*f/c.stepInv) (c.yBin*f/c.stepInv) ≤ 19*f)

private def checkedCentreResult (k : Nat) (c : FiniteCellCert) (g : SwitchGroupCert)
    (p : Bool × Int) : Bool := p.1 && SwSci18.le18ScaleHi (groupSmoothedMass18WithF1 k c g p.2) g.smoothedMassHi

private theorem checkGroupF1Rounded_eq_of_low (k f : Nat) (c : FiniteCellCert)
    (ps : List (RatQ × ProfOut)) (g : SwitchGroupCert) (h : groupRoundedLow f c g = true) :
    checkGroupF1Rounded k f c ps g = checkGroupF1Only k f c ps g := by
  let span := groupQSpan k ⟨c.yBin,c.stepInv⟩ g
  let yf := c.yBin*f/c.stepInv
  let cf := ((g.cap-1)/3)*f/c.stepInv
  let pair := if !span.1 then (0,0) else ((span.2.1.num.toNat*f)/span.2.1.den,
    min yf ((span.2.2.1.num.toNat*f + span.2.2.1.den - 1)/span.2.2.1.den))
  have hy : pair.2 ≤ yf := by dsimp only [pair]; split; exact Nat.zero_le _; exact Nat.min_le_left _ _
  have hh : min cf pair.2 ≤ 19*f := Nat.le_trans (show min cf pair.2 ≤ min cf yf by omega) (of_decide_eq_true h)
  have he := groupCentreFromProfsRounded_eq_of_low c ps f pair.1 pair.2 cf span.2.2.2.1 hh
  change (if !span.2.2.2.2 then false else checkedCentreResult k c g
      (groupCentreFromProfsRounded c ps f pair.1 pair.2 cf span.2.2.2.1)) =
    (if !span.2.2.2.2 then false else checkedCentreResult k c g
      (groupCentreFromProfs c ps f pair.1 pair.2 cf span.2.2.2.1))
  exact congrArg (fun p => if !span.2.2.2.2 then false else checkedCentreResult k c g p) he

private theorem checkCellF1RoundedFull_of_low (inv : Nat → Int) (rt : RTable) (k f : Nat) (c : FiniteCellCert)
    (hcut : c.switchGroups.all (groupRoundedLow f c) = true) (h : checkCellF1Full inv rt k f c = true) :
    checkCellF1RoundedFull inv rt k f c = true := by
  unfold checkCellF1Full at h
  unfold checkCellF1RoundedFull
  by_cases hg : (!checkCellGuardsF1 k c || f % c.stepInv != 0 || rt.fsiR % c.stepInv != 0) = true
  · simp only [hg,↓reduceIte,Bool.false_eq_true] at h
  rw [ite_eq_right hg] at h ⊢
  apply List.all_eq_true.mpr
  intro g hg
  rw [checkGroupF1Rounded_eq_of_low k f c _ g (List.all_eq_true.mp hcut g hg)]
  exact List.all_eq_true.mp h g hg

/-- Bounds and low-cut checks required to reuse a previously checked slice.
    This check uses only cell and group metadata. -/
def checkF1RoundedLowBounds (f fr : Nat) (cs : List FiniteCellCert) : Bool :=
  let p := cs.foldl (fun x c =>
    let yr := c.yBin*fr/c.stepInv
    let kr := ((c.bNum*c.stepInv-c.zBin*c.bDen+c.stepInv)*fr)/(2*c.bDen*c.stepInv)+8
    (min x.1 yr,max x.2 kr)) (1000000000,0)
  let a := max 2 (p.1-2)
  let b := p.2+4
  decide (8*fr+1 ≤ a ∧ a ≤ 5000*fr+1 ∧ a ≤ b ∧ b ≤ 10000*fr) &&
    cs.all (fun c => decide (profileYBounds c fr a b) && c.switchGroups.all (groupRoundedLow f c))

theorem checkCellF1RoundedSlice_of_low {inv : Nat → Int} {k f fr : Nat} {cs : List FiniteCellCert}
    (cheap : checkF1RoundedLowBounds f fr cs = true)
    (old : checkCellF1Slice inv k f fr cs = true) : checkCellF1RoundedSlice inv k f fr cs = true := by
  let p := cs.foldl (fun x c =>
    let yr := c.yBin*fr/c.stepInv
    let kr := ((c.bNum*c.stepInv-c.zBin*c.bDen+c.stepInv)*fr)/(2*c.bDen*c.stepInv)+8
    (min x.1 yr,max x.2 kr)) (1000000000,0)
  let a := max 2 (p.1-2)
  let b := p.2+4
  let rt := fun c : FiniteCellCert => if c.mode == .linear then
      (if cs.any (fun d => d.mode == .linear) then buildRTable inv fr a b true else buildRTable inv 1 2 2 true)
    else (if cs.any (fun d => d.mode == .quad) then buildRTable inv fr a b false else buildRTable inv 1 2 2 false)
  obtain ⟨hbound,hcs⟩ := (Bool.and_eq_true _ _).mp cheap
  have hb : 8*fr+1 ≤ a ∧ a ≤ 5000*fr+1 ∧ a ≤ b ∧ b ≤ 10000*fr := of_decide_eq_true hbound
  unfold checkCellF1Slice at old
  dsimp only at old
  have old' : (if !(8*fr+1 ≤ a) then false else cs.all (fun c => checkCellF1Full inv (rt c) k f c)) = true := by
    simpa only [a,b,p,rt] using old
  simp only [hb.1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at old'
  unfold checkCellF1RoundedSlice
  dsimp only
  change (if ¬(8*fr+1 ≤ a ∧ a ≤ 5000*fr+1 ∧ a ≤ b ∧ b ≤ 10000*fr) then false else
    cs.all (fun c => decide (profileYBounds c fr a b) && checkCellF1RoundedFull inv (rt c) k f c)) = true
  rw [ite_eq_right (fun h => h hb)]
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨hy,hg⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hcs c hc)
  exact (Bool.and_eq_true _ _).mpr ⟨hy,checkCellF1RoundedFull_of_low inv (rt c) k f c hg (List.all_eq_true.mp old' c hc)⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
