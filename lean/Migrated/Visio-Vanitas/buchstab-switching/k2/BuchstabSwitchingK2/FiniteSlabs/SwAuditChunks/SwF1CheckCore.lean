import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Zero-Churn `f1` Lower-Ramp Strip & Guard Verification Core (`SwF1CheckCore`)

Adds the missing `!sp.trans.isPos` lower-ramp strip of `f1 = pr.2` to `groupSmoothedMass18`
(`groupSmoothedMass18WithF1`), plus the 3 tiny pure-Init guards (`checkCellGuardsF1`),
without modifying `SwTripleMassCore` or `SwCellCheckCore` (0 invalidated `.olean`s!).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-- Exact `SW18` smoothed-mass upper bound including `f1 = pr.2`'s lower-ramp strip when `!sp.trans.isPos`. -/
def groupSmoothedMass18WithF1 (k : Nat) (c : FiniteCellCert) (g : SwitchGroupCert) (centre18 : Int) : Int :=
  let bQ : RatQ := ⟨c.bNum, c.bDen⟩
  let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
  let top := bQ.add expansion
  let stripsRaw22 : Int := (pairsOfFW g.families).foldl (fun (acc : Int) (pr : FamilyWitness × FamilyWitness) =>
    let f0 := pr.1
    let f1 := pr.2
    let qi := fwQrIdx f0
    let fd0 := fwFacDen f0
    let fd1 := fwFacDen f1
    match (qrTreeOfChunk k).get qi, envLookupBMax k (fwSWinIdx f0), envLookupBMax k (fwSWinIdx f1) with
    | some (sp, _), some (w0, _, _), some (w1, _, _) =>
      let st1 := harmonicsHi22 (w0.2.1.sub w0.2.2.2.1) w0.2.1
      let st2 :=
        if !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo) then
          harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2)
        else 0
      let qm22 := harmonicsHi22 sp.qLo sp.qHi
      let term0 := ceilDiv (mulHi22 qm22 (st1 + st2)) (fd0 : Int)
      let term1 :=
        if !sp.trans.isPos then
          let st1F1 := harmonicsHi22 (w1.2.1.sub w1.2.2.2.1) w1.2.1
          ceilDiv (mulHi22 qm22 st1F1) (fd1 : Int)
        else 0
      acc + term0 + term1
    | _, _, _ => acc + SW22 * 100) 0
  let moment22 : Int := match c.mode with
    | .quad => 6 * betaMomentUpper18 yQ bQ 0 * 10000
    | .linear => 2 * primeMomentCeiling22 yQ
  let b22 := ceilDiv (bQ.num * SW22) (bQ.den : Int)
  let strips22 := mulHi22 (mulHi22 stripsRaw22 b22) moment22
  let yrec22 := expNegHi22 yQ.num.toNat yQ.den
  let repCoeff : RatQ := match c.mode with | .quad => ⟨9, 2⟩ | .linear => RatQ.ofNat 6
  let repB := repCoeff.mul bQ
  let repB22 := ceilDiv (repB.num * SW22) (repB.den : Int)
  let repeats22 :=
    if bleInt SW22 yrec22 then SW22 * 10
    else mulHi22 repB22 (ceilDiv (yrec22 * SW22) (SW22 - yrec22))
  let zrec22 := expNegHi22 zQ.num.toNat zQ.den
  let removal22 :=
    if bleInt SW22 (2 * zrec22) then SW22 * 10
    else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
  let exp2_22 := ceilDiv (expPosHi28 (2 * expansion.num.toNat) expansion.den) 1000000
  ceilDiv (mulHi22 (centre18 * 10000 + mulHi22 (strips22 + repeats22) removal22) exp2_22) 10000

/-- Check the 3 tiny pure-Init guards needed by `SwTripleMassSound`. -/
def checkCellGuardsF1 (k : Nat) (c : FiniteCellCert) : Bool :=
  (c.mode != .quad || c.primeLogSteps == 4) &&
  decide (c.bNum ≤ 10000 * c.bDen) &&
  c.switchGroups.all (fun g =>
    g.families.all (fun f =>
      match f with
      | .double _ _ _ sIdx _ =>
        match envLookupBMax k sIdx with
        | some (wS, _, _) => RatQ.le (RatQ.ofNat 8) (wS.2.1.sub wS.2.2.2.1)
        | none => false
      | _ => true))

/-- Check that every pair in every group has `sp.trans.isPos = true` and valid `f1` window lookup
    (in which case `groupSmoothedMass18WithF1 = groupSmoothedMass18` identically!). -/
def checkGroupAllTrans (k : Nat) (g : SwitchGroupCert) : Bool :=
  (pairsOfFW g.families).all (fun pr =>
    match (qrTreeOfChunk k).get (fwQrIdx pr.1), envLookupBMax k (fwSWinIdx pr.2) with
    | some (sp, _), some _ => sp.trans.isPos
    | _, _ => false)

def checkCellAllTrans (k : Nat) (c : FiniteCellCert) : Bool :=
  c.switchGroups.all (checkGroupAllTrans k)

/-- Lightweight group check evaluating ONLY `groupCentreFromProfs` + `groupSmoothedMass18WithF1 ≤ g.smoothedMassHi`. -/
def checkGroupF1Only (k fsiQ : Nat) (c : FiniteCellCert) (profs : List (RatQ × ProfOut))
    (g : SwitchGroupCert) : Bool :=
  let cut := (g.cap - 1) / 3
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let (hasOne, qLo, qHi, incZ, spanOk) := groupQSpan k yQ g
  if !spanOk then false
  else
    let yf := (c.yBin * fsiQ) / c.stepInv
    let (fq, lq) :=
      if !hasOne then (0, 0)
      else ((qLo.num.toNat * fsiQ) / qLo.den,
            min yf ((qHi.num.toNat * fsiQ + qHi.den - 1) / qHi.den))
    let cutF := (cut * fsiQ) / c.stepInv
    let (okC, ctr18) := groupCentreFromProfs c profs fsiQ fq lq cutF incZ
    let sm18 := groupSmoothedMass18WithF1 k c g ctr18
    okC && SwSci18.le18ScaleHi sm18 g.smoothedMassHi

/-- Full `f1`-inclusive smoothed-mass check for cell `c` using prebuilt `rt`. -/
def checkCellF1Full (inv128 : Nat → Int) (rt : RTable) (k fsiQ : Nat) (c : FiniteCellCert) : Bool :=
  if !checkCellGuardsF1 k c || fsiQ % c.stepInv != 0 || rt.fsiR % c.stepInv != 0 then false
  else
    let profs := evalCellProfs inv128 rt c fsiQ
    c.switchGroups.all (checkGroupF1Only k fsiQ c profs)

/-- Unified per-cell verified predicate for `groupSmoothedMass18WithF1` + all 3 guards. -/
def CellSmoothedF1Valid (inv128 : Nat → Int) (k : Nat) (c : FiniteCellCert) : Prop :=
  checkCellGuardsF1 k c = true ∧
  ∃ fsiQ fsiR kStart kEnd : Nat,
    0 < fsiQ ∧ 0 < fsiR ∧ fsiQ ∣ 128 ∧ fsiR ∣ 128 ∧
    c.stepInv ∣ fsiQ ∧ c.stepInv ∣ fsiR ∧
    8 * fsiR + 1 ≤ kStart ∧
    checkCellF1Full inv128 (buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)) k fsiQ c = true

/-- Slice verifier for `checkCellF1Full`. -/
def checkCellF1Slice (inv128 : Nat → Int) (k fsiQ fsiR : Nat) (cs : List FiniteCellCert) : Bool :=
  let (minY, maxR) := cs.foldl (fun (my, mr) c =>
    let yr := (c.yBin * fsiR) / c.stepInv
    let kr := ((c.bNum * c.stepInv - c.zBin * c.bDen + c.stepInv) * fsiR) / (2 * c.bDen * c.stepInv) + 8
    (min my yr, max mr kr)) (1000000000, 0)
  let kStart := max 2 (minY - 2)
  let kEnd := maxR + 4
  if !(8 * fsiR + 1 ≤ kStart) then false
  else
    let hasQ := cs.any (fun c => c.mode == .quad)
    let hasL := cs.any (fun c => c.mode == .linear)
    let rtQ := if hasQ then buildRTable inv128 fsiR kStart kEnd false else buildRTable inv128 1 2 2 false
    let rtL := if hasL then buildRTable inv128 fsiR kStart kEnd true  else buildRTable inv128 1 2 2 true
    cs.all (fun c =>
      let rt := if c.mode == .linear then rtL else rtQ
      checkCellF1Full inv128 rt k fsiQ c)

private theorem stripsRaw22_eq_of_all_trans (k : Nat) (top : RatQ) :
    ∀ (ps : List (FamilyWitness × FamilyWitness)) (acc : Int),
      ps.all (fun pr =>
        match (qrTreeOfChunk k).get (fwQrIdx pr.1), envLookupBMax k (fwSWinIdx pr.2) with
        | some (sp, _), some _ => sp.trans.isPos
        | _, _ => false) = true →
      ps.foldl (fun (acc : Int) (pr : FamilyWitness × FamilyWitness) =>
        let f0 := pr.1; let f1 := pr.2; let qi := fwQrIdx f0; let fd0 := fwFacDen f0; let fd1 := fwFacDen f1
        match (qrTreeOfChunk k).get qi, envLookupBMax k (fwSWinIdx f0), envLookupBMax k (fwSWinIdx f1) with
        | some (sp, _), some (w0, _, _), some (w1, _, _) =>
          let st1 := harmonicsHi22 (w0.2.1.sub w0.2.2.2.1) w0.2.1
          let st2 :=
            if !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo) then
              harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2)
            else 0
          let qm22 := harmonicsHi22 sp.qLo sp.qHi
          let term0 := ceilDiv (mulHi22 qm22 (st1 + st2)) (fd0 : Int)
          let term1 :=
            if !sp.trans.isPos then
              let st1F1 := harmonicsHi22 (w1.2.1.sub w1.2.2.2.1) w1.2.1
              ceilDiv (mulHi22 qm22 st1F1) (fd1 : Int)
            else 0
          acc + term0 + term1
        | _, _, _ => acc + SW22 * 100) acc =
      ps.foldl (fun (acc : Int) (pr : FamilyWitness × FamilyWitness) =>
        let f0 := pr.1; let qi := fwQrIdx f0; let fd := fwFacDen f0
        match (qrTreeOfChunk k).get qi, envLookupBMax k (fwSWinIdx f0) with
        | some (sp, _), some (w0, _, _) =>
          let st1 := harmonicsHi22 (w0.2.1.sub w0.2.2.2.1) w0.2.1
          let st2 :=
            if !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo) then
              harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2)
            else 0
          let qm22 := harmonicsHi22 sp.qLo sp.qHi
          acc + ceilDiv (mulHi22 qm22 (st1 + st2)) (fd : Int)
        | _, _ => acc + SW22 * 100) acc
  | [], _, _ => rfl
  | pr :: rest, acc, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have h1 := hall.1
    simp only [List.foldl_cons]
    cases hqr : (qrTreeOfChunk k).get (fwQrIdx pr.1) with
    | none => rw [hqr] at h1; exact False.elim (Bool.false_ne_true h1)
    | some qv =>
      cases hw1 : envLookupBMax k (fwSWinIdx pr.2) with
      | none => rw [hqr, hw1] at h1; exact False.elim (Bool.false_ne_true h1)
      | some w1v =>
        rw [hqr, hw1] at h1
        cases hw0 : envLookupBMax k (fwSWinIdx pr.1) with
        | none => exact stripsRaw22_eq_of_all_trans k top rest _ hall.2
        | some w0v =>
          simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
          exact stripsRaw22_eq_of_all_trans k top rest _ hall.2

/-- Whenever every pair in `g` has `sp.trans.isPos = true`, `groupSmoothedMass18WithF1 = groupSmoothedMass18`! -/
theorem groupSmoothedMass18WithF1_eq_of_all_trans {k : Nat} {c : FiniteCellCert}
    {g : SwitchGroupCert} {ctr18 : Int}
    (ht : checkGroupAllTrans k g = true) :
    groupSmoothedMass18WithF1 k c g ctr18 = groupSmoothedMass18 k c g ctr18 := by
  unfold groupSmoothedMass18WithF1 groupSmoothedMass18
  dsimp only
  rw [stripsRaw22_eq_of_all_trans k _ (pairsOfFW g.families) 0 ht]
  rfl

private theorem checkGroupF1Only_of_full {k fsiQ : Nat} {c : FiniteCellCert}
    {profs : List (RatQ × ProfOut)} {g : SwitchGroupCert} {mpId : Nat}
    (hGrp : checkGroupFull k fsiQ c profs g mpId = true)
    (ht : checkGroupAllTrans k g = true) :
    checkGroupF1Only k fsiQ c profs g = true := by
  unfold checkGroupFull at hGrp
  dsimp only at hGrp
  unfold checkGroupF1Only
  dsimp only
  split at hGrp
  · exact False.elim (Bool.false_ne_true hGrp)
  · split at hGrp
    · exact False.elim (Bool.false_ne_true hGrp)
    · split at hGrp
      · exact False.elim (Bool.false_ne_true hGrp)
      · split at hGrp
        · exact False.elim (Bool.false_ne_true hGrp)
        · rename_i hspan
          simp only [hspan]
          rw [groupSmoothedMass18WithF1_eq_of_all_trans ht]
          exact hGrp

private theorem goGroups_to_all_f1 {k fsiQ : Nat} {c : FiniteCellCert}
    {profs : List (RatQ × ProfOut)} :
    ∀ (gs : List SwitchGroupCert) (ms : List Nat),
      checkCellFull.goGroups k fsiQ c profs gs ms = true →
      gs.all (checkGroupAllTrans k) = true →
      gs.all (checkGroupF1Only k fsiQ c profs) = true
  | [], _, _, _ => rfl
  | g :: rest, [], h, ht => by
    simp only [checkCellFull.goGroups, List.all_cons, Bool.and_eq_true] at h ht ⊢
    exact ⟨checkGroupF1Only_of_full h.1 ht.1, goGroups_to_all_f1 rest [] h.2 ht.2⟩
  | g :: rest, m :: ms, h, ht => by
    simp only [checkCellFull.goGroups, List.all_cons, Bool.and_eq_true] at h ht ⊢
    exact ⟨checkGroupF1Only_of_full h.1 ht.1, goGroups_to_all_f1 rest ms h.2 ht.2⟩

/-- Zero-rerun upgrade: for any cell where `checkCellAllTrans k c = true` (e.g. ALL of Ch01..03!),
    `CellCheckValid` + `checkCellGuardsF1` immediately yields `CellSmoothedF1Valid`! -/
theorem cellSmoothedF1Valid_of_all_trans {inv128 : Nat → Int} {k : Nat} {c : FiniteCellCert}
    (hCell : CellCheckValid inv128 k c)
    (hGuards : checkCellGuardsF1 k c = true)
    (hTrans : checkCellAllTrans k c = true) :
    CellSmoothedF1Valid inv128 k c := by
  obtain ⟨fsiQ, fsiR, kStart, kEnd, gMpIds, hq, hr, hq128, hr128, hdivQ, hdivR, hk, hFull⟩ := hCell
  refine ⟨hGuards, fsiQ, fsiR, kStart, kEnd, hq, hr, hq128, hr128, hdivQ, hdivR, hk, ?_⟩
  unfold checkCellFull at hFull
  dsimp only at hFull
  split at hFull
  · exact False.elim (Bool.false_ne_true hFull)
  · rename_i hcond
    have hqMod : (fsiQ % c.stepInv != 0) = false := by
      have hm : fsiQ % c.stepInv = 0 := Nat.mod_eq_zero_of_dvd hdivQ
      simp [bne, hm]
    have hrMod : ((buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)).fsiR % c.stepInv != 0) = false := by
      have hrf : (buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)).fsiR = fsiR := rfl
      have hm : fsiR % c.stepInv = 0 := Nat.mod_eq_zero_of_dvd hdivR
      simp [hrf, bne, hm]
    unfold checkCellF1Full
    simp only [hGuards, hqMod, hrMod, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact goGroups_to_all_f1 c.switchGroups gMpIds hFull hTrans

/-- Lift any verified `checkCellF1Slice` into `CellSmoothedF1Valid`. -/
theorem checkCellF1Slice_mem_valid {inv128 : Nat → Int} {k fsiQ fsiR : Nat}
    {cs : List FiniteCellCert}
    (hq : 0 < fsiQ) (hr : 0 < fsiR) (hq128 : fsiQ ∣ 128) (hr128 : fsiR ∣ 128)
    (h : checkCellF1Slice inv128 k fsiQ fsiR cs = true) :
    ∀ c ∈ cs, CellSmoothedF1Valid inv128 k c := by
  unfold checkCellF1Slice at h
  dsimp only at h
  let p := cs.foldl (fun (my, mr) c =>
    let yr := (c.yBin * fsiR) / c.stepInv
    let kr := ((c.bNum * c.stepInv - c.zBin * c.bDen + c.stepInv) * fsiR) / (2 * c.bDen * c.stepInv) + 8
    (min my yr, max mr kr)) (1000000000, 0)
  have hk : 8 * fsiR + 1 ≤ max 2 (p.1 - 2) := by
    by_cases hlt : 8 * fsiR + 1 ≤ max 2 (p.1 - 2)
    · exact hlt
    · simp only [p, hlt, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
  have hall : cs.all (fun c =>
      let rt := if c.mode == .linear then
        (if cs.any (fun c => c.mode == .linear) = true then buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) true else buildRTable inv128 1 2 2 true)
      else
        (if cs.any (fun c => c.mode == .quad) = true then buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) false else buildRTable inv128 1 2 2 false)
      checkCellF1Full inv128 rt k fsiQ c) = true := by
    simpa only [p, hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h
  intro c hc
  have hfull0 := List.all_eq_true.mp hall c hc
  have hfull : checkCellF1Full inv128 (buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) (c.mode == .linear)) k fsiQ c = true := by
    cases hmode : c.mode with
    | quad =>
      have hQ : cs.any (fun x => x.mode == .quad) = true :=
        List.any_eq_true.mpr ⟨c, hc, by simp [hmode]⟩
      have hql : (WeightMode.quad == WeightMode.linear) = false := rfl
      simpa [hmode, hQ, hql] using hfull0
    | linear =>
      have hL : cs.any (fun x => x.mode == .linear) = true :=
        List.any_eq_true.mpr ⟨c, hc, by simp [hmode]⟩
      have hll : (WeightMode.linear == WeightMode.linear) = true := rfl
      simpa [hmode, hL, hll] using hfull0
  have hGuards : checkCellGuardsF1 k c = true := by
    by_cases hg : checkCellGuardsF1 k c = true
    · exact hg
    · have hgf : checkCellGuardsF1 k c = false := by cases h1 : checkCellGuardsF1 k c <;> simp_all
      simp [checkCellF1Full, hgf] at hfull
  have hdivQ : c.stepInv ∣ fsiQ := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases hmod : fsiQ % c.stepInv = 0
    · exact hmod
    · have h1 : (fsiQ % c.stepInv != 0) = true := by simp [bne, hmod]
      simp [checkCellF1Full, h1] at hfull
  have hdivR : c.stepInv ∣ fsiR := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases hmod : fsiR % c.stepInv = 0
    · exact hmod
    · have hrf : (buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) (c.mode == .linear)).fsiR = fsiR := rfl
      have h1 : ((buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) (c.mode == .linear)).fsiR % c.stepInv != 0) = true := by
        simp [hrf, bne, hmod]
      simp [checkCellF1Full, h1] at hfull
  exact ⟨hGuards, fsiQ, fsiR, max 2 (p.1 - 2), p.2 + 4, hq, hr, hq128, hr128, hdivQ, hdivR, hk, hfull⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
