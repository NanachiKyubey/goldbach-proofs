import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-- When Abel summation is active, round the main special-bin mass high enough
    to cover the same rounded weight used for its total variation. -/
def groupSharpFromProfRounded (po : ProfOut) (fsiQ fq lq cutF : Nat) (incZero : Bool) : Nat :=
  let k19Q := 19 * fsiQ
  let cutLim := min cutF lq
  let sXHi := (expNegHi18 1 fsiQ).toNat
  let xInit := if fq < cutLim then (expNegHi18 fq fsiQ).toNat else 0
  let rec go (l : List QBinOut)
      (medAcc prevM tvM : Nat) (hasMA : Bool) (mF mL : Nat)
      (spcAcc prevS tvS : Nat) (hasSA : Bool) (sF sL : Nat)
      (xCur : Nat) : Nat × Nat :=
    match l with
    | [] =>
      let mErr := if hasMA then mulHiN (tvM + prevM) (abelDeltaHi18 ⟨(mF - 1 : Int), fsiQ⟩ ⟨(mL : Int), fsiQ⟩) else 0
      let sErr := if hasSA then mulHiN (tvS + prevS) (abelDeltaHi18 ⟨(sF - 1 : Int), fsiQ⟩ ⟨(sL : Int), fsiQ⟩) else 0
      (medAcc + mErr, spcAcc + sErr)
    | b :: bs =>
      if b.j ≤ fq then go bs medAcc prevM tvM hasMA mF mL spcAcc prevS tvS hasSA sF sL xCur
      else if b.j > lq then
        let mErr := if hasMA then mulHiN (tvM + prevM) (abelDeltaHi18 ⟨(mF - 1 : Int), fsiQ⟩ ⟨(mL : Int), fsiQ⟩) else 0
        let sErr := if hasSA then mulHiN (tvS + prevS) (abelDeltaHi18 ⟨(sF - 1 : Int), fsiQ⟩ ⟨(sL : Int), fsiQ⟩) else 0
        (medAcc + mErr, spcAcc + sErr)
      else
        let (prevM', tvM', hasMA', mF', mL') :=
          if b.j > k19Q then
            if !hasMA then (b.valNoM, 0, true, b.j, b.j)
            else (b.valNoM, tvM + absDiffN prevM b.valNoM, true, mF, b.j)
          else (prevM, tvM, hasMA, mF, mL)
        if b.j ≤ cutLim then
          let x := xCur
          let sAmt := if 2 * x < S18N then divHiN (mulHiN b.amt x) (S18N - 2 * x) else b.amt
          let sNoM := if 2 * x < S18N then divHiN (mulHiN b.valNoM x) (S18N - 2 * x) else b.valNoM
          let sAmt := if b.j > k19Q then max sAmt (mulHiN (fastLogRatioHi18 b.j) sNoM) else sAmt
          let (prevS', tvS', hasSA', sF', sL') :=
            if b.j > k19Q then
              if !hasSA then (sNoM, 0, true, b.j, b.j)
              else (sNoM, tvS + absDiffN prevS sNoM, true, sF, b.j)
            else (prevS, tvS, hasSA, sF, sL)
          go bs (medAcc + b.amt) prevM' tvM' hasMA' mF' mL'
            (spcAcc + sAmt) prevS' tvS' hasSA' sF' sL' (mulHiN xCur sXHi)
        else
          go bs (medAcc + b.amt) prevM' tvM' hasMA' mF' mL' spcAcc prevS tvS hasSA sF sL xCur
  let ms := go po.oneMed 0 0 0 false 0 0 0 0 0 false 0 0 xInit
  let zeroC := if incZero then po.zeroMed18 else 0
  zeroC + ceilDivN (ms.1 + ms.2) 2

def groupCentreFromProfsRounded (c : FiniteCellCert) (profs : List (RatQ × ProfOut))
    (fsiQ fq lq cutF : Nat) (incZero : Bool) : Bool × Int :=
  match profs with
  | [] => (false, 0)
  | [(_, po0)] =>
    (po0.ok, .ofNat (groupSharpFromProfRounded po0 fsiQ fq lq cutF incZero))
  | (_, po0) :: rest =>
    let s0 := groupSharpFromProfRounded po0 fsiQ fq lq cutF incZero
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let tickQ : RatQ := (⟨(LOG2_LO22 / 10000 : Nat), SW18_NAT⟩ : RatQ).div bQ
    let tickLo := tickQ.to18Lo
    let rec checkRest (l : List (RatQ × ProfOut)) (okA : Bool) (diffSum : Nat) : Bool × Nat :=
      match l with
      | [] => (okA, diffSum)
      | (ni, poi) :: rs =>
        let si := mulHiN ni.to18Hi.toNat (groupSharpFromProfRounded poi fsiQ fq lq cutF incZero)
        let ok' := okA && poi.ok && decide (si ≤ s0)
        checkRest rs ok' (diffSum + (s0 - si))
    let r := checkRest rest po0.ok 0
    let okFinal := r.1 && bleInt 0 tickLo
    (okFinal, .ofNat (s0 - mulLoN tickLo.toNat r.2))

def checkGroupF1Rounded (k fsiQ : Nat) (c : FiniteCellCert) (profs : List (RatQ × ProfOut))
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
    let (okC, ctr18) := groupCentreFromProfsRounded c profs fsiQ fq lq cutF incZ
    let sm18 := groupSmoothedMass18WithF1 k c g ctr18
    okC && SwSci18.le18ScaleHi sm18 g.smoothedMassHi

/-- Full `f1`-inclusive smoothed-mass check for cell `c` using prebuilt `rt`. -/
def checkCellF1RoundedFull (inv128 : Nat → Int) (rt : RTable) (k fsiQ : Nat) (c : FiniteCellCert) : Bool :=
  if !checkCellGuardsF1 k c || fsiQ % c.stepInv != 0 || rt.fsiR % c.stepInv != 0 then false
  else
    let profs := evalCellProfs inv128 rt c fsiQ
    c.switchGroups.all (checkGroupF1Rounded k fsiQ c profs)

/-- Bounds used to initialise the forward row cursor and bound Abel endpoints. -/
def profileYBounds (c : FiniteCellCert) (fsiR kStart kEnd : Nat) : Prop :=
  kStart - 1 ≤ c.yBin * fsiR / c.stepInv ∧ c.yBin * fsiR / c.stepInv ≤ kEnd ∧
    c.yBin ≤ 10000 * c.stepInv

instance (c : FiniteCellCert) (fsiR kStart kEnd : Nat) :
    Decidable (profileYBounds c fsiR kStart kEnd) := by
  unfold profileYBounds
  infer_instance

/-- Unified per-cell verified predicate for `groupSmoothedMass18WithF1` + all 3 guards. -/
def CellSmoothedF1RoundedValid (inv128 : Nat → Int) (k : Nat) (c : FiniteCellCert) : Prop :=
  checkCellGuardsF1 k c = true ∧
  ∃ fsiQ fsiR kStart kEnd : Nat,
    0 < fsiQ ∧ 0 < fsiR ∧ fsiQ ∣ 128 ∧ fsiR ∣ 128 ∧
    c.stepInv ∣ fsiQ ∧ c.stepInv ∣ fsiR ∧
    8 * fsiR + 1 ≤ kStart ∧ kStart ≤ 5000 * fsiR + 1 ∧
    kStart ≤ kEnd ∧ kEnd ≤ 10000 * fsiR ∧
    profileYBounds c fsiR kStart kEnd ∧
    checkCellF1RoundedFull inv128 (buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)) k fsiQ c = true

/-- Slice verifier for `checkCellF1RoundedFull`. -/
def checkCellF1RoundedSlice (inv128 : Nat → Int) (k fsiQ fsiR : Nat) (cs : List FiniteCellCert) : Bool :=
  let (minY, maxR) := cs.foldl (fun (my, mr) c =>
    let yr := (c.yBin * fsiR) / c.stepInv
    let kr := ((c.bNum * c.stepInv - c.zBin * c.bDen + c.stepInv) * fsiR) / (2 * c.bDen * c.stepInv) + 8
    (min my yr, max mr kr)) (1000000000, 0)
  let kStart := max 2 (minY - 2)
  let kEnd := maxR + 4
  if ¬(8 * fsiR + 1 ≤ kStart ∧ kStart ≤ 5000 * fsiR + 1 ∧
      kStart ≤ kEnd ∧ kEnd ≤ 10000 * fsiR) then false
  else
    let hasQ := cs.any (fun c => c.mode == .quad)
    let hasL := cs.any (fun c => c.mode == .linear)
    let rtQ := if hasQ then buildRTable inv128 fsiR kStart kEnd false else buildRTable inv128 1 2 2 false
    let rtL := if hasL then buildRTable inv128 fsiR kStart kEnd true  else buildRTable inv128 1 2 2 true
    cs.all (fun c =>
      let rt := if c.mode == .linear then rtL else rtQ
      decide (profileYBounds c fsiR kStart kEnd) && checkCellF1RoundedFull inv128 rt k fsiQ c)

theorem checkCellF1RoundedSlice_mem_valid {inv128 : Nat → Int} {k fsiQ fsiR : Nat}
    {cs : List FiniteCellCert}
    (hq : 0 < fsiQ) (hr : 0 < fsiR) (hq128 : fsiQ ∣ 128) (hr128 : fsiR ∣ 128)
    (h : checkCellF1RoundedSlice inv128 k fsiQ fsiR cs = true) :
    ∀ c ∈ cs, CellSmoothedF1RoundedValid inv128 k c := by
  unfold checkCellF1RoundedSlice at h
  dsimp only at h
  let p := cs.foldl (fun (my, mr) c =>
    let yr := (c.yBin * fsiR) / c.stepInv
    let kr := ((c.bNum * c.stepInv - c.zBin * c.bDen + c.stepInv) * fsiR) / (2 * c.bDen * c.stepInv) + 8
    (min my yr, max mr kr)) (1000000000, 0)
  have hk : 8 * fsiR + 1 ≤ max 2 (p.1 - 2) ∧ max 2 (p.1 - 2) ≤ 5000 * fsiR + 1 ∧
      max 2 (p.1 - 2) ≤ p.2 + 4 ∧ p.2 + 4 ≤ 10000 * fsiR := by
    by_cases hBounds : 8 * fsiR + 1 ≤ max 2 (p.1 - 2) ∧ max 2 (p.1 - 2) ≤ 5000 * fsiR + 1 ∧
        max 2 (p.1 - 2) ≤ p.2 + 4 ∧ p.2 + 4 ≤ 10000 * fsiR
    · exact hBounds
    · simp only [p] at hBounds
      simp only [hBounds, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] at h
  have hall : cs.all (fun c =>
      let rt := if c.mode == .linear then
        (if cs.any (fun c => c.mode == .linear) = true then buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) true else buildRTable inv128 1 2 2 true)
      else
        (if cs.any (fun c => c.mode == .quad) = true then buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) false else buildRTable inv128 1 2 2 false)
      decide (profileYBounds c fsiR (max 2 (p.1 - 2)) (p.2 + 4)) && checkCellF1RoundedFull inv128 rt k fsiQ c) = true := by
    have hh := hk
    simp only [p] at hh
    simpa only [p, hh, true_and, not_true_eq_false, ↓reduceIte] using h
  intro c hc
  obtain ⟨hY, hfull0⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hall c hc)
  have hfull : checkCellF1RoundedFull inv128 (buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) (c.mode == .linear)) k fsiQ c = true := by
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
      simp [checkCellF1RoundedFull, hgf] at hfull
  have hdivQ : c.stepInv ∣ fsiQ := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases hmod : fsiQ % c.stepInv = 0
    · exact hmod
    · have h1 : (fsiQ % c.stepInv != 0) = true := by simp [bne, hmod]
      simp [checkCellF1RoundedFull, h1] at hfull
  have hdivR : c.stepInv ∣ fsiR := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases hmod : fsiR % c.stepInv = 0
    · exact hmod
    · have hrf : (buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) (c.mode == .linear)).fsiR = fsiR := rfl
      have h1 : ((buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) (c.mode == .linear)).fsiR % c.stepInv != 0) = true := by
        simp [hrf, bne, hmod]
      simp [checkCellF1RoundedFull, h1] at hfull
  exact ⟨hGuards, fsiQ, fsiR, max 2 (p.1 - 2), p.2 + 4, hq, hr, hq128, hr128, hdivQ, hdivR, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, of_decide_eq_true hY, hfull⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
