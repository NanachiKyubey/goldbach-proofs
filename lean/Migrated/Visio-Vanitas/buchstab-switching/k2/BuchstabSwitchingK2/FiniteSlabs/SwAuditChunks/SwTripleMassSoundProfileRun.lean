import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileZero
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

structure ProfileRunConfig where
  inv128 : Nat → Int
  rt : RTable
  fsiQ : Nat
  zf : Nat
  yf : Nat
  yfR : Nat
  aQ : RatQ
  bQ : RatQ
  isLin : Bool
  fsiR : Nat
  blkSize : Nat
  invBHi : Nat
  invBLo : Nat
  Ai : QuadCoeff4Nat
  cs : Poly7Iv
  ce18 : Nat
  ceUmin18 : Nat
  c2E2Umin18 : Nat
  expAtUmin18 : Nat
  h4fLo : Nat
  h4fHi : Nat
  norm18 : Nat
  pK0Init : List RRow
  rowYfR : RRow
  k19R : Nat
  k19Q : Nat
  t1_yf : Nat
  tail_yf : Nat
  sExp1Hi : Nat
  sRem2Lo : Nat
  sRem2Hi : Nat
  sRem3Hi : Nat
  xs0Lo : Int
  xs0Hi : Int
  stepXsLo : Int
  stepXsHi : Int
  aDenF : Nat
  bDenF : Nat
  bNumF : Int
  aNumF : Int

structure ProfileRunState where
  pMax : List RRow
  pSp : List RRow
  pBlk1 : List RRow
  pBlk0 : List RRow
  pK0 : List RRow
  exp1 : ℕ
  blkSt : RemBlkExp

structure ProfileRunActive where
  next : ProfileRunState
  valNoM : ℕ
  amt : ℕ
  inBounds : Bool

def ProfileRunState.skip (cfg : ProfileRunConfig) (s : ProfileRunState) :=
  {s with exp1 := if cfg.isLin then 0 else mulHiN s.exp1 cfg.sExp1Hi}

def profileRunBSub (cfg : ProfileRunConfig) (j : ℕ) : ℤ :=
  cfg.bNumF - ((j-1)*cfg.bQ.den : ℕ)

def profileRunActiveStep (cfg : ProfileRunConfig) (s : ProfileRunState) (j : ℕ) : ProfileRunActive :=
  let bSubQNum := profileRunBSub cfg j
  let k0 :=
    if j ≤ cfg.yf then cfg.yfR + 1
    else max (cfg.yfR + 1) ((j * cfg.fsiR) / cfg.fsiQ + 1)
  let kmax := (bSubQNum.toNat * cfg.fsiR - 1) / (2 * cfg.bDenF) + 1
  let inBounds := (k0 > kmax) || (cfg.rt.kStart ≤ k0 && kmax ≤ cfg.rt.kEnd)
  let pK0' := if j ≤ cfg.yf then cfg.pK0Init else seekFwd (k0 - 1) s.pK0
  let row0 := if j ≤ cfg.yf then cfg.rowYfR else headRow pK0'
  let pMax' := if k0 ≤ kmax then seekRev kmax s.pMax else s.pMax
  let rowMax := headRow pMax'
  let (_, mQHi) := gridBinMassBoundsN cfg.inv128 cfg.fsiQ j
  let diagS : Nat :=
    if j > cfg.yf && 3 * (j - 1) * cfg.bQ.den < cfg.bQ.num.toNat * cfg.fsiQ then
      let ql : RatQ := ⟨(j - 1 : Int), cfg.fsiQ⟩
      let qh : RatQ := ⟨(j : Int), cfg.fsiQ⟩
      let aSub := cfg.aQ.sub (qh.mul (RatQ.ofNat 2))
      let uLoD := if RatQ.le ql aSub then aSub else ql
      let uHiD := cfg.bQ.sub (ql.mul (RatQ.ofNat 2))
      let keptD := keptBoundNat18 cfg.Ai cfg.isLin cfg.expAtUmin18 uLoD.to18Lo.toNat
      let remD :=
        if cfg.isLin then
          let diff := uHiD.sub ql
          if diff.isNonneg then mulLoN (primeMomentFloor18 ql).toNat (expNegLo18 (2 * diff.num.toNat) diff.den).toNat
          else 0
        else (betaPrefixLower18 ql uLoD uHiD cfg.bQ 4).toNat
      let diffD := keptD - remD
      let qDiagBound := if j ≤ cfg.k19Q then mQHi else (harmonicsHi18 ql qh).toNat
      ceilDivN (qDiagBound * diffD) (2 * S18N)
    else 0
  let (pSp', pBlk1', pBlk0', blkSt', offS) : List RRow × List RRow × List RRow × RemBlkExp × Nat :=
    if k0 ≤ kmax then
      let aSubNum : Int := cfg.aNumF - (j * cfg.aQ.den : Nat)
      let ksplit :=
        match aSubNum with
        | .negSucc _ => k0
        | .ofNat aN =>
          if aN == 0 then k0
          else
            let rhs := ceilDivN (aN * cfg.fsiR) cfg.aDenF
            let ks := (rhs + 2) / 2
            max k0 (min (kmax + 1) ks)
      let pSp1 := seekRev (ksplit - 1) s.pSp
      let rowSp := headRow pSp1
      let kept1 : Nat :=
        if ksplit ≤ kmax then
          if cfg.isLin then rowMax.pk0 - rowSp.pk0
          else
            let d0 := rowMax.pk0 - rowSp.pk0
            let d1P := rowMax.pk1Pos - rowSp.pk1Pos
            let d1N := rowMax.pk1Neg - rowSp.pk1Neg
            if d1N ≤ d1P then d0 + mulHiN (d1P - d1N) cfg.invBHi
            else d0 - mulLoN (d1N - d1P) cfg.invBLo
        else 0
      let kept2 : Nat :=
        if k0 < ksplit then
          let dj : Int := .ofNat (j - cfg.zf - 1)
          let xsIv : IntIv := ⟨cfg.xs0Lo - dj * cfg.stepXsHi, cfg.xs0Hi - dj * cfg.stepXsLo⟩
          let polySum := evalPoly7Diff cfg.cs xsIv rowSp.pmH row0.pmH rowSp.pmL row0.pmL
          let dPm0 := rowSp.pmH.p0 - row0.pmH.p0
          if cfg.isLin then
            (polySum + .ofNat (mulHiN cfg.expAtUmin18 dPm0)).toNat
          else
            let sE0 := rowSp.pe0 - row0.pe0
            let sE1 := rowSp.pe1 - row0.pe1
            let tE1Co := mulHiN cfg.ceUmin18 dPm0
            let tE1 :=
              match aSubNum with
              | .negSucc _ => 0
              | .ofNat aN =>
                let aSubHi18 := ceilDivN (aN * S18N) cfg.aDenF
                let prod1 := mulHiN aSubHi18 sE0
                let tE1Ex := if sE1 < prod1 then mulHiN (mulHiN cfg.ce18 s.exp1) (prod1 - sE1) else 0
                min tE1Ex tE1Co
            let tE2 := mulHiN cfg.c2E2Umin18 dPm0
            (polySum + .ofNat (tE1 + tE2)).toNat
        else 0
      let bMax := (kmax - 1) / cfg.blkSize
      let blkSt1 := stepRemBlkExpNat cfg.isLin s.blkSt bMax bSubQNum cfg.bDenF cfg.sRem2Lo cfg.sRem2Hi cfg.sRem3Hi
      let blk1End := bMax * cfg.blkSize
      let pBlk1_1 := seekRev blk1End s.pBlk1
      let rowBlk1 := headRow pBlk1_1
      let loB1 := max k0 (blk1End + 1)
      let rLoPrev1 := if k0 > blk1End + 1 then row0 else rowBlk1
      let rem1 := evalBlockRemFromExp cfg.isLin bMax cfg.blkSize cfg.rt.kStart loB1 kmax rLoPrev1 rowMax blkSt1.e2Lo1 blkSt1.e3Hi1 cfg.h4fLo cfg.h4fHi
      let (pBlk0_1, rem0) :=
        if bMax > 0 && k0 ≤ blk1End then
          let blk0Start := (bMax - 1) * cfg.blkSize
          let pB0 := seekRev blk0Start s.pBlk0
          let rowBlk0 := headRow pB0
          let loB0 := max k0 (blk0Start + 1)
          let rLoPrev0 := if k0 > blk0Start + 1 then row0 else rowBlk0
          (pB0, evalBlockRemFromExp cfg.isLin (bMax - 1) cfg.blkSize cfg.rt.kStart loB0 blk1End rLoPrev0 rowBlk1 blkSt1.e2Lo0 blkSt1.e3Hi0 cfg.h4fLo cfg.h4fHi)
        else (s.pBlk0, 0)
      let remTot := rem1 + rem0
      let kA0 := max k0 (cfg.k19R + 1)
      let abelErrR : Nat :=
        if kA0 ≤ kmax then
          let rA1Lo18 := (kmax * S18N) / cfg.fsiR
          let dlt :=
            if j ≤ cfg.yf then abelDeltaFromPre18 cfg.t1_yf cfg.tail_yf rA1Lo18 rowMax.eHalfKLo
            else abelDeltaHi18 ⟨(kA0 - 1 : Int), cfg.fsiR⟩ ⟨(kmax : Int), cfg.fsiR⟩
          let aSubLo18 : Nat :=
            match aSubNum with | .ofNat aN => (aN * S18N) / cfg.aDenF | .negSucc _ => 0
          let (facTV, uPeakLo18) :=
            if ksplit ≤ kA0 then (1, ((kA0 - 1) * S18N) / cfg.fsiR)
            else if ksplit > kmax then (2, aSubLo18 - ceilDivN (kmax * S18N) cfg.fsiR)
            else
              let rSLo18 := ((ksplit - 1) * S18N) / cfg.fsiR
              let rSHi18 := ceilDivN ((ksplit - 1) * S18N) cfg.fsiR
              (2, min rSLo18 (aSubLo18 - rSHi18))
          let vPeak := keptBoundNat18 cfg.Ai cfg.isLin cfg.expAtUmin18 uPeakLo18
          let remErr :=
            if cfg.isLin then
              let f1 := rowMax.p1LoAt
              let f0 := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then
                  mulHiN blkSt1.e2HiB0 rowBlk1.p1LoAt
                else 0
              mulHiN (f1 + f0) dlt
            else
              let gMaxOf (rw : RRow) : Nat :=
                if 3 * rw.p2HiAt ≤ 2 * rw.p1LoAt then rw.p1LoAt - rw.p2HiAt
                else rw.p1LoAt
              let g1Max := gMaxOf rowMax
              let g0Max := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then
                  mulHiN blkSt1.e2HiB0 (gMaxOf rowBlk1)
                else 0
              mulHiN (mulHiN cfg.h4fHi (g1Max + g0Max)) dlt
          mulHiN (facTV * vPeak) dlt + remErr
        else 0
      let netPos := (kept1 + kept2) - remTot
      (pSp1, pBlk1_1, pBlk0_1, blkSt1, netPos + abelErrR)
    else (s.pSp, s.pBlk1, s.pBlk0, s.blkSt, 0)
  let sJ := diagS + offS
  let valNoM := mulHiN cfg.norm18 sJ
  let amt := mulHiN mQHi valNoM
  ⟨⟨pMax',pSp',pBlk1',pBlk0',pK0',
      if cfg.isLin then 0 else mulHiN s.exp1 cfg.sExp1Hi,blkSt'⟩,valNoM,amt,inBounds⟩

def ProfileRunConfig.run (cfg : ProfileRunConfig) (remSteps j : ℕ) (s : ProfileRunState)
    (z : GroupBinTrack) (revOut : List QBinOut) (ok : Bool) :=
  evalProfileFast.loopJ cfg.inv128 cfg.rt cfg.fsiQ cfg.zf cfg.yf cfg.yfR cfg.aQ cfg.bQ cfg.isLin cfg.fsiR cfg.blkSize cfg.invBHi cfg.invBLo cfg.Ai cfg.cs cfg.ce18 cfg.ceUmin18 cfg.c2E2Umin18 cfg.expAtUmin18 cfg.h4fLo cfg.h4fHi cfg.norm18 cfg.pK0Init cfg.rowYfR cfg.k19R cfg.k19Q cfg.t1_yf cfg.tail_yf cfg.sExp1Hi cfg.sRem2Lo cfg.sRem2Hi cfg.sRem3Hi cfg.xs0Lo cfg.xs0Hi cfg.stepXsLo cfg.stepXsHi cfg.aDenF cfg.bDenF cfg.bNumF cfg.aNumF
    remSteps j s.pMax s.pSp s.pBlk1 s.pBlk0 s.pK0 s.exp1 s.blkSt
    z.main z.prev z.tv z.active z.first z.last revOut ok

def ProfileRunMedValid (fsi : ℕ) (mass : ℕ → ℝ) (xs : List QBinOut) : Prop :=
  ∀ b ∈ xs, mass b.j ≤ binPrimeMass fsi b.j * ((b.valNoM:ℝ)/(S18N:ℝ))

structure ProfileRunTransitions (cfg : ProfileRunConfig) (last : ℕ)
    (Frame : ℕ → ProfileRunState → Prop) (mass : ℕ → ℝ) : Prop where
  skip : ∀ j s, cfg.zf+1 ≤ j → j ≤ last → Frame j s → profileRunBSub cfg j ≤ 0 →
    j ≤ cfg.yf ∧ Frame (j+1) (s.skip cfg) ∧ mass j ≤ 0
  active : ∀ j s, cfg.zf+1 ≤ j → j ≤ last → Frame j s → 0 < profileRunBSub cfg j →
    let u := profileRunActiveStep cfg s j
    u.inBounds = true → Frame (j+1) u.next ∧
      mass j ≤ binPrimeMass cfg.fsiQ j * ((u.valNoM:ℝ)/(S18N:ℝ))


private theorem profileRun_succ (cfg : ProfileRunConfig) (n j : ℕ) (s : ProfileRunState)
    (z : GroupBinTrack) (rev : List QBinOut) (ok : Bool) :
    cfg.run (n+1) j s z rev ok =
    if bleInt (profileRunBSub cfg j) 0 then
      cfg.run n (j+1) (s.skip cfg) z (if j ≤ cfg.yf then ⟨j,0,0⟩::rev else rev) ok
    else
      let u := profileRunActiveStep cfg s j
      if j ≤ cfg.yf then
        cfg.run n (j+1) u.next z (⟨j,u.valNoM,u.amt⟩::rev) (ok && u.inBounds)
      else
        let z' := if j > cfg.k19Q then
          if !z.active then ⟨z.main+u.amt,u.valNoM,0,true,j,j⟩
          else ⟨z.main+u.amt,u.valNoM,z.tv+absDiffN z.prev u.valNoM,true,z.first,j⟩
          else {z with main := z.main+u.amt}
        cfg.run n (j+1) u.next z' rev (ok && u.inBounds) := by
  unfold ProfileRunConfig.run
  rw [evalProfileFast.loopJ.eq_def]
  apply congrArg₂ (ite (bleInt (profileRunBSub cfg j) 0 = true))
  · rfl
  apply congrArg₂ (ite (j ≤ cfg.yf))
  · rfl
  by_cases high : j > cfg.k19Q
  · cases ha : z.active <;> simp (config := {maxSteps := 500000}) only [high,Bool.not_false,
      Bool.not_true,Bool.false_eq_true,↓reduceIte] <;> rfl
  · simp (config := {maxSteps := 500000}) only [high,↓reduceIte]; rfl

theorem profileActiveStep_amt (cfg : ProfileRunConfig) (s : ProfileRunState) (j : ℕ) :
    let u := profileRunActiveStep cfg s j
    u.amt = mulHiN (gridBinMassBoundsN cfg.inv128 cfg.fsiQ j).2 u.valNoM := by rfl

private theorem profileRun_ok {cfg : ProfileRunConfig} {n j : ℕ} {s : ProfileRunState}
    {z : GroupBinTrack} {rev : List QBinOut} {ok : Bool} (h : (cfg.run n j s z rev ok).ok = true) :
    ok = true := profileLoop_ok_acc cfg.inv128 cfg.rt cfg.fsiQ cfg.zf cfg.yf cfg.yfR cfg.aQ cfg.bQ cfg.isLin cfg.fsiR cfg.blkSize cfg.invBHi cfg.invBLo cfg.Ai cfg.cs cfg.ce18 cfg.ceUmin18 cfg.c2E2Umin18 cfg.expAtUmin18 cfg.h4fLo cfg.h4fHi cfg.norm18 cfg.pK0Init cfg.rowYfR cfg.k19R cfg.k19Q cfg.t1_yf cfg.tail_yf cfg.sExp1Hi cfg.sRem2Lo cfg.sRem2Hi cfg.sRem3Hi cfg.xs0Lo cfg.xs0Hi cfg.stepXsLo cfg.stepXsHi cfg.aDenF cfg.bDenF cfg.bNumF cfg.aNumF n j s.pMax s.pSp s.pBlk1 s.pBlk0 s.pK0 s.exp1 s.blkSt z.main z.prev z.tv z.active z.first z.last rev ok h

theorem profileRun_sound (cfg : ProfileRunConfig) {Frame : ℕ → ProfileRunState → Prop} {mass : ℕ → ℝ}
    (hGRH : CitedPremises.UpstreamGRHPremise) {last : ℕ}
    (transitions : ProfileRunTransitions cfg last Frame mass)
    (hf : 0 < cfg.fsiQ) (hdiv : cfg.fsiQ ∣ 128) (h4 : 4*cfg.fsiQ ≤ cfg.zf)
    (hInv : cfg.inv128 = inv128Val) (h19 : cfg.k19Q = 19*cfg.fsiQ)
    (hyLast : cfg.yf ≤ last) (hsmall : 16*last ≤ (2*cfg.fsiQ)*2^64)
    (n j : ℕ) (s : ProfileRunState) (z : GroupBinTrack) (rev : List QBinOut) (ok : Bool)
    (hstart : cfg.zf+1 ≤ j) (hend : j+n = last+1)
    (frame : Frame j s) (med : ProfileRunMedValid cfg.fsiQ mass rev)
    (zero : ProfileZeroValid z cfg.fsiQ (cfg.yf+1) (max (cfg.yf+1) j) mass)
    (hok : (cfg.run n j s z rev ok).ok = true) :
    ProfileRunMedValid cfg.fsiQ mass (cfg.run n j s z rev ok).oneMed ∧
    ∑ i ∈ Finset.Ico (cfg.yf+1) (last+1), mass i ≤ ((cfg.run n j s z rev ok).zeroMed18:ℝ)/S18N := by
  induction n generalizing j s z rev ok with
  | zero =>
    have he : j = last+1 := by omega
    have hz : max (cfg.yf+1) j = last+1 := by omega
    rw [hz] at zero
    constructor
    · intro b hb; exact med b (List.mem_reverse.mp hb)
    · exact zero.total_sound hGRH hf (by omega) (by simpa using hsmall)
  | succ n ih =>
    have hjs : j ≤ last := by omega
    have hnext : j+1+n = last+1 := by omega
    have hstart' : cfg.zf+1 ≤ j+1 := by omega
    rw [profileRun_succ] at hok ⊢
    by_cases hskip : bleInt (profileRunBSub cfg j) 0 = true
    · rw [ite_eq_left hskip] at hok ⊢
      have hnon : profileRunBSub cfg j ≤ 0 := bleInt_iff.mp hskip
      obtain ⟨hy,hf',hm⟩ := transitions.skip j s hstart hjs frame hnon
      rw [ite_eq_left hy] at hok ⊢
      apply ih (j+1) (s.skip cfg) z _ ok hstart' hnext hf' _ _ hok
      · intro b hb
        rcases List.mem_cons.mp hb with hb | hb
        · subst b; simpa only [Nat.cast_zero,zero_div,mul_zero] using hm
        · exact med b hb
      · simpa only [max_eq_left (by omega : j+1 ≤ cfg.yf+1)] using
          (show ProfileZeroValid z cfg.fsiQ (cfg.yf+1) (cfg.yf+1) mass by simpa only [max_eq_left (by omega : j ≤ cfg.yf+1)] using zero)
    · rw [ite_eq_right hskip] at hok ⊢
      set u := profileRunActiveStep cfg s j
      have hpos : 0 < profileRunBSub cfg j := by
        by_contra! h
        exact hskip (bleInt_iff.mpr h)
      by_cases hy : j ≤ cfg.yf
      · rw [ite_eq_left hy] at hok ⊢
        have hbo := (Bool.and_eq_true _ _).mp (profileRun_ok hok)
        obtain ⟨hf',hm⟩ := transitions.active j s hstart hjs frame hpos hbo.2
        apply ih _ _ _ _ _ hstart' hnext hf' _ _ hok
        · intro b hb
          rcases List.mem_cons.mp hb with hb | hb
          · subst b; exact hm
          · exact med b hb
        · simpa only [max_eq_left (by omega : j+1 ≤ cfg.yf+1)] using
            (show ProfileZeroValid z cfg.fsiQ (cfg.yf+1) (cfg.yf+1) mass by simpa only [max_eq_left (by omega : j ≤ cfg.yf+1)] using zero)
      · rw [ite_eq_right hy] at hok ⊢
        have hbo := (Bool.and_eq_true _ _).mp (profileRun_ok hok)
        obtain ⟨hf',hm⟩ := transitions.active j s hstart hjs frame hpos hbo.2
        apply ih _ _ _ _ _ hstart' hnext hf' med _ hok
        rw [max_eq_right (by omega : cfg.yf+1 ≤ j)] at zero
        rw [max_eq_right (by omega : cfg.yf+1 ≤ j+1)]
        have hamt : u.amt = mulHiN (gridBinMassBoundsN inv128Val cfg.fsiQ j).2 u.valNoM := by
          have h := profileActiveStep_amt cfg s j; dsimp only at h; rwa [hInv] at h
        have ⟨hl,hh⟩ := profileAmount_bounds hf hdiv (⟨j,u.valNoM,u.amt⟩ : QBinOut) (by dsimp; omega) hamt
        have hz := zero.push (wj:=u.valNoM) (aj:=u.amt) (by omega) (fun h => hm.trans (hl h))
          (fun h => ⟨hm,hh h⟩)
        rw [h19]
        by_cases h : 19*cfg.fsiQ < j <;> cases hact : z.active <;>
          simpa only [GroupBinTrack.push,h,hact,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] using hz

theorem profileRun_initial_sound (cfg : ProfileRunConfig) {Frame : ℕ → ProfileRunState → Prop}
    {mass : ℕ → ℝ} (hGRH : CitedPremises.UpstreamGRHPremise) {last : ℕ}
    (transitions : ProfileRunTransitions cfg last Frame mass)
    (hf : 0 < cfg.fsiQ) (hdiv : cfg.fsiQ ∣ 128) (h4 : 4*cfg.fsiQ ≤ cfg.zf)
    (hInv : cfg.inv128 = inv128Val) (h19 : cfg.k19Q = 19*cfg.fsiQ)
    (hzy : cfg.zf ≤ cfg.yf) (hyLast : cfg.yf ≤ last) (hsmall : 16*last ≤ (2*cfg.fsiQ)*2^64)
    (s : ProfileRunState) (frame : Frame (cfg.zf+1) s) :
    let out := cfg.run (if last < cfg.zf+1 then 0 else last-cfg.zf) (cfg.zf+1) s .empty [] true
    out.ok = true → ProfileRunMedValid cfg.fsiQ mass out.oneMed ∧
    ∑ i ∈ Finset.Ico (cfg.yf+1) (last+1), mass i ≤ (out.zeroMed18:ℝ)/S18N := by
  intro out hok
  apply profileRun_sound cfg hGRH transitions hf hdiv h4 hInv h19 hyLast hsmall
    _ _ s .empty [] true le_rfl _ frame _ _ hok
  · split <;> omega
  · intro b hb; exact (List.not_mem_nil hb).elim
  · rw [max_eq_left (by omega : cfg.zf+1 ≤ cfg.yf+1)]
    exact profileZeroValid_empty _ _ _

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
