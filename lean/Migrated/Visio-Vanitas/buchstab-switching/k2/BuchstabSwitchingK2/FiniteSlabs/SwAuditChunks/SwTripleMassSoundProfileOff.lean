import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileCursor
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators
def profileOffValue (isLin : Bool) (fsiR kStart zf yf j k0 kmax ksplit blkSize aDenF : Nat) (aSubNum : Int)
    (invBHi invBLo ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 : Nat)
    (xs0Lo xs0Hi stepXsLo stepXsHi : Int) (Ai : QuadCoeff4Nat) (cs : Poly7Iv) (blkSt1 : RemBlkExp)
    (row0 rowMax : RRow) (rowSp rowBlk1 rowBlk0 : RRow) : Nat :=
  let kept1 : ℕ :=
    if ksplit ≤ kmax then
      if isLin then rowMax.pk0 - rowSp.pk0
      else
        let d0 := rowMax.pk0 - rowSp.pk0
        let d1P := rowMax.pk1Pos - rowSp.pk1Pos
        let d1N := rowMax.pk1Neg - rowSp.pk1Neg
        if d1N ≤ d1P then d0 + mulHiN (d1P - d1N) invBHi
        else d0 - mulLoN (d1N - d1P) invBLo
    else 0
  let kept2 : ℕ :=
    if k0 < ksplit then
      let dj : ℤ := .ofNat (j - zf - 1)
      let xsIv : IntIv := ⟨xs0Lo - dj * stepXsHi, xs0Hi - dj * stepXsLo⟩
      let polySum := evalPoly7Diff cs xsIv rowSp.pmH row0.pmH rowSp.pmL row0.pmL
      let dPm0 := rowSp.pmH.p0 - row0.pmH.p0
      if isLin then (polySum + .ofNat (mulHiN expAtUmin18 dPm0)).toNat
      else
        let sE0 := rowSp.pe0 - row0.pe0
        let sE1 := rowSp.pe1 - row0.pe1
        let tE1Co := mulHiN ceUmin18 dPm0
        let tE1 := match aSubNum with
          | .negSucc _ => 0
          | .ofNat aN =>
            let aSubHi18 := ceilDivN (aN * S18N) aDenF
            let prod1 := mulHiN aSubHi18 sE0
            let tE1Ex := if sE1 < prod1 then mulHiN (mulHiN ce18 exp1) (prod1 - sE1) else 0
            min tE1Ex tE1Co
        let tE2 := mulHiN c2E2Umin18 dPm0
        (polySum + .ofNat (tE1 + tE2)).toNat
    else 0
  let bMax := (kmax - 1) / blkSize
  let blk1End := bMax * blkSize
  let loB1 := max k0 (blk1End + 1)
  let rLoPrev1 := if k0 > blk1End + 1 then row0 else rowBlk1
  let rem1 := evalBlockRemFromExp isLin bMax blkSize kStart loB1 kmax rLoPrev1 rowMax blkSt1.e2Lo1 blkSt1.e3Hi1 h4fLo h4fHi
  let rem0 :=
    if bMax > 0 && k0 ≤ blk1End then
      let blk0Start := (bMax - 1) * blkSize
      let loB0 := max k0 (blk0Start + 1)
      let rLoPrev0 := if k0 > blk0Start + 1 then row0 else rowBlk0
      evalBlockRemFromExp isLin (bMax - 1) blkSize kStart loB0 blk1End rLoPrev0 rowBlk1 blkSt1.e2Lo0 blkSt1.e3Hi0 h4fLo h4fHi
    else 0
  let remTot := rem1 + rem0
  let kA0 := max k0 (19 * fsiR + 1)
  let abelErrR : ℕ :=
    if kA0 ≤ kmax then
      let rA1Lo18 := (kmax * S18N) / fsiR
      let dlt :=
        if j ≤ yf then abelDeltaFromPre18 t1_yf tail_yf rA1Lo18 rowMax.eHalfKLo
        else abelDeltaHi18 ⟨(kA0 - 1 : ℤ), fsiR⟩ ⟨(kmax : ℤ), fsiR⟩
      let aSubLo18 : ℕ := match aSubNum with | .ofNat aN => (aN * S18N) / aDenF | .negSucc _ => 0
      let (facTV, uPeakLo18) :=
        if ksplit ≤ kA0 then (1, ((kA0 - 1) * S18N) / fsiR)
        else if ksplit > kmax then (2, aSubLo18 - ceilDivN (kmax * S18N) fsiR)
        else
          let rSLo18 := ((ksplit - 1) * S18N) / fsiR
          let rSHi18 := ceilDivN ((ksplit - 1) * S18N) fsiR
          (2, min rSLo18 (aSubLo18 - rSHi18))
      let vPeak := keptBoundNat18 Ai isLin expAtUmin18 uPeakLo18
      let remErr :=
        if isLin then
          let f1 := rowMax.p1LoAt
          let f0 := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 rowBlk1.p1LoAt else 0
          mulHiN (f1 + f0) dlt
        else
          let gMaxOf (rw : RRow) : ℕ := if 3 * rw.p2HiAt ≤ 2 * rw.p1LoAt then rw.p1LoAt - rw.p2HiAt else rw.p1LoAt
          let g1Max := gMaxOf rowMax
          let g0Max := if bMax > 0 && k0 ≤ blk1End && kA0 ≤ blk1End then mulHiN blkSt1.e2HiB0 (gMaxOf rowBlk1) else 0
          mulHiN (mulHiN h4fHi (g1Max + g0Max)) dlt
      mulHiN (facTV * vPeak) dlt + remErr
    else 0
  let offS := ((kept1 + kept2) - remTot) + abelErrR
  offS

def profileOffRead (isLin : Bool) (fsiR kStart zf yf j k0 kmax ksplit blkSize aDenF : Nat) (aSubNum : Int)
    (invBHi invBLo ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 : Nat)
    (xs0Lo xs0Hi stepXsLo stepXsHi : Int) (Ai : QuadCoeff4Nat) (cs : Poly7Iv) (blkSt1 : RemBlkExp)
    (row0 rowMax : RRow) (pSp pBlk1 pBlk0 : List RRow) : List RRow × List RRow × List RRow × RemBlkExp × Nat :=
  let pSp1 := seekRev (ksplit - 1) pSp
  let rowSp := headRow pSp1
  let kept1 : Nat :=
    if ksplit ≤ kmax then
      if isLin then rowMax.pk0 - rowSp.pk0
      else
        let d0 := rowMax.pk0 - rowSp.pk0
        let d1P := rowMax.pk1Pos - rowSp.pk1Pos
        let d1N := rowMax.pk1Neg - rowSp.pk1Neg
        if d1N ≤ d1P then d0 + mulHiN (d1P - d1N) invBHi
        else d0 - mulLoN (d1N - d1P) invBLo
    else 0
  let kept2 : Nat :=
    if k0 < ksplit then
      let dj : Int := .ofNat (j - zf - 1)
      let xsIv : IntIv := ⟨xs0Lo - dj * stepXsHi, xs0Hi - dj * stepXsLo⟩
      let polySum := evalPoly7Diff cs xsIv rowSp.pmH row0.pmH rowSp.pmL row0.pmL
      let dPm0 := rowSp.pmH.p0 - row0.pmH.p0
      if isLin then
        (polySum + .ofNat (mulHiN expAtUmin18 dPm0)).toNat
      else
        let sE0 := rowSp.pe0 - row0.pe0
        let sE1 := rowSp.pe1 - row0.pe1
        let tE1Co := mulHiN ceUmin18 dPm0
        let tE1 :=
          match aSubNum with
          | .negSucc _ => 0
          | .ofNat aN =>
            let aSubHi18 := ceilDivN (aN * S18N) aDenF
            let prod1 := mulHiN aSubHi18 sE0
            let tE1Ex := if sE1 < prod1 then mulHiN (mulHiN ce18 exp1) (prod1 - sE1) else 0
            min tE1Ex tE1Co
        let tE2 := mulHiN c2E2Umin18 dPm0
        (polySum + .ofNat (tE1 + tE2)).toNat
    else 0
  let bMax := (kmax - 1) / blkSize
  let blk1End := bMax * blkSize
  let pBlk1_1 := seekRev blk1End pBlk1
  let rowBlk1 := headRow pBlk1_1
  let loB1 := max k0 (blk1End + 1)
  let rLoPrev1 := if k0 > blk1End + 1 then row0 else rowBlk1
  let rem1 := evalBlockRemFromExp isLin bMax blkSize kStart loB1 kmax rLoPrev1 rowMax blkSt1.e2Lo1 blkSt1.e3Hi1 h4fLo h4fHi
  let (pBlk0_1, rem0) :=
    if bMax > 0 && k0 ≤ blk1End then
      let blk0Start := (bMax - 1) * blkSize
      let pB0 := seekRev blk0Start pBlk0
      let rowBlk0 := headRow pB0
      let loB0 := max k0 (blk0Start + 1)
      let rLoPrev0 := if k0 > blk0Start + 1 then row0 else rowBlk0
      (pB0, evalBlockRemFromExp isLin (bMax - 1) blkSize kStart loB0 blk1End rLoPrev0 rowBlk1 blkSt1.e2Lo0 blkSt1.e3Hi0 h4fLo h4fHi)
    else (pBlk0, 0)
  let remTot := rem1 + rem0
  let kA0 := max k0 ((19 * fsiR) + 1)
  let abelErrR : Nat :=
    if kA0 ≤ kmax then
      let rA1Lo18 := (kmax * S18N) / fsiR
      let dlt :=
        if j ≤ yf then abelDeltaFromPre18 t1_yf tail_yf rA1Lo18 rowMax.eHalfKLo
        else abelDeltaHi18 ⟨(kA0 - 1 : Int), fsiR⟩ ⟨(kmax : Int), fsiR⟩
      let aSubLo18 : Nat :=
        match aSubNum with | .ofNat aN => (aN * S18N) / aDenF | .negSucc _ => 0
      let (facTV, uPeakLo18) :=
        if ksplit ≤ kA0 then (1, ((kA0 - 1) * S18N) / fsiR)
        else if ksplit > kmax then (2, aSubLo18 - ceilDivN (kmax * S18N) fsiR)
        else
          let rSLo18 := ((ksplit - 1) * S18N) / fsiR
          let rSHi18 := ceilDivN ((ksplit - 1) * S18N) fsiR
          (2, min rSLo18 (aSubLo18 - rSHi18))
      let vPeak := keptBoundNat18 Ai isLin expAtUmin18 uPeakLo18
      let remErr :=
        if isLin then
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
          mulHiN (mulHiN h4fHi (g1Max + g0Max)) dlt
      mulHiN (facTV * vPeak) dlt + remErr
    else 0
  let netPos := (kept1 + kept2) - remTot
  (pSp1, pBlk1_1, pBlk0_1, blkSt1, netPos + abelErrR)

theorem profileOffRead_eq (isLin : Bool) (fsiR kStart zf yf j k0 kmax ksplit blkSize aDenF : Nat) (aSubNum : Int)
    (invBHi invBLo ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 : Nat)
    (xs0Lo xs0Hi stepXsLo stepXsHi : Int) (Ai : QuadCoeff4Nat) (cs : Poly7Iv) (blkSt1 : RemBlkExp)
    (row0 rowMax : RRow) (pSp pBlk1 pBlk0 : List RRow) :
    let bs1 := profileBlockEnd kmax blkSize
    let bs0 := profilePrevEnd kmax blkSize
    let sp := seekRev (ksplit-1) pSp
    let b1 := seekRev bs1 pBlk1
    let b0 := if (kmax-1)/blkSize > 0 && k0 ≤ bs1 then seekRev bs0 pBlk0 else pBlk0
    profileOffRead isLin fsiR kStart zf yf j k0 kmax ksplit blkSize aDenF aSubNum invBHi invBLo ce18
        ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 xs0Lo xs0Hi stepXsLo stepXsHi
        Ai cs blkSt1 row0 rowMax pSp pBlk1 pBlk0 =
      (sp, b1, b0, blkSt1, profileOffValue isLin fsiR kStart zf yf j k0 kmax ksplit blkSize aDenF aSubNum invBHi invBLo ce18
        ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 xs0Lo xs0Hi stepXsLo stepXsHi
        Ai cs blkSt1 row0 rowMax (headRow sp) (headRow b1) (headRow (seekRev bs0 pBlk0))) := by
  intro bs1 bs0 sp b1 b0
  by_cases hc : (decide ((kmax-1)/blkSize > 0) && decide (k0 ≤ bs1)) = true
  · change (decide ((kmax-1)/blkSize > 0) && decide (k0 ≤ (kmax-1)/blkSize*blkSize)) = true at hc
    simp only [b0,b1,sp,bs0,bs1,profileBlockEnd,profilePrevEnd,profileOffRead,profileOffValue,
      hc,↓reduceIte]
  · have heq : (decide ((kmax-1)/blkSize > 0) && decide (k0 ≤ (kmax-1)/blkSize*blkSize)) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [b0,b1,sp,bs1,profileBlockEnd,profileOffRead,profileOffValue,
      heq,Bool.false_eq_true,↓reduceIte]

theorem profileOffValue_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {isLin : Bool} {fsiQ fsiR kStart rScaleNat kLim zf yf yfR j k0 kmax kSp : ℕ}
    {invBHi invBLo ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 : ℕ}
    {xs0Lo xs0Hi stepXsLo stepXsHi : ℤ}
    {Ai : QuadCoeff4Nat} {cs : Poly7Iv} {revRows : List RRow}
    {aQ bQ zQ yQ : RatQ} {blkSt1 : RemBlkExp}
    (hPre : ProfPrecompValid isLin fsiQ fsiR kStart rScaleNat zf yfR aQ bQ zQ yQ
      invBHi invBLo Ai cs ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf
      xs0Lo xs0Hi stepXsLo stepXsHi)
    (hSteps : RTableRowSteps fsiR kStart (fsiR * rScaleNat) isLin kLim revRows)
    (hQuadEnv : isLin = false → RTableQuadEnvSteps fsiR kStart kLim revRows)
    (hfsiQ : 0 < fsiQ) (hfsiR : 0 < fsiR) (hr128 : fsiR ∣ 128)
    (hkStart8 : 8 * fsiR + 1 ≤ kStart)
    (haW : aQ.WF) (hbW : bQ.WF) (hyW : yQ.WF)
    (hb1 : 1 ≤ bQ.val) (hbH4 : isLin = false → harmonicSum 4 ≤ bQ.val) (hb10k : bQ.val ≤ 10001)
    (hy8 : 8 ≤ yQ.val)
    (hzf : (zf : ℝ) / (fsiQ : ℝ) = zQ.val) (hyfR : (yfR : ℝ) / (fsiR : ℝ) = yQ.val)
    (hj_ge : zf + 1 ≤ j) (hj2 : 2 ≤ j)
    (hk0_eq : k0 = if j ≤ yf then yfR + 1 else max (yfR + 1) ((j * fsiR) / fsiQ + 1))
    (hk0_start : kStart ≤ k0) (hk0_max : k0 ≤ kmax) (hkmax_lim : kmax ≤ kLim)
    (hbSub_pos : (0 : ℤ) < bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ))
    (hkmax_eq : kmax = ((bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ)).toNat * fsiR - 1) / (2 * (bQ.den * fsiQ)) + 1)
    (hkSp_lo : kStart - 1 ≤ kSp)
    (hkSp_hi :
      let aSubNum : ℤ := aQ.num * (fsiQ : ℤ) - (j * aQ.den : ℕ)
      let ksplit := match aSubNum with
        | .negSucc _ => k0
        | .ofNat aN => if aN == 0 then k0 else max k0 (min (kmax + 1) ((ceilDivN (aN * fsiR) (aQ.den * fsiQ) + 2) / 2))
      kSp ≤ ksplit - 1 ∧ (k0 < ksplit → kSp = ksplit - 1))
    (hexp1 : isLin = false →
      Real.exp (-((aQ.val - (j : ℝ) / (fsiQ : ℝ)) - (kStart : ℝ) / (fsiR : ℝ)) / 2) ≤ (exp1 : ℝ) / (S18N : ℝ))
    (hblkSt1 : RemBlkExpValid isLin ((kmax - 1) / (2 * fsiR))
      (((bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ) : ℤ) : ℝ) / ((bQ.den * fsiQ : ℕ) : ℝ)) blkSt1)
    {M : ℝ} (hM_pos : 0 < M) (haM : aQ.val ≤ Real.log M) (hMb : Real.log M ≤ bQ.val)
    {perQR : ℕ → ℕ → ℝ} (hper_nn : ∀ q r, 0 ≤ perQR q r)
    (hper_le : ∀ q ∈ swBinPrimes fsiQ j, ∀ m ∈ Finset.Icc k0 kmax, ∀ r ∈ swBinPrimes fsiR m,
      (M < (q : ℝ) * (r : ℝ) * (r : ℝ) → perQR q r = 0) ∧
      ((q : ℝ) * (r : ℝ) * (r : ℝ) ≤ M →
        let t := Real.log (M / ((q : ℝ) * (r : ℝ)))
        let rLo : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
        perQR q r ≤ keptEnv isLin bQ.val t -
          if isLin then Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo
          else (1 - harmonicSum 4 / bQ.val) *
            (Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo -
             Real.exp (-(3 * (t - rLo))) * normPrimePowerReal 2 rLo))) :
    let aDenF := aQ.den * fsiQ
    let aSubNum : ℤ := aQ.num * (fsiQ : ℤ) - (j * aQ.den : ℕ)
    let ksplit := match aSubNum with
      | .negSucc _ => k0
      | .ofNat aN => if aN == 0 then k0 else max k0 (min (kmax + 1) ((ceilDivN (aN * fsiR) aDenF + 2) / 2))
    let row0 := rowAtRev kLim revRows (k0 - 1)
    let rowMax := rowAtRev kLim revRows kmax
    let rowSp := rowAtRev kLim revRows kSp
    ∑ q ∈ swBinPrimes fsiQ j, ∑ m ∈ Finset.Icc k0 kmax, ∑ r ∈ swBinPrimes fsiR m,
      (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r ≤
      binPrimeMass fsiQ j * ((profileOffValue isLin fsiR kStart zf yf j k0 kmax ksplit (2 * fsiR) aDenF aSubNum invBHi invBLo ce18
        ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 xs0Lo xs0Hi stepXsLo stepXsHi
        Ai cs blkSt1 row0 rowMax rowSp (rowAtRev kLim revRows (profileBlockEnd kmax (2*fsiR)))
          (rowAtRev kLim revRows (profilePrevEnd kmax (2*fsiR))) : ℝ) / (S18N : ℝ)) :=
  offS_sound hGRH hPre hSteps hQuadEnv hfsiQ hfsiR hr128 hkStart8 haW hbW hyW hb1 hbH4 hb10k hy8 hzf hyfR hj_ge hj2 hk0_eq hk0_start hk0_max hkmax_lim hbSub_pos hkmax_eq hkSp_lo hkSp_hi hexp1 hblkSt1 hM_pos haM hMb hper_nn hper_le

def profileSplitIndex (aSubNum : Int) (fsiR aDenF k0 kmax : Nat) : Nat :=
  match aSubNum with
  | .negSucc _ => k0
  | .ofNat aN => if aN == 0 then k0 else max k0 (min (kmax+1) ((ceilDivN (aN*fsiR) aDenF+2)/2))

theorem profileSplitIndex_eq {n : Int} {fr d k0 km : Nat} (hd : 0 < d) (hk : 0 < k0) :
    profileSplitIndex n fr d k0 km = max k0 (min (km+1) ((ceilDivN (n.toNat*fr) d + 2)/2)) := by
  have hz : ceilDivN 0 d = 0 := by
    unfold ceilDivN; rw [Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
  cases n with
  | negSucc n => simp only [profileSplitIndex, Int.toNat_negSucc, Nat.zero_mul, hz]; omega
  | ofNat n =>
    by_cases he : n = 0
    · subst n; simp only [profileSplitIndex,beq_self_eq_true,↓reduceIte,Int.toNat,Nat.zero_mul,hz]; omega
    · simp only [profileSplitIndex,beq_iff_eq,he,↓reduceIte,Int.toNat]

theorem profileOffRead_for_bin (hGRH : CitedPremises.UpstreamGRHPremise)
    {isLin : Bool} {fsiQ fsiR kStart rScaleNat kLim zf yf yfR j k0 kmax : ℕ}
    {invBHi invBLo ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 : ℕ}
    {xs0Lo xs0Hi stepXsLo stepXsHi : ℤ}
    {Ai : QuadCoeff4Nat} {cs : Poly7Iv} {revRows : List RRow}
    {aQ bQ zQ yQ : RatQ} {blkSt1 : RemBlkExp}
    (hPre : ProfPrecompValid isLin fsiQ fsiR kStart rScaleNat zf yfR aQ bQ zQ yQ
      invBHi invBLo Ai cs ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf
      xs0Lo xs0Hi stepXsLo stepXsHi)
    (hSteps : RTableRowSteps fsiR kStart (fsiR * rScaleNat) isLin kLim revRows)
    (hQuadEnv : isLin = false → RTableQuadEnvSteps fsiR kStart kLim revRows)
    (hfsiQ : 0 < fsiQ) (hfsiR : 0 < fsiR) (hr128 : fsiR ∣ 128)
    (hkStart8 : 8 * fsiR + 1 ≤ kStart)
    (haW : aQ.WF) (hbW : bQ.WF) (hyW : yQ.WF)
    (hb1 : 1 ≤ bQ.val) (hbH4 : isLin = false → harmonicSum 4 ≤ bQ.val) (hb10k : bQ.val ≤ 10001)
    (hy8 : 8 ≤ yQ.val)
    (hzf : (zf : ℝ) / (fsiQ : ℝ) = zQ.val) (hyfR : (yfR : ℝ) / (fsiR : ℝ) = yQ.val)
    (hj_ge : zf + 1 ≤ j) (hj2 : 2 ≤ j)
    (hk0_eq : k0 = if j ≤ yf then yfR + 1 else max (yfR + 1) ((j * fsiR) / fsiQ + 1))
    (hk0_start : kStart ≤ k0) (hk0_max : k0 ≤ kmax) (hkmax_lim : kmax ≤ kLim)
    (hbSub_pos : (0 : ℤ) < bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ))
    (hkmax_eq : kmax = ((bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ)).toNat * fsiR - 1) / (2 * (bQ.den * fsiQ)) + 1)
    {p : ProfilePointers} {p0 : List RRow} (hord : RRevOrdered kStart kLim revRows)
    (hptr : p.Valid kStart kLim revRows k0 kmax (profileSplitCap aQ bQ fsiQ fsiR j) (2*fsiR))
    (hbase : j ≤ yf → FwdPtrOk kStart kLim revRows p0 (k0-1) ∧ headRow p0 = rowAtRev kLim revRows (k0-1))
    (hexp1 : isLin = false →
      Real.exp (-((aQ.val - (j : ℝ) / (fsiQ : ℝ)) - (kStart : ℝ) / (fsiR : ℝ)) / 2) ≤ (exp1 : ℝ) / (S18N : ℝ))
    (hblkSt1 : RemBlkExpValid isLin ((kmax - 1) / (2 * fsiR))
      (((bQ.num * (fsiQ : ℤ) - ((j - 1) * bQ.den : ℕ) : ℤ) : ℝ) / ((bQ.den * fsiQ : ℕ) : ℝ)) blkSt1)
    {M : ℝ} (hM_pos : 0 < M) (haM : aQ.val ≤ Real.log M) (hMb : Real.log M ≤ bQ.val)
    {perQR : ℕ → ℕ → ℝ} (hper_nn : ∀ q r, 0 ≤ perQR q r)
    (hper_le : ∀ q ∈ swBinPrimes fsiQ j, ∀ m ∈ Finset.Icc k0 kmax, ∀ r ∈ swBinPrimes fsiR m,
      (M < (q : ℝ) * (r : ℝ) * (r : ℝ) → perQR q r = 0) ∧
      ((q : ℝ) * (r : ℝ) * (r : ℝ) ≤ M →
        let t := Real.log (M / ((q : ℝ) * (r : ℝ)))
        let rLo : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
        perQR q r ≤ keptEnv isLin bQ.val t -
          if isLin then Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo
          else (1 - harmonicSum 4 / bQ.val) *
            (Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo -
             Real.exp (-(3 * (t - rLo))) * normPrimePowerReal 2 rLo))) :
    let cap := profileSplitCap aQ bQ fsiQ fsiR j
    let r := p.read k0 kmax cap (2*fsiR) p0 (decide (j ≤ yf))
    let ksplit := profileSplitIndex (profileSubNum aQ fsiQ j) fsiR (aQ.den*fsiQ) k0 kmax
    let out := profileOffRead isLin fsiR kStart zf yf j k0 kmax ksplit (2*fsiR) (aQ.den*fsiQ)
      (profileSubNum aQ fsiQ j) invBHi invBLo ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi
      t1_yf tail_yf exp1 xs0Lo xs0Hi stepXsLo stepXsHi Ai cs blkSt1 (headRow r.pK0)
      (headRow r.pMax) p.pSp p.pBlk1 p.pBlk0
    (ProfilePointers.mk r.pMax out.1 out.2.1 out.2.2.1 r.pK0).Valid kStart kLim revRows k0 kmax cap (2*fsiR) ∧
      out.2.2.2.1 = blkSt1 ∧
      ∑ q ∈ swBinPrimes fsiQ j, ∑ m ∈ Finset.Icc k0 kmax, ∑ r ∈ swBinPrimes fsiR m,
        (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r ≤
        binPrimeMass fsiQ j * ((out.2.2.2.2 : ℝ) / (S18N : ℝ)) := by
  intro cap r ksplit out
  have hm : profileKMax bQ fsiQ fsiR j = kmax := hkmax_eq.symm
  have hcap : cap ≤ kmax+1 := (min_le_left _ _).trans (by rw [hm])
  have hs : ksplit = max k0 cap := by
    dsimp only [ksplit,cap,profileSplitCap]
    rw [profileSplitIndex_eq (Nat.mul_pos haW hfsiQ) (by omega), hm]
  have hbase' : decide (j ≤ yf) = true → FwdPtrOk kStart kLim revRows p0 (k0-1) ∧
      headRow p0 = rowAtRev kLim revRows (k0-1) := fun h => hbase (of_decide_eq_true h)
  obtain ⟨hv,h0,ht,h1,_,kSp,hkSp,hsp1,hsp2,hsp⟩ :=
    hptr.read_rows hord (by omega) hk0_start hk0_max hkmax_lim hcap hbase'
  have hprev : profilePrevEnd kmax (2*fsiR) ≤ kmax := by
    calc profilePrevEnd kmax (2*fsiR) ≤ profileBlockEnd kmax (2*fsiR) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
         _ ≤ kmax := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hp0 := (hptr.blk0.seek_head hord (by omega) (le_min (hprev.trans hkmax_lim) le_rfl)).2
  have hspec : kSp ≤ ksplit-1 ∧ (k0 < ksplit → kSp = ksplit-1) := by rw [hs]; exact ⟨hsp1,hsp2⟩
  have hb := profileOffValue_sound hGRH hPre hSteps hQuadEnv hfsiQ hfsiR hr128 hkStart8 haW hbW hyW
    hb1 hbH4 hb10k hy8 hzf hyfR hj_ge hj2 hk0_eq hk0_start hk0_max hkmax_lim hbSub_pos hkmax_eq
    hkSp hspec hexp1 hblkSt1 hM_pos haM hMb hper_nn hper_le
  dsimp only [out]
  rw [profileOffRead_eq]
  dsimp only
  refine ⟨?_,rfl,?_⟩
  · rw [hs]
    exact hv
  · change headRow r.pK0 = _ at h0
    change headRow r.pMax = _ at ht
    change headRow (seekRev (profileBlockEnd kmax (2*fsiR)) p.pBlk1) = _ at h1
    change headRow (seekRev (max k0 cap-1) p.pSp) = _ at hsp
    rw [h0,ht,h1,hp0,show headRow (seekRev (ksplit-1) p.pSp) = rowAtRev kLim revRows kSp by rwa [hs]]
    exact hb

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
