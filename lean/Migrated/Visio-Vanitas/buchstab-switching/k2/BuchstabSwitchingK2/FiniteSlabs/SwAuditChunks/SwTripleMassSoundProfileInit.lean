import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileTransition
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundKernelCentre
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileLoop
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundTable
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

def profileInitConfig (rt : RTable)
    (fsiQ zf yf yfR : Nat) (aQ bQ zQ yQ : RatQ) : ProfileRunConfig :=
  let isLin := rt.isLin
  let fsiR := rt.fsiR
  let blkSize := rt.blkSize
  let uMin := yQ
  let uMax0 := (aQ.sub zQ).sub yQ
  let uMax := if RatQ.lt uMin uMax0 then uMax0 else uMin.add ⟨1, 1⟩
  let u0 := (uMin.add uMax).div (RatQ.ofNat 2)
  let invB := (RatQ.ofNat 1).div bQ
  let invBHi := invB.to18Hi.toNat
  let invBLo := invB.to18Lo.toNat
  let A : QuadCoeff4 :=
    if isLin then ⟨⟨1, 2⟩, ⟨1, 4⟩, ⟨13, 40⟩, ⟨0, 1⟩⟩
    else quadRatCoeffs bQ
  let Ai : QuadCoeff4Nat := ⟨A.a1.to18Hi.toNat, A.a2.to18Hi.toNat, A.a3.to18Hi.toNat, A.a4.to18Hi.toNat⟩
  let cs := poly7Coeffs A isLin uMin uMax rt.rScale
  let ce18 := if isLin then 0 else (quadCeQ bQ).to18Hi.toNat
  let c2_18 := if isLin then 0 else quadC2Hi18 bQ uMin
  let eHalfUmin := (expNegHi18 uMin.num.toNat (2 * uMin.den)).toNat
  let ceUmin18 := if isLin then 0 else mulHiN ce18 (mulHiN uMin.to18Hi.toNat eHalfUmin)
  let c2E2Umin18 := if isLin then 0 else
    let uM8 := uMin.sub (RatQ.ofNat 8)
    let e2U := if uM8.isNonneg then (expNegHi18 (2 * uM8.num.toNat) uM8.den).toNat else S18N
    mulHiN c2_18 e2U
  let expAtUmin18 :=
    if isLin then
      mulHiN (uMin.div (RatQ.ofNat 15)).to18Hi.toNat eHalfUmin +
      8000000 * (expNegHi18 (2 * uMin.num.toNat) uMin.den).toNat
    else
      ceUmin18 + c2E2Umin18
  let h4fQ := (RatQ.ofNat 1).sub ((⟨25, 12⟩ : RatQ).mul invB)
  let h4fLo := if h4fQ.isNonneg then h4fQ.to18Lo.toNat else 0
  let h4fHi := if h4fQ.isNonneg then h4fQ.to18Hi.toNat else 0
  let norm18 := ((RatQ.ofNat (if isLin then 2 else 6)).mul bQ).to18Hi.toNat
  let pK0Init := seekFwd yfR rt.fwdRows
  let rowYfR := headRow pK0Init
  let k19R := 19 * fsiR
  let k19Q := 19 * fsiQ
  let kA0_yf := max (yfR + 1) (k19R + 1)
  let rA0_yf : RatQ := ⟨(kA0_yf - 1 : Int), fsiR⟩
  let t1_yf := mulHiN (((RatQ.ofNat 3).mul rA0_yf).add (RatQ.ofNat 6)).to18Hi.toNat
                      (expNegHi18 rA0_yf.num.toNat (2 * rA0_yf.den)).toNat
  let tail_yf := mulHiN ((RatQ.ofNat 6).div rA0_yf).to18Hi.toNat
                        (expNegHi18 rA0_yf.num.toNat rA0_yf.den).toNat
  let sExp1Hi := (expPosHi18 1 (2 * fsiQ)).toNat
  let sRem2Lo := (expPosLo18 2 fsiQ).toNat
  let sRem2Hi := (expPosHi18 2 fsiQ).toNat
  let sRem3Hi := (expPosHi18 3 fsiQ).toNat
  let qh0 : RatQ := ⟨(zf + 1 : Int), fsiQ⟩
  let xs0Q := (((aQ.sub qh0).sub rt.rRef).sub u0).div rt.rScale
  let xs0Lo : Int := xs0Q.to18Lo
  let xs0Hi : Int := xs0Q.to18Hi
  let xsStepDen := fsiQ * rt.rScaleNat
  let stepXsLo : Int := .ofNat (S18N / xsStepDen)
  let stepXsHi : Int := .ofNat (ceilDivN S18N xsStepDen)
  let aDenF := aQ.den * fsiQ
  let bDenF := bQ.den * fsiQ
  let bNumF : Int := bQ.num * (fsiQ : Int)
  let aNumF : Int := aQ.num * (fsiQ : Int)
  { inv128 := inv128Val, rt, fsiQ, zf, yf, yfR, aQ, bQ, isLin, fsiR, blkSize, invBHi, invBLo, Ai, cs, ce18, ceUmin18, c2E2Umin18, expAtUmin18, h4fLo, h4fHi, norm18, pK0Init, rowYfR, k19R, k19Q, t1_yf, tail_yf, sExp1Hi, sRem2Lo, sRem2Hi, sRem3Hi, xs0Lo, xs0Hi, stepXsLo, stepXsHi, aDenF, bDenF, bNumF, aNumF }

def profileInitExp (rt : RTable) (f zf : ℕ) (aQ : RatQ) : ℕ :=
  let arg := (aQ.sub ⟨(zf+1 : ℤ),f⟩).sub rt.rRef
  if rt.isLin then 0 else if arg.isNonneg then (expNegHi18 arg.num.toNat (2*arg.den)).toNat
    else (expPosHi18 (-arg.num).toNat (2*arg.den)).toNat

def profileInitState (cfg : ProfileRunConfig) : ProfileRunState :=
  ⟨cfg.rt.revRows,cfg.rt.revRows,cfg.rt.revRows,cfg.rt.revRows,cfg.pK0Init,
    profileInitExp cfg.rt cfg.fsiQ cfg.zf cfg.aQ,⟨999999999,0,0,0,0,0⟩⟩

def profileInitialGuard (rt : RTable) (a b z y : RatQ) : Bool :=
  let um0 := (a.sub z).sub y
  let um := if RatQ.lt y um0 then um0 else y.add ⟨1,1⟩
  let delta := (um.sub y).div (um.add y)
  !rt.monoOk || !a.isPos || !b.isPos || !y.isPos || !RatQ.lt delta ⟨1,1⟩

theorem evalProfileFast_initial {rt : RTable} {f zf yf yfR : ℕ} {a b z y : RatQ}
    (hok : (evalProfileFast inv128Val rt f zf yf yfR a b z y).ok = true) :
    let cfg := profileInitConfig rt f zf yf yfR a b z y
    rt.monoOk = true ∧ evalProfileFast inv128Val rt f zf yf yfR a b z y =
      cfg.run (if profileScanLast cfg < zf+1 then 0 else profileScanLast cfg-zf) (zf+1)
        (profileInitState cfg) GroupBinTrack.empty [] true := by
  intro cfg
  by_cases h : profileInitialGuard rt a b z y = true
  · unfold profileInitialGuard at h
    simp only [evalProfileFast,h,↓reduceIte,Bool.false_eq_true] at hok
  · have hm : rt.monoOk = true := by
      by_contra hn
      have he := Bool.eq_false_iff.mpr hn
      apply h
      simp [profileInitialGuard,he]
    refine ⟨hm, ?_⟩
    unfold profileInitialGuard at h
    simp only [evalProfileFast,h]
    rfl

theorem profileInitConfig_eqs {rt : RTable} {f zf yf yfR : ℕ} {a b z y : RatQ}
    (hblk : rt.blkSize = 2*rt.fsiR) :
    ProfileConfigEquations (profileInitConfig rt f zf yf yfR a b z y) :=
  ⟨rfl,hblk,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem profileInitConfig_pre {rt : RTable} {f zf yf yfR : ℕ} {a b z y : RatQ}
    (hf : 0 < f) (hr : 0 < rt.fsiR) (hs : 0 < rt.rScaleNat)
    (hscale : rt.rScale = RatQ.ofNat rt.rScaleNat) (href : rt.rRef = ⟨(rt.kStart : ℤ),rt.fsiR⟩)
    (ha : a.WF) (hb : b.WF) (hz : z.WF) (hy : y.WF) (hb1 : 1 ≤ b.val)
    (hH : rt.isLin = false → harmonicSum 4 ≤ b.val) (hy8 : 8 ≤ y.val) :
    let c := profileInitConfig rt f zf yf yfR a b z y
    ProfPrecompValid c.isLin c.fsiQ c.fsiR c.rt.kStart c.rt.rScaleNat c.zf c.yfR c.aQ c.bQ z y
        c.invBHi c.invBLo c.Ai c.cs c.ce18 c.ceUmin18 c.c2E2Umin18 c.expAtUmin18 c.h4fLo c.h4fHi
        c.t1_yf c.tail_yf c.xs0Lo c.xs0Hi c.stepXsLo c.stepXsHi := by
  dsimp only [profileInitConfig]
  rw [hscale,href]
  exact profPrecompValid_mk (kStart := rt.kStart) (zf := zf) (yfR := yfR) hf hr hs ha hb hz hy hb1 hH hy8

/-- Numerical hypotheses for one profile and its slab; all indices refer to the checked table. -/
structure ProfileInitBounds (f fr ks ke zf yf yfR : ℕ) (isLin : Bool)
    (a b z y : RatQ) (M : ℝ) : Prop where
  fQ : 0 < f
  fR : 0 < fr
  divQ : f ∣ 128
  divR : fr ∣ 128
  start : 8*fr+1 ≤ ks
  startHi : ks ≤ 5000*fr+1
  startEnd : ks ≤ ke
  endHi : ke ≤ 10000*fr
  yfRLo : ks-1 ≤ yfR
  yfRHi : yfR ≤ ke
  z4 : 4*f ≤ zf
  zy : zf ≤ yf
  yCap : yf ≤ 10000*f
  aW : a.WF
  bW : b.WF
  zW : z.WF
  yW : y.WF
  a0 : 0 ≤ a.val
  b1 : 1 ≤ b.val
  bH : isLin = false → harmonicSum 4 ≤ b.val
  bHi : b.val ≤ 10001
  y8 : 8 ≤ y.val
  zv : (zf : ℝ)/f = z.val
  yv : (yf : ℝ)/f = y.val
  yr : (yfR : ℝ)/fr = y.val
  Mpos : 0 < M
  aM : a.val ≤ Real.log M
  Mb : Real.log M ≤ b.val

theorem profileInit_frame_inputs (hGRH : CitedPremises.UpstreamGRHPremise)
    {f fr ks ke zf yf yfR : ℕ} {isLin : Bool} {a b z y : RatQ} {M : ℝ}
    (H : ProfileInitBounds f fr ks ke zf yf yfR isLin a b z y M)
    {rt : RTable} (hrt : buildRTable inv128Val fr ks ke isLin = rt) (hmo : rt.monoOk = true) :
    let cfg := profileInitConfig rt f zf yf yfR a b z y
    ProfileFrameInputs cfg z y M ∧ ProfileFrame cfg (zf+1) (profileInitState cfg) ∧ cfg.fsiR = fr ∧ cfg.isLin = isLin := by
  intro cfg
  have ht := buildRTable_spec hGRH isLin H.fR H.divR H.start H.startHi H.startEnd H.endHi
  rw [hrt] at ht
  obtain ⟨hfr,hks,hke,hblk,hil,hs,hscale,href,hrev,hord,hrow⟩ := ht
  obtain ⟨hsteps,hquad⟩ := hrow hmo
  have hproj : rt.rRef = ⟨(rt.kStart : ℤ),rt.fsiR⟩ := by rw [hks,hfr]; exact href
  have hbase := FwdPtrOk.init hord (show 1 ≤ ks by have := H.start; omega)
    (show ks-1 ≤ ke by have := H.startEnd; omega) H.yfRHi
  rw [max_eq_right H.yfRLo,← hrev] at hbase
  have hf' : 0 < rt.fsiR := hfr ▸ H.fR
  have hH : rt.isLin = false → harmonicSum 4 ≤ b.val := hil ▸ H.bH
  have hbl : rt.blkSize = 2*rt.fsiR := by rw [hfr]; exact hblk
  have hP : ProfileFrameInputs cfg z y M := by
    refine ⟨profileInitConfig_eqs hbl,profileInitConfig_pre H.fQ hf' hs hscale hproj H.aW H.bW H.zW H.yW H.b1 hH H.y8,
      ?_,?_,?_,?_,H.fQ,hf',H.divQ,?_,?_,?_,H.aW,H.bW,H.yW,H.b1,hH,H.bHi,H.y8,H.zv,H.yv,?_,?_,H.Mpos,H.aM,H.Mb⟩
    · change RTableRowSteps rt.fsiR rt.kStart (rt.fsiR*rt.rScaleNat) rt.isLin rt.kEnd rt.revRows
      rwa [hfr,hks,hke,hil]
    · change rt.isLin = false → RTableQuadEnvSteps rt.fsiR rt.kStart rt.kEnd rt.revRows
      rw [hfr,hks,hke,hil]
      intro hl
      exact ⟨(hquad hl).1,(hquad hl).2⟩
    · change RRevOrdered rt.kStart rt.kEnd rt.revRows
      rwa [hks,hke]
    · change FwdPtrOk rt.kStart rt.kEnd rt.revRows (seekFwd yfR rt.fwdRows) yfR ∧
        headRow (seekFwd yfR rt.fwdRows) = rowAtRev rt.kEnd rt.revRows yfR
      rw [hks,hke]
      exact ⟨hbase.1,hbase.2 H.yfRLo⟩
    · change rt.fsiR ∣ 128; rw [hfr]; exact H.divR
    · change 8*rt.fsiR+1 ≤ rt.kStart; rw [hfr,hks]; exact H.start
    · change rt.kEnd ≤ 10000*rt.fsiR; rw [hfr,hke]; exact H.endHi
    · change (yfR : ℝ)/rt.fsiR = y.val; rw [hfr]; exact H.yr
    · change 1 ≤ zf; have := H.z4; have := H.fQ; omega
  refine ⟨hP,profileFrame_init hP.ord hP.base.1 ?_,hfr,hil⟩
  intro hlin
  change rt.isLin = false at hlin
  change Real.exp (-((a.val-((zf+1 : ℕ):ℝ)/f)-(rt.kStart:ℝ)/rt.fsiR)/2) ≤
    (profileInitExp rt f zf a : ℝ)/S18N
  simp only [profileInitExp,hlin,Bool.false_eq_true,↓reduceIte,href,hks,hfr]
  exact profileExp_init_for_cell H.aW H.fQ H.fR H.a0 (H.zy.trans H.yCap) H.startHi

theorem profileScan_small {b : RatQ} {f yf : ℕ} (hf : 0 < f) (hden : b.WF)
    (hb1 : 1 ≤ b.val) (hhi : b.val ≤ 10001) (hy : yf ≤ 10000*f) :
    16 * max (b.num.toNat*f/(3*b.den)+1) yf ≤ (2*f)*2^64 := by
  have hD : (0 : ℝ) < b.den := Nat.cast_pos.mpr hden
  have hin : 0 ≤ b.num := by
    have h := (le_div_iff₀ hD).mp (show (0 : ℝ) ≤ (b.num : ℝ)/b.den from zero_le_one.trans hb1)
    rw [zero_mul] at h
    exact_mod_cast h
  have hN : b.num.toNat ≤ 10001 * b.den := by
    have h := (div_le_iff₀ hD).mp hhi
    have hi : b.num ≤ (10001 : ℤ)*b.den := by exact_mod_cast h
    exact_mod_cast (show (b.num.toNat : ℤ) ≤ (10001 : ℤ)*b.den by rwa [Int.toNat_of_nonneg hin])
  have hmul := Nat.mul_le_mul_right f hN
  have hdiv : b.num.toNat*f/(3*b.den) ≤ 10001*f :=
    Nat.div_le_of_le_mul (by nlinarith only [hmul, Nat.zero_le (b.den*f)])
  omega

/-- Single-profile end-to-end soundness: the checked prime-bin computation bounds the sharp
    contribution of the medium and zero-medium regions for the specified profile kernel. -/
theorem evalProfileFast_sharp_bound (hGRH : CitedPremises.UpstreamGRHPremise)
    {N f fr ks ke zf yf yfR : ℕ} {isLin : Bool} {a b z y : RatQ} {M : ℝ} {perQR : ℕ → ℕ → ℝ}
    (H : ProfileInitBounds f fr ks ke zf yf yfR isLin a b z y M)
    (hp : ProfilePerQRValid N f fr yf yfR isLin b y M perQR)
    {rt : RTable} (hrt : buildRTable inv128Val fr ks ke isLin = rt)
    (hok : (evalProfileFast inv128Val rt f zf yf yfR a b z y).ok = true) :
    let po := evalProfileFast inv128Val rt f zf yf yfR a b z y
    ProfileSharpOutputBound N f zf yf y.val (((if isLin then 2 else 6 : ℕ):ℝ)*b.val) po
      (fun q r => (1/((q : ℝ)*r))*perQR q r) := by
  intro po
  let cfg := profileInitConfig rt f zf yf yfR a b z y
  have hinit := evalProfileFast_initial hok
  obtain ⟨D,F,hr,hl⟩ := profileInit_frame_inputs hGRH H hrt hinit.1
  change cfg.fsiR = fr at hr
  change cfg.isLin = isLin at hl
  have P : ProfilePerQRValid N cfg.fsiQ cfg.fsiR cfg.yf cfg.yfR cfg.isLin cfg.bQ y M perQR := by
    rw [hr,hl]; exact hp
  have tr := profileRun_transitions hGRH D P
  have small := profileScan_small H.fQ H.bW H.b1 H.bHi H.yCap
  let last := profileScanLast cfg
  have hrn := profileRun_initial_sound cfg hGRH tr H.fQ H.divQ H.z4 D.eqs.grid D.eqs.k19Q H.zy
    (le_max_right _ _) small (profileInitState cfg) F
  let out := cfg.run (if last < zf+1 then 0 else last-zf) (zf+1) (profileInitState cfg) .empty [] true
  change out.ok = true → ProfileRunMedValid f (profileRunMass cfg N y.val perQR) out.oneMed ∧
    (∑ i ∈ Finset.Ico (yf+1) (last+1), profileRunMass cfg N y.val perQR i) ≤ (out.zeroMed18 : ℝ)/S18N at hrn
  have heOut : po = out := hinit.2
  rw [← heOut] at hrn
  obtain ⟨hm,hzero⟩ := hrn hok
  have hidx := evalProfileFast_oneMed_indices _ _ _ _ _ _ _ _ _ _ hok
  change po.oneMed.map QBinOut.j = _ at hidx
  have hscl : profileScale cfg = ((if isLin then 2 else 6 : ℕ):ℝ)*b.val := by
    unfold profileScale; rw [hl]; rfl
  have hcoef : 0 ≤ profileScale cfg := by
    rw [hscl]
    exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans H.b1)
  refine ⟨hidx,evalProfileFast_amounts _ _ _ _ _ _ _ _ _ _,?_,?_⟩
  · intro bin hb
    have hj : bin.j ∈ po.oneMed.map QBinOut.j := List.mem_map.mpr ⟨bin,hb,rfl⟩
    rw [hidx] at hj
    have he := (List.mem_range'_1.mp hj).2
    have hle : bin.j ≤ yf := by have := H.zy; omega
    have h := hm bin hb
    change profileScale cfg * (∑ q ∈ swBinPrimes f bin.j, ∑ r ∈ profileRDomain N y.val q bin.j yf, (1:ℝ)/((q:ℝ)*r)*perQR q r) ≤ _ at h
    simpa only [hscl,profileRDomain,hle,↓reduceIte] using h
  · rw [← hscl]
    let lastQ := b.num.toNat*f/(3*b.den)+1
    have hlast := H.Mb.trans (profileLastQ_upper H.fQ H.bW (zero_le_one.trans H.b1))
    have hyf : 1 ≤ yf := by have := H.z4; have := H.zy; have := H.fQ; omega
    apply profileZeroMedium_of_bins (last := lastQ) H.fQ hyf H.yv H.y8 H.Mpos hlast hcoef _
      (fun q r => mul_nonneg (by positivity) (hp.nn q r))
      (fun q r hq hr hs => by rw [hp.primeSupport hq.pos hr.pos hs, mul_zero])
    change ∑ i ∈ Finset.Ico (yf+1) ((max lastQ yf)+1), profileRunMass cfg N y.val perQR i ≤ _ at hzero
    have he : max (yf+1) (lastQ+1) = max lastQ yf + 1 := by omega
    rw [he]; exact hzero

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
