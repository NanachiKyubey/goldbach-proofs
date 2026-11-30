import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileStep
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundPerQR

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

private theorem profileRunBSub_eq {c : ProfileRunConfig} (e : ProfileConfigEquations c) (j : ℕ) :
    profileRunBSub c j = profileSubNum c.bQ c.fsiQ (j-1) := by
  unfold profileRunBSub profileSubNum; rw [e.bNum]

private theorem profileBlkNext_valid {c : ProfileRunConfig} {z y : RatQ} {M : ℝ}
    (D : ProfileFrameInputs c z y M) {j : ℕ} {s : ProfileRunState} (F : ProfileFrame c j s)
    (ha : c.k0 j ≤ c.km j) (hlim : c.km j ≤ c.rt.kEnd) :
    RemBlkExpValid c.isLin (c.idx j)
      (((profileSubNum c.bQ c.fsiQ (j-1):ℤ):ℝ)/((c.bQ.den*c.fsiQ:ℕ):ℝ)) (profileBlkNext c s j) := by
  have hi : c.idx j ≤ c.rt.kEnd := (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans hlim)
  have hfr : c.fsiR ≤ 128 := Nat.le_of_dvd (by decide) D.divR
  have hcap := D.endCap
  apply profileBlock_step c.isLin D.bWF D.fQ
  intro he
  exact F.block ha (by omega)

private theorem profileFwd_read_eq (c : ProfileRunConfig) (s : ProfileRunState) (j : ℕ) :
    (s.pointers.read (c.k0 j) (c.km j) (c.cap j) (2*c.fsiR) c.pK0Init (decide (j ≤ c.yf))).pK0 =
      profileFwd c s j := by
  by_cases h : j ≤ c.yf <;> simp [ProfilePointers.read,profileFwd,h,ProfileRunState.pointers]

private theorem profileOff_active {c : ProfileRunConfig} {z y : RatQ} {M : ℝ} {N : ℕ} {perQR : ℕ → ℕ → ℝ}
    (hGRH : CitedPremises.UpstreamGRHPremise) (D : ProfileFrameInputs c z y M)
    (P : ProfilePerQRValid N c.fsiQ c.fsiR c.yf c.yfR c.isLin c.bQ y M perQR)
    {j : ℕ} {s : ProfileRunState} (F : ProfileFrame c j s) (hj : c.zf+1 ≤ j)
    (ha : c.k0 j ≤ c.km j) (hs : c.rt.kStart ≤ c.k0 j) (he : c.km j ≤ c.rt.kEnd)
    (hn : 0 < profileSubNum c.bQ c.fsiQ (j-1)) :
    let o := profileRunOff c s j
    (ProfilePointers.mk (profileTop c s j) o.1 o.2.1 o.2.2.1 (profileFwd c s j)).Valid
        c.rt.kStart c.rt.kEnd c.rt.revRows (c.k0 j) (c.km j) (c.cap j) (2*c.fsiR) ∧
    o.2.2.2.1 = profileBlkNext c s j ∧
    ∑ q ∈ swBinPrimes c.fsiQ j, ∑ m ∈ Finset.Icc (c.k0 j) (c.km j), ∑ r ∈ swBinPrimes c.fsiR m,
        (1:ℝ)/((q:ℝ)*r)*perQR q r ≤ binPrimeMass c.fsiQ j*((o.2.2.2.2:ℝ)/(S18N:ℝ)) := by
  have hj2 : 2 ≤ j := by have := D.z1; omega
  have hbase : j ≤ c.yf → FwdPtrOk c.rt.kStart c.rt.kEnd c.rt.revRows c.pK0Init (c.k0 j-1) ∧
      headRow c.pK0Init = rowAtRev c.rt.kEnd c.rt.revRows (c.k0 j-1) := by
    intro hy
    simpa only [ProfileRunConfig.k0,profileK0,hy,↓reduceIte,Nat.add_sub_cancel] using D.base
  have H := profileOffRead_for_bin hGRH D.pre D.steps D.quad D.fQ D.fR D.divR D.start D.aWF D.bWF D.yWF
    D.b1 D.bH4 D.b10k D.y8 D.zf D.yfR hj hj2 (k0 := c.k0 j) (kmax := c.km j) rfl hs ha he hn rfl D.ord
    (F.read ha) hbase F.exp (profileBlkNext_valid D F ha he) D.Mpos D.aM D.Mb P.nn (P.off j hj2)
  let r := s.pointers.read (c.k0 j) (c.km j) (c.cap j) (2*c.fsiR) c.pK0Init (decide (j ≤ c.yf))
  have ht : r.pMax = profileTop c s j := by simp [r,ProfilePointers.read,profileTop,ha,ProfileRunState.pointers]
  have hf : r.pK0 = profileFwd c s j := profileFwd_read_eq c s j
  have hb : (if j ≤ c.yf then headRow c.pK0Init else headRow (profileFwd c s j)) = headRow r.pK0 := by
    rw [hf]; by_cases hy : j ≤ c.yf <;> simp [profileFwd,hy]
  dsimp only [profileRunOff]
  simp only [ha,↓reduceIte]
  rw [hb,← ht,← hf]
  exact H

private theorem profileFrame_finish {c : ProfileRunConfig} {s s' : ProfileRunState} {j : ℕ}
    (hj : 1 ≤ j)
    (he : c.isLin = false → Real.exp (-((c.aQ.val-((j+1:ℕ):ℝ)/c.fsiQ)-(c.rt.kStart:ℝ)/c.fsiR)/2) ≤
      (s'.exp1:ℝ)/S18N)
    (hp : s'.pointers.Valid c.rt.kStart c.rt.kEnd c.rt.revRows (c.k0 j) (c.km j) (c.cap j) (2*c.fsiR))
    (hs : s'.blkSt = profileBlkNext c s j)
    (hv : RemBlkExpValid c.isLin (c.idx j)
      (((profileSubNum c.bQ c.fsiQ (j-1):ℤ):ℝ)/((c.bQ.den*c.fsiQ:ℕ):ℝ)) (profileBlkNext c s j)) :
    ProfileFrame c (j+1) s' := by
  have hk := (profileK0_monotone c.fsiQ c.fsiR c.yf c.yfR) (Nat.le_succ j)
  have hm := (profileKMax_antitone c.bQ c.fsiQ c.fsiR) (Nat.le_succ j)
  have hc := (profileSplitCap_antitone c.aQ c.bQ c.fsiQ c.fsiR) (Nat.le_succ j)
  refine ⟨he,fun _ => hp.advance hk hm hc,fun _ _ => ?_⟩
  rw [hs, hv.1, Nat.add_sub_cancel]
  have heq : profileSubNum c.bQ c.fsiQ j + c.bQ.den = profileSubNum c.bQ c.fsiQ (j-1) := by
    unfold profileSubNum
    rw [show j*c.bQ.den = (j-1)*c.bQ.den + c.bQ.den by rw [← Nat.succ_mul]; congr 1; omega]
    push_cast
    ring
  rwa [heq]

private theorem profileFrame_skip {c : ProfileRunConfig} {z y : RatQ} {M : ℝ} {N : ℕ} {perQR : ℕ → ℕ → ℝ}
    (D : ProfileFrameInputs c z y M) (P : ProfilePerQRValid N c.fsiQ c.fsiR c.yf c.yfR c.isLin c.bQ y M perQR)
    {j : ℕ} {s : ProfileRunState} (hj : c.zf+1 ≤ j) (hl : j ≤ profileScanLast c)
    (F : ProfileFrame c j s) (hn : profileRunBSub c j ≤ 0) :
    j ≤ c.yf ∧ ProfileFrame c (j+1) (s.skip c) ∧ profileRunMass c N y.val perQR j ≤ 0 := by
  have hj2 : 2 ≤ j := by have := D.z1; omega
  have hy := profileSkip_le_yf D hl hn
  rw [profileRunBSub_eq D.eqs] at hn
  have hm : c.km j = 1 := by simp only [ProfileRunConfig.km,profileKMax,Int.toNat_of_nonpos hn,Nat.zero_mul,
    Nat.zero_sub,Nat.zero_div,Nat.zero_add]
  have hyp : 0 < c.yfR := by
    by_contra h
    have : c.yfR=0 := by omega
    have hv := D.yfR; rw [this,Nat.cast_zero,zero_div] at hv; linarith only [hv,D.y8]
  have hno : ¬ c.k0 j ≤ c.km j := by rw [hm]; simp only [ProfileRunConfig.k0,profileK0,hy,↓reduceIte]; omega
  refine ⟨hy,profileFrame_inactive_next hno (profileFrame_exp_next F D.eqs D.fQ),?_⟩
  unfold profileRunMass
  rw [profileBin_mass_eq_zero_of_bSub D.fQ hj2 D.bWF D.Mb hn _ (fun q hq r hr hh => by
    rw [P.support j q hq r hr hh,mul_zero]),mul_zero]
private theorem profileFrame_active {c : ProfileRunConfig} {z y : RatQ} {M : ℝ} {N : ℕ}
    {perQR : ℕ → ℕ → ℝ} (hGRH : CitedPremises.UpstreamGRHPremise) (D : ProfileFrameInputs c z y M)
    (P : ProfilePerQRValid N c.fsiQ c.fsiR c.yf c.yfR c.isLin c.bQ y M perQR)
    {j : ℕ} {s : ProfileRunState} (hj : c.zf+1 ≤ j) (F : ProfileFrame c j s) (hn : 0 < profileRunBSub c j) :
    let u := profileRunActiveStep c s j
    u.inBounds = true → ProfileFrame c (j+1) u.next ∧
      profileRunMass c N y.val perQR j ≤ binPrimeMass c.fsiQ j*((u.valNoM:ℝ)/(S18N:ℝ)) := by
  rw [profileRunActiveStep_eq D.eqs]
  let m := gridBinMassBoundsN inv128Val c.fsiQ j
  let o := profileRunOff c s j
  let u := profileStepFromOut c s j m o
  change u.inBounds = true → _
  intro hib
  obtain ⟨hne,hw,hbounds⟩ := profileStepFromOut_fields c s j m o
  change u.next = _ at hne
  change u.valNoM = _ at hw
  have ho := hbounds.mp hib
  have hj2 : 2 ≤ j := by have := D.z1; omega
  rw [profileRunBSub_eq D.eqs] at hn
  have he : c.isLin = false →
      Real.exp (-((c.aQ.val-((j+1:ℕ):ℝ)/c.fsiQ)-(c.rt.kStart:ℝ)/c.fsiR)/2) ≤ (u.next.exp1:ℝ)/S18N := by
    rw [hne]; exact profileFrame_exp_next F D.eqs D.fQ
  have hOff : ProfileFrame c (j+1) u.next ∧
      ∑ q ∈ swBinPrimes c.fsiQ j, ∑ k ∈ Finset.Icc (c.k0 j) (c.km j), ∑ r ∈ swBinPrimes c.fsiR k,
        (1:ℝ)/((q:ℝ)*r)*perQR q r ≤ binPrimeMass c.fsiQ j * ((o.2.2.2.2:ℝ)/(S18N:ℝ)) := by
    by_cases ha : c.k0 j ≤ c.km j
    · obtain ⟨hs,hl⟩ := ho.resolve_left (not_lt.mpr ha)
      obtain ⟨hp,hst,hoff⟩ := profileOff_active hGRH D P F hj ha hs hl hn
      have hp' : u.next.pointers.Valid c.rt.kStart c.rt.kEnd c.rt.revRows (c.k0 j) (c.km j) (c.cap j) (2*c.fsiR) := by
        rw [hne]; exact hp
      have hst' : u.next.blkSt = profileBlkNext c s j := by rw [hne]; exact hst
      exact ⟨profileFrame_finish (by omega) he hp' hst' (profileBlkNext_valid D F ha hl), hoff⟩
    · refine ⟨profileFrame_inactive_next ha he, ?_⟩
      have hempty : Finset.Icc (c.k0 j) (c.km j) = ∅ := Finset.Icc_eq_empty_of_lt (lt_of_not_ge ha)
      simp only [o,profileRunOff,ha,↓reduceIte,hempty,Finset.sum_empty,Finset.sum_const_zero,Nat.cast_zero,zero_div,mul_zero,le_refl]
  refine ⟨hOff.1,?_⟩
  have H := profileBin_normalized_le (N := N) (perQR := perQR) hGRH D.fQ D.divQ D.aWF D.bWF D.b1 D.bH4 D.b10k
    D.yWF D.y8 D.yf hj2 (gridBinMassBoundsN_sound (fsi := c.fsiQ) hj2).2 D.pre.keptBound_le
    D.Mpos D.aM D.Mb P.nn (P.diag j hj2) D.fR D.yfR (profileKmax_upper D.fQ D.fR D.bWF hn)
    (P.support j) hOff.2
  change profileRunMass c N y.val perQR j ≤ binPrimeMass c.fsiQ j * ((u.valNoM:ℝ)/(S18N:ℝ))
  rw [hw, D.eqs.norm]
  exact H

theorem profileRun_transitions {c : ProfileRunConfig} {z y : RatQ} {M : ℝ} {N : ℕ} {perQR : ℕ → ℕ → ℝ}
    (hGRH : CitedPremises.UpstreamGRHPremise) (D : ProfileFrameInputs c z y M)
    (P : ProfilePerQRValid N c.fsiQ c.fsiR c.yf c.yfR c.isLin c.bQ y M perQR) :
    ProfileRunTransitions c (profileScanLast c) (ProfileFrame c) (profileRunMass c N y.val perQR) :=
  ⟨fun _ _ hj hl F hn => profileFrame_skip D P hj hl F hn,
   fun _ _ hj _ F hn => profileFrame_active hGRH D P hj F hn⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
