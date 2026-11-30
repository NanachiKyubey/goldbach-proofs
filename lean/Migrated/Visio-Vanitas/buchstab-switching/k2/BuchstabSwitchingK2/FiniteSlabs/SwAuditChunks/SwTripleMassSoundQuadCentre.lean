import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileInit
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundCentreGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem centreEstimate_quad (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N : ℕ} {c : FiniteCellCert} (hm : c.mode = .quad) : GroupCentreEstimate k N c := by
  intro g f fr ks ke ctr hN hsi haDen hbDen hf hr hdQ hdR hdf hdr hk hks hse hke hY ha42 _hab hb10k
    hz4 hzy hy8 _hcutZ _hcutY _hsteps hquad hlo hhi hH _hK z y span _hspanOk hspan hctr
  let a : RatQ := ⟨c.aNum,c.aDen⟩
  let b : RatQ := ⟨c.bNum,c.bDen⟩
  let zf := c.zBin * f / c.stepInv
  let yf := c.yBin * f / c.stepInv
  let yfR := c.yBin * fr / c.stepInv
  let cutF := ((g.cap-1)/3)*f/c.stepInv
  let rt := buildRTable inv128Val fr ks ke false
  let po := evalProfileFast inv128Val rt f zf yf yfR a b z y
  have h4 := hquad hm
  have hh4 : harmonicSum 4 ≤ Real.log (N:ℝ) := by rwa [h4] at hH
  have ha0 : 0 ≤ a.val := by change 0 ≤ (c.aNum:ℝ)/c.aDen; positivity
  have hb1 : 1 ≤ b.val := by
    change 1 ≤ (c.bNum:ℝ)/(c.bDen:ℝ)
    rw [le_div_iff₀ (Nat.cast_pos.mpr hbDen), one_mul]
    have hA : c.aDen ≤ c.aNum := by omega
    have hcross := (show c.aNum*c.bDen ≤ c.bNum*c.aDen from _hab)
    have hrel : c.aDen*c.bDen ≤ c.aDen*c.bNum := by
      simpa only [Nat.mul_comm c.bNum c.aDen] using (Nat.mul_le_mul_right c.bDen hA).trans hcross
    exact_mod_cast Nat.le_of_mul_le_mul_left hrel haDen
  have hby : b.val ≤ 10001 := by
    change (c.bNum:ℝ)/c.bDen ≤ 10001
    rw [div_le_iff₀ (Nat.cast_pos.mpr hbDen)]
    exact_mod_cast hb10k.trans (Nat.mul_le_mul_right c.bDen (by decide : 10000 ≤ 10001))
  have hy : 8 ≤ y.val := by
    change 8 ≤ (c.yBin:ℝ)/c.stepInv
    rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]
    exact_mod_cast hy8
  have hzv : (zf:ℝ)/f = z.val := by
    simpa only [zf,z,RatQ.val,Int.cast_natCast] using profileGrid_real c.zBin hsi hf hdf
  have hyv : (yf:ℝ)/f = y.val := by
    simpa only [yf,y,RatQ.val,Int.cast_natCast] using profileGrid_real c.yBin hsi hf hdf
  have hyr : (yfR:ℝ)/fr = y.val := by
    simpa only [yfR,y,RatQ.val,Int.cast_natCast] using profileGrid_real c.yBin hsi hr hdr
  have hbhi : Real.log (N:ℝ) ≤ b.val := by
    change Real.log (N:ℝ) ≤ (c.bNum:ℝ)/c.bDen
    exact hhi
  have H : ProfileInitBounds f fr ks ke zf yf yfR false a b z y (N:ℝ) :=
    ⟨hf,hr,hdQ,hdR,hk,hks,hse,hke,hY.1,hY.2.1,profileGrid_lower hsi hz4,
     Nat.div_le_div_right (Nat.mul_le_mul_right f hzy),profileGrid_upper hsi hY.2.2,
     haDen,hbDen,hsi,hsi,ha0,hb1,fun _ => hh4.trans hbhi,hby,hy,hzv,hyv,hyr,
     by exact_mod_cast (show 0 < N by omega),by simpa only [a,RatQ.val,Int.cast_natCast] using hlo,hbhi⟩
  have hmode : (c.mode == .linear) = false := by rw [hm]; rfl
  have hps : evalCellProfs inv128Val rt c f = [(⟨1,1⟩,po)] := by
    unfold evalCellProfs; rw [hm]; rfl
  have hresult : po.ok = true ∧ (groupProfileScore k c g f yf cutF po : ℤ) = ctr := by
    let ends := if !span.1 then (0,0) else
      (span.2.1.num.toNat*f/span.2.1.den,min yf ((span.2.2.1.num.toNat*f+span.2.2.1.den-1)/span.2.2.1.den))
    rw [hmode] at hctr
    change (let (fq,lq) := ends; groupCentreFromProfsRounded c (evalCellProfs inv128Val rt c f)
      f fq lq cutF span.2.2.2.1) = (true,ctr) at hctr
    rw [hps] at hctr
    change po.ok = true ∧ ((let (fq,lq) := ends; groupSharpFromProfRounded po f fq lq cutF span.2.2.2.1 : ℕ):ℤ) = ctr
    generalize hends : ends = rs at hctr ⊢
    rcases rs with ⟨fq,lq⟩
    exact Prod.mk.inj hctr
  have hper := quadProfilePerQR_valid hGRH (fQ := f) (fR := fr) (bQ := b) (yQ := y)
    hN hf hr hyv hyr hy hh4 hbhi
  have hout := evalProfileFast_sharp_bound hGRH H hper (rt := rt) rfl hresult.1
  have hsp : span.1 = true → span.2.1.WF ∧ span.2.2.1.WF ∧ (zf:ℝ)/f ≤ span.2.1.val ∧
      span.2.1.val ≤ span.2.2.1.val ∧ span.2.2.1.val ≤ (yf:ℝ)/f := by
    rw [hzv,hyv]; exact hspan
  have hbound := quad_groupSharpCentreMass_certified hGRH (cutF := cutF) (k := k) (g := g) (po := po)
    hm h4 hN hh4 (zero_lt_one.trans_le hb1) hf hdQ H.z4 H.zy (H.yCap.trans (Nat.mul_le_mul_right f (by decide)))
    hsp hout
  have hcut : (cutF:ℝ)/f = ((((g.cap-1)/3:ℕ):ℝ)/c.stepInv) :=
    profileGrid_real _ hsi hf hdf
  rw [hcut, S18N_real_eq] at hbound
  rw [← hresult.2]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  simpa only [hm, mul_zero,Real.exp_zero,mul_one,Int.cast_natCast] using hbound

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
