import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileInit
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundCentreGrid
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundLinearBounds
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundLinearCentre
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundPerQRLinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

theorem centreEstimate_linear (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N : ℕ} {c : FiniteCellCert} (hm : c.mode = .linear) : GroupCentreEstimate k N c := by
  intro g f fr ks ke ctr hN hsi haDen hbDen hf hr hdQ hdR hdf hdr hk hks hse hke hY ha42 _hab hb10k
    hz4 hzy hy8 _hcutZ _hcutY hsteps _hquad hlo hhi _hH hK z y span _hspanOk hspan hctr
  let a : RatQ := ⟨c.aNum,c.aDen⟩
  let b : RatQ := ⟨c.bNum,c.bDen⟩
  let zf := c.zBin * f / c.stepInv
  let yf := c.yBin * f / c.stepInv
  let yfR := c.yBin * fr / c.stepInv
  let cutF := ((g.cap-1)/3)*f/c.stepInv
  let rt := buildRTable inv128Val fr ks ke true
  let eval := cellLinearProfile inv128Val rt c f
  let ends : ℕ × ℕ := if !span.1 then (0,0) else
    (span.2.1.num.toNat*f/span.2.1.den,min yf ((span.2.2.1.num.toNat*f+span.2.2.1.den-1)/span.2.2.1.den))
  have hmode : (c.mode == .linear) = true := by rw [hm]; rfl
  have hps := evalCellProfs_linear_indexed inv128Val rt c f hm
  have hc : groupCentreFromProfsRounded c (eval 0 :: (List.range' 1 c.primeLogSteps).map eval)
      f ends.1 ends.2 cutF span.2.2.2.1 = (true,ctr) := by
    rw [hmode] at hctr
    change (let (fq,lq) := ends; groupCentreFromProfsRounded c (evalCellProfs inv128Val rt c f)
      f fq lq cutF span.2.2.2.1) = (true,ctr) at hctr
    rw [hps] at hctr
    generalize hends : ends = rs at hctr ⊢
    rcases rs with ⟨fq,lq⟩
    exact hctr
  obtain ⟨hok,hctrNN⟩ := linearCentre_ok c eval c.primeLogSteps f ends.1 ends.2 cutF span.2.2.2.1 hc
  have hzv : (zf:ℝ)/f = z.val := by
    simpa only [zf,z,RatQ.val,Int.cast_natCast] using profileGrid_real c.zBin hsi hf hdf
  have hyv : (yf:ℝ)/f = y.val := by
    simpa only [yf,y,RatQ.val,Int.cast_natCast] using profileGrid_real c.yBin hsi hf hdf
  have hyr : (yfR:ℝ)/fr = y.val := by
    simpa only [yfR,y,RatQ.val,Int.cast_natCast] using profileGrid_real c.yBin hsi hr hdr
  have hy : 8 ≤ y.val := by
    change 8 ≤ (c.yBin:ℝ)/c.stepInv
    rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]
    exact_mod_cast hy8
  have hz4' : 4*f ≤ zf := profileGrid_lower hsi hz4
  have hzy' : zf ≤ yf := Nat.div_le_div_right (Nat.mul_le_mul_right f hzy)
  have hcap : yf ≤ 10000*f := profileGrid_upper hsi hY.2.2
  have ha42' : 42 ≤ a.val := by
    change 42 ≤ (c.aNum:ℝ)/c.aDen
    rw [le_div_iff₀ (Nat.cast_pos.mpr haDen)]
    exact_mod_cast (show 42*c.aDen ≤ c.aNum by omega)
  have hb10 : b.val ≤ 10000 := by
    change (c.bNum:ℝ)/c.bDen ≤ 10000
    rw [div_le_iff₀ (Nat.cast_pos.mpr hbDen)]
    exact_mod_cast hb10k
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hNR : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have B (i : ℕ) (hi : i ≤ c.primeLogSteps) : LinearProfileBounds a b i N := by
    apply linearProfileBounds (a:=a) (b:=b) (N:=N) (hi.trans hsteps) haDen hbDen ha42' hb10 hN
    · simpa only [a,RatQ.val,Int.cast_natCast] using hlo
    · simpa only [b,RatQ.val,Int.cast_natCast] using hhi
  let bi (i : ℕ) := (shiftedProfileB b i).val
  let po (i : ℕ) := (eval i).2
  have Hout (i : ℕ) (hi : i ≤ c.primeLogSteps) :
      ProfileSharpOutputBound N f zf yf y.val (2*bi i) (po i)
        (fun q r => (1/((q:ℝ)*r))*linearProfilePerQR (profileLinearM N i) (profileSharpPrimes N y.val) q r) := by
    have U := B i hi
    have hM : 0 < profileLinearM N i := mul_pos (mul_pos (linearProfileScale_pos i) hNR) (Real.exp_pos _)
    have H : ProfileInitBounds f fr ks ke zf yf yfR true (shiftedProfileA a i) (shiftedProfileB b i)
        z y (profileLinearM N i) :=
      ⟨hf,hr,hdQ,hdR,hk,hks,hse,hke,hY.1,hY.2.1,hz4',hzy',hcap,
        shiftedProfileA_wf _ _,shiftedProfileB_wf _ _,hsi,hsi,U.a_pos.le,U.b_one,
        (fun h => by cases h),U.b_hi,hy,hzv,hyv,hyr,hM,U.lower,U.upper⟩
    have P := linearProfilePerQR_valid hGRH (N := N) (yf := yf) (yfR := yfR)
      (bQ := shiftedProfileB b i) hM hf hr hyv hyr hy
    exact evalProfileFast_sharp_bound hGRH H P (rt := rt) rfl (hok i hi)
  have hsp : span.1 = true → span.2.1.WF ∧ span.2.2.1.WF ∧ (zf:ℝ)/f ≤ span.2.1.val ∧
      span.2.1.val ≤ span.2.2.1.val ∧ span.2.2.1.val ≤ (yf:ℝ)/f := by
    rw [hzv,hyv]; exact hspan
  have hsharp := linear_groupSharpCentreMass_certified hGRH (cutF := cutF) (k := k) (g := g)
    hm hN hK hf hdQ hz4' hzy' (hcap.trans (Nat.mul_le_mul_right f (by decide)))
    hsp bi po (fun i h => zero_lt_one.trans_le (B i (by have := Finset.mem_range.mp h; omega)).b_one)
    (fun i h => Hout i (by have := Finset.mem_range.mp h; omega))
  let score (i : ℕ) := groupSharpFromProfRounded (po i) f ends.1 ends.2 cutF span.2.2.2.1
  have hscore (i : ℕ) : groupProfileScore k c g f yf cutF (po i) = score i := by
    change (let (fq,lq) := ends; groupSharpFromProfRounded (po i) f fq lq cutF span.2.2.2.1) = score i
    unfold score
    rcases ends with ⟨fq,lq⟩
    rfl
  let factor (i : ℕ) := linearProfileScale i ^ 2 * (Real.log (N:ℝ)/bi i)
  let A (i : ℕ) := factor i * ((score i:ℝ)/(S18N:ℝ))
  have hbase : A 0 ≤ (score 0 : ℝ)/(S18N:ℝ) := by
    have hu := (B 0 (Nat.zero_le _)).norm
    have h1 : (shiftedProfileNorm a 0).to18Hi.toNat = S18N := rfl
    rw [h1,div_self S18N_real_pos.ne'] at hu
    exact (mul_le_mul_of_nonneg_right hu (div_nonneg (Nat.cast_nonneg _) S18N_real_pos.le)).trans_eq (one_mul _)
  have hrest (i : ℕ) (_hi : 1 ≤ i) (hik : i ≤ c.primeLogSteps) :
      A i ≤ (scaledProfileCentre f ends.1 ends.2 cutF span.2.2.2.1 (eval i):ℝ)/(S18N:ℝ) := by
    have hsum := mul_le_mul_of_nonneg_right (B i hik).norm (div_nonneg (Nat.cast_nonneg (score i)) S18N_real_pos.le)
    exact hsum.trans (exact_le_mulHiN _ _)
  have hs := linearCentre_weighted_le c eval c.primeLogSteps f ends.1 ends.2 cutF span.2.2.2.1 A hc
    hbDen hL (by simpa only [RatQ.val,Int.cast_natCast] using hhi) hK hbase hrest
  have hs' : ∑ i ∈ Finset.range (c.primeLogSteps+1),
      linearProfileCoeff c.primeLogSteps (Real.log (N:ℝ)) i *
      ((linearProfileScale i ^ 2 * (Real.log (N:ℝ)/bi i)) *
        ((groupProfileScore k c g f yf cutF (po i):ℝ)/S18N)) ≤ (ctr:ℝ)/S18N := by
    simpa only [hscore] using hs
  have hcut : (cutF:ℝ)/f = ((((g.cap-1)/3:ℕ):ℝ)/c.stepInv) := profileGrid_real _ hsi hf hdf
  rw [hcut] at hsharp
  refine ⟨hctrNN,?_⟩
  simpa only [hm,S18N_real_eq] using hsharp.trans (mul_le_mul_of_nonneg_right hs' (Real.exp_pos _).le)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
