import GBLinnikOuterActual

open Finset MeasureTheory Set Real
noncomputable section
namespace GBLinnikOuterCharges
open GBLinnikOddCirclePeriod GBLinnikOuterCoreTail GBLinnikOuterActual
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAbsolute
open GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikRevisedBudget
open GBLinnikStrictBudget GBLinnikStrictGroupOne GBLinnikSlabs
open GBLinnikFrozenAssembly GBLinnikPaperInterface GBLinnikCircle LinnikMajorIndex

/-- The three remaining actual charges. The last input includes clipped
minor excess and the low-range dyadic contribution. -/
def remainingWithAllowance (N : ℕ) (p : Record × Item) (dyadic Xm extra reduction : ℝ) : Prop :=
  let r := revise p
  let D := exactDelta p.2 N
  let L := D/(N:ℝ)
  let q := exactQ p.2 N
  let B := major q L
  let A := major 1 L
  let P := Ioc (-L) (1-L)
  let R := (3/4:ℝ)*N
  outsideCharge N r.degree q L B A ≤ (r.toBudget.exceptionalMajor+r.toBudget.remainingMajor+extra)*R ∧
  (E N P-Xm)/R ≤ r.toBudget.energy-reduction ∧
  -r.toBudget.cutoff*E N (P \ B) -
     (r.toBudget.exceptionalMinor+dyadic)*R ≤ J N r.degree (P \ B)

def remainingWithModel (N : ℕ) (p : Record × Item) (dyadic Xm : ℝ) : Prop :=
  remainingWithAllowance N p dyadic Xm 0 0

def remainingWithDyadic (N : ℕ) (p : Record × Item) (dyadic : ℝ) : Prop :=
  let D := exactDelta p.2 N
  let L := D/(N:ℝ)
  let q := exactQ p.2 N
  remainingWithModel N p dyadic (Menergy N q L (major q L))

def remaining (N : ℕ) (p : Record × Item) : Prop :=
  remainingWithDyadic N p (revise p).toBudget.dyadic

set_option maxHeartbeats 2000000 in
theorem charges_bound_with_allowance {dyadic Xm extra reduction : ℝ} {N : ℕ} (hN : baseN < N) (hE : Even N)
    {p : Record × Item} (hp : p.1 ∈ manuscriptTable) (hi : p.2 ∈ certifiedItems)
    (hSl : p.1.cell.L=slab N) (hn : p.1.cell.lo≤N) (hl : p.2.2.1.lo≤N) (hu : N≤p.2.2.1.hi)
    (hL₀ : 4≤slab N) (hDegree : (revise p).degree≤10)
    (hH : 0≤(revise p).toBudget.cutoff) (hH' : (revise p).toBudget.cutoff≤1)
    (hGRH : rightNonvanishing)
    (hModel : let D := exactDelta p.2 N; let L := D/(N:ℝ); let q := exactQ p.2 N
      Xm - fullTail N q D ≤ Menergy N q L (major q L))
    (hRemain : remainingWithAllowance N p dyadic Xm extra reduction) :
    let r := revise p
    ∃ e : ℝ, e≤r.toBudget.energy-reduction ∧
      1-(({r.toBudget with dyadic := dyadic} : Budget).analyticLoss e+extra)≤
        (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) := by
  intro r
  let D := exactDelta p.2 N
  let L := D/(N:ℝ)
  let q := exactQ p.2 N
  let B := major q L
  let A := major 1 L
  let P := Ioc (-L) (1-L)
  let R := (3/4:ℝ)*N
  let H := r.toBudget.cutoff
  let d := r.degree
  let w := weight N d
  let S := oddPrime N
  let M := model N q L
  let T := fullTail N q D
  let T₁ := coreTail N D
  have hR : 0<R := by
    have hh : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    exact mul_pos (by norm_num) hh
  obtain ⟨q0,q1,q2⟩ := exactQ_bounds p.2 hi hl hu
  obtain ⟨hL,hLu,hL10,hS⟩ := exact_radius_scales p.2 hi hl hu
  have hQ : 1≤q := by omega
  have hqcap : (q:ℝ) ≤ p.2.2.1.Q := by exact_mod_cast q2
  have hgeom : 8*L*(q:ℝ)^2 < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqcap 2)
      (by positivity : 0≤8*L)).trans_lt hS
  have hHf : 0≤H := hH
  have hH1 : H≤1 := hH'
  have hA : MeasurableSet A := measurable_major _ _
  have hB : MeasurableSet B := measurable_major _ _
  have hAB : A⊆B := major_mono hQ L
  have hBP : B⊆P := major_containment hL hgeom
  have hg (x : ℝ) : 0≤G N x ∧ G N x≤1 := by
    unfold G
    refine ⟨sq_nonneg _,?_⟩
    have h := pow_le_pow_left₀ (norm_nonneg (shiftSpectrum (slab N) x))
      (GBLinnikMinor.norm_shift _ hL₀ x) 2
    exact h.trans_eq (by norm_num)
  have hw (x : ℝ) : ‖w x‖≤1 := by
    simpa [w,weight,GBLinnikCombined.phase] using GBLinnikMainModel.phase_norm_le_one N d hN hDegree x
  have hwc : Continuous w := weight_cont N d
  have hF : IntegrableOn (f N d) P :=
    ((f_continuous N d).integrableOn_Icc (μ:=volume) (a:=-L) (b:=1-L)).mono_set Ioc_subset_Icc_self
  have hEF : IntegrableOn (fun t => G N t*‖S t‖^2) P := by
    have hc : Continuous S := by
      unfold S
      rw [show oddPrime N=primeSpectrum N GBLinnikMajorAnalyticCompactOddFrozen.oddPrimeLog
        from funext (GBLinnikMajorAnalyticCompactOddFrozen.oddPrime_spectrum N)]
      exact primeSpectrum_cont _ _
    have hG : Continuous (G N) := (shiftSpectrum_cont (slab N)).norm.pow 2
    exact ((hG.mul (hc.norm.pow 2)).integrableOn_Icc (μ:=volume) (a:=-L) (b:=1-L)).mono_set
      Ioc_subset_Icc_self
  have hEE := norm_difference_int (N:=N) hL hgeom
  have hBB := model_weight_integrable (N:=N) hL hgeom w hwc
  have hMajor := major_bound (S:=S) (M:=M) (w:=w) (g:=G N) (A:=A) (B:=B) (H:=H)
    hHf hA hB hAB (hF.mono_set hBP).re (hEF.mono_set hBP) hEE
    ((hBB.mono_set hAB).re.congr_fun (fun x _ => by
      change (w x * M x^2).re = (M x^2 * w x).re
      rw [mul_comm]) hA)
    ((norm_model_integrable (N:=N) hL hgeom w hwc).mono_set sdiff_subset)
    (model_energy_int hL hgeom) (fun x _ => hw x) (fun x _ => hg x) hH1
  have hTail : T₁≤T := core_le_full hQ (hL10.trans (by norm_num))
  let e := (E N P-Xm)/R
  have hO : outsideCharge N d q L B A ≤ (r.toBudget.exceptionalMajor+r.toBudget.remainingMajor+extra)*R :=
    hRemain.1
  have hE' : e≤r.toBudget.energy-reduction := hRemain.2.1
  have hMin : -H*E N (P \ B)-(r.toBudget.exceptionalMinor+dyadic)*R≤J N d (P \ B) :=
    hRemain.2.2
  -- The remaining step feeds already verified row/core replacements into this
  -- exact signed split. It is supplied below instead of making a numerical claim.
  have he : H*(E N P-Xm)=H*e*R := by
    unfold e
    field_simp
  have hES : E N B+E N (P \ B)=E N P := split_set hB hBP _ hEF
  have hJS : J N d B+J N d (P \ B)=J N d P := split_set hB hBP _ hF.re
  have hErr := major_absolute p.2 hi hl hu hGRH
  change (∫ t in B, ‖S t^2-M t^2‖)/R+T/R≤(p.2.2.2.2.1:ℝ) at hErr
  rw [← add_div] at hErr
  have hRaw := (div_le_iff₀ hR).1 hErr
  have hErr1 := core_absolute p.2 hi hl hu hGRH
  change (∫ t in A, ‖S t^2-(model N 1 L t)^2‖)/R+T₁/R≤(p.2.2.2.2.2:ℝ) at hErr1
  rw [← add_div] at hErr1
  have hRaw1 := (div_le_iff₀ hR).1 hErr1
  have hSame (t : ℝ) (ht : t∈A) : M t = model N 1 L t :=
    core_same_model hQ hL hgeom ht
  have hErrA : (∫ t in A, ‖S t^2-M t^2‖)+T₁ ≤ (p.2.2.2.2.2:ℝ)*R := by
    rw [setIntegral_congr_fun hA (fun t ht => by rw [hSame t ht])]
    exact hRaw1
  have hCoreS : 8*(D/(N:ℝ))<1 := by linarith
  have hW : circleWeight N p.1.cell.L p.1.degree = w := by
    rw [hSl]
    rfl
  have hCore := core_lower hp hn hE hL (hL10.trans (by norm_num)) hCoreS hR
    (by rw [hW]; exact hwc) (by rw [hW]; exact hw)
  rw [hW] at hCore
  have hCore' : (1-((p.1.shiftLoss+shiftExtra:ℚ):ℝ))*R-T₁ ≤
       ∫ t in A, (M t^2*w t).re := by
    refine hCore.trans_eq ?_
    change (∫ t in A, w t * model N 1 L t^2).re = ∫ t in A, (M t^2*w t).re
    have hI : IntegrableOn (fun t => w t * model N 1 L t^2) A :=
      (hBB.mono_set hAB).congr_fun (fun t ht => by
        change w t * M t^2 = w t * model N 1 L t^2
        rw [hSame t ht]) hA
    calc
      _ = ∫ t in A, (w t * model N 1 L t^2).re := (integral_re hI).symm
      _ = _ := setIntegral_congr_fun hA (fun t ht => by rw [hSame t ht,mul_comm])
  have hAll : (1-(r.toBudget.shiftLoss+r.toBudget.exceptionalMajor+r.toBudget.remainingMajor+
      extra+H*e+r.toBudget.exceptionalMinor+r.toBudget.majorAll+H*r.toBudget.majorOne+dyadic))*R
        ≤ J N d P := by
    have hh := mul_le_mul_of_nonneg_left hErrA hHf
    change (∫ t in A, (M t^2*w t).re)-outsideCharge N d q L B A+
      H*Menergy N q L B-(∫ t in B, ‖S t^2-M t^2‖)-
      H*(∫ t in A, ‖S t^2-M t^2‖) ≤ J N d B+H*E N B at hMajor
    have he1 := congrArg (fun x : ℝ => H*x) hES
    simp only [mul_add] at he1
    have heM : H*E N P-H*Xm=H*e*R := by rw [← mul_sub,he]
    have hMT : Xm-T≤Menergy N q L B := hModel
    have hMT' := mul_le_mul_of_nonneg_left hMT hHf
    have he2 : H*E N P-H*Menergy N q L B≤H*e*R+H*T := by
      linarith only [heM,hMT']
    have hTail2 : T₁+H*T≤T+H*T₁ := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hH1) (sub_nonneg.mpr hTail)]
    have hShift : (r.toBudget.shiftLoss:ℝ) = ((p.1.shiftLoss+shiftExtra:ℚ):ℝ) := rfl
    have hAall : r.toBudget.majorAll = (p.2.2.2.2.1:ℝ) := rfl
    have hAone : r.toBudget.majorOne = (p.2.2.2.2.2:ℝ) := rfl
    rw [hShift,hAall,hAone]
    linarith only [hMajor,hO,hMin,hCore',hTail2,hRaw,hh,he1,he2,hJS]
  refine ⟨e,hE',?_⟩
  have hZ : J N d P = (∫ t in (0:ℝ)..1, f N d t).re := by
    unfold J
    calc
      _ = (∫ t in P, f N d t).re := integral_re hF
      _ = _ := congrArg Complex.re (same_period N d L)
  rw [hZ] at hAll
  have hz := (le_div_iff₀ hR).2 hAll
  have hN₂ := twoE2_eq hN
  change _≤(∫ t in (0:ℝ)..1, f N d t).re/(2*E2 N)
  rw [hN₂]
  unfold Budget.analyticLoss
  convert hz using 1 <;> ring

theorem charges_bound_with_model {dyadic Xm : ℝ} {N : ℕ} (hN : baseN < N) (hE : Even N)
    {p : Record × Item} (hp : p.1 ∈ manuscriptTable) (hi : p.2 ∈ certifiedItems)
    (hSl : p.1.cell.L=slab N) (hn : p.1.cell.lo≤N) (hl : p.2.2.1.lo≤N) (hu : N≤p.2.2.1.hi)
    (hL₀ : 4≤slab N) (hDegree : (revise p).degree≤10)
    (hH : 0≤(revise p).toBudget.cutoff) (hH' : (revise p).toBudget.cutoff≤1)
    (hGRH : rightNonvanishing)
    (hModel : let D := exactDelta p.2 N; let L := D/(N:ℝ); let q := exactQ p.2 N
      Xm - fullTail N q D ≤ Menergy N q L (major q L))
    (hRemain : remainingWithModel N p dyadic Xm) :
    let r := revise p
    ∃ e : ℝ, e≤r.toBudget.energy ∧
      1-({r.toBudget with dyadic := dyadic} : Budget).analyticLoss e≤
        (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) := by
  have h := charges_bound_with_allowance hN hE hp hi hSl hn hl hu hL₀ hDegree hH hH' hGRH
    hModel hRemain
  dsimp only at h ⊢
  simpa only [add_zero,sub_zero] using h


theorem charges_bound_with_dyadic {dyadic : ℝ} {N : ℕ} (hN : baseN < N) (hE : Even N)
    {p : Record × Item} (hp : p.1 ∈ manuscriptTable) (hi : p.2 ∈ certifiedItems)
    (hSl : p.1.cell.L=slab N) (hn : p.1.cell.lo≤N) (hl : p.2.2.1.lo≤N) (hu : N≤p.2.2.1.hi)
    (hL₀ : 4≤slab N) (hDegree : (revise p).degree≤10)
    (hH : 0≤(revise p).toBudget.cutoff) (hH' : (revise p).toBudget.cutoff≤1)
    (hGRH : rightNonvanishing) (hRemain : remainingWithDyadic N p dyadic) :
    let r := revise p
    ∃ e : ℝ, e≤r.toBudget.energy ∧
      1-({r.toBudget with dyadic := dyadic} : Budget).analyticLoss e≤
        (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) := by
  refine charges_bound_with_model hN hE hp hi hSl hn hl hu hL₀ hDegree hH hH' hGRH ?_ hRemain
  dsimp only
  obtain ⟨q0,q1,q2⟩ := exactQ_bounds p.2 hi hl hu
  obtain ⟨hL,hLu,hL10,hS⟩ := exact_radius_scales p.2 hi hl hu
  have hQ : 1 ≤ exactQ p.2 N := by omega
  have ht := core_le_full hQ (hL10.trans (by norm_num : (1/10:ℝ)≤1/2))
  have ht₀ : 0≤coreTail N (exactDelta p.2 N) := by
    unfold coreTail
    exact mul_nonneg (by norm_num) (tail_nonneg (hL10.trans (by norm_num)) _)
  linarith only [ht,ht₀]


theorem charges_bound {N : ℕ} (hN : baseN < N) (hE : Even N)
    {p : Record × Item} (hp : p.1 ∈ manuscriptTable) (hi : p.2 ∈ certifiedItems)
    (hSl : p.1.cell.L=slab N) (hn : p.1.cell.lo≤N) (hl : p.2.2.1.lo≤N) (hu : N≤p.2.2.1.hi)
    (hL₀ : 4≤slab N) (hDegree : (revise p).degree≤10)
    (hH : 0≤(revise p).toBudget.cutoff) (hH' : (revise p).toBudget.cutoff≤1)
    (hGRH : rightNonvanishing) (hRemain : remaining N p) :
    let r := revise p
    ∃ e : ℝ, e≤r.toBudget.energy ∧
      1-r.toBudget.analyticLoss e≤
        (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) :=
  charges_bound_with_dyadic hN hE hp hi hSl hn hl hu hL₀ hDegree hH hH' hGRH hRemain

#print axioms charges_bound_with_allowance
#print axioms charges_bound_with_model
#print axioms charges_bound_with_dyadic
#print axioms charges_bound
end GBLinnikOuterCharges
