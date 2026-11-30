import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Conjectures.Goldbach.FrontierMedcoreGallagherBand
import Conjectures.Goldbach.FrontierMedcoreModelFloor
import Mathlib
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-- A concrete cutoff instance for baseline declarations whose source was
checked under a global cutoff variable. -/
private theorem sharpNominalCutoff_bounds (X : ℕ) (hX : 2^200≤4*X) :
    let x := (((4*X:ℕ):ℝ))
    let y := x^(41/200:ℝ)
    x^(203/1000:ℝ)≤2*(⌊y⌋₊:ℝ) ∧ x^(1/5:ℝ)≤(⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ)≤y := by
  intro x y
  have hXr : (2:ℝ)^200≤x := by
    change (2:ℝ)^200≤((4*X:ℕ):ℝ)
    exact_mod_cast hX
  have hx1 : 1≤x := (show (1:ℝ)≤(2:ℝ)^200 by norm_num).trans hXr
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤(2:ℝ)^200) hXr
    (by norm_num : (0:ℝ)≤1/200)
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at ha
  norm_num at ha
  have hm : 2*x^(1/5:ℝ)≤y := calc
    _ ≤ x^(1/200:ℝ)*x^(1/5:ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [←Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0≤y := Real.rpow_nonneg hx0.le _
  have h1 : 1≤x^(1/5:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊:ℝ)+1 := Nat.lt_floor_add_one y
  have hpow : x^(203/1000:ℝ)≤y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_,?_,Nat.floor_le hy0⟩
  · linarith only [hfloor,hm,h1]
  · linarith only [hfloor,hm,h1]

private noncomputable def sharpNominalCutoff : GoldbachMajorCutoff where
  value X := ⌊((4*X:ℕ):ℝ)^(41/200:ℝ)⌋₊
  lower X hX := (sharpNominalCutoff_bounds X hX).1
  principalLower X hX := (sharpNominalCutoff_bounds X hX).2.1
  upper X hX := (sharpNominalCutoff_bounds X hX).2.2


noncomputable local instance : GoldbachMajorCutoff := sharpNominalCutoff

namespace GoldbachCoprimeNarrow

open Set

private noncomputable def radius (n q : ℕ) (W : ℝ) : ℝ := W/((q:ℝ)*(n:ℝ))

private def arc (n q a : ℕ) (W : ℝ) : Set ℝ :=
  {t | |t-(a:ℝ)/q| ≤ radius n q W}

private def arcs (n Q : ℕ) (W : ℝ) (adm : ℕ → Prop) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ adm q ∧ t ∈ arc n q a W}

private theorem arc_width_mono {n q a : ℕ} {W V : ℝ} (h : W ≤ V) :
    arc n q a W ⊆ arc n q a V :=
  fun _ ht => ht.trans (div_le_div_of_nonneg_right h (by positivity))

private theorem arc_spacing {q a r b : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a.Coprime q) (hb : b.Coprime r) (hne : (q,a) ≠ (r,b)) :
    1/((q:ℝ)*(r:ℝ)) ≤ |(a:ℝ)/q-(b:ℝ)/r| := by
  have hqr : 0 < (q:ℝ)*(r:ℝ) := by positivity
  have hcross : a*r ≠ b*q := by
    intro h
    have h₁ : q ∣ r := ha.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left q b)
    have h₂ : r ∣ q := hb.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left r a)
    have he : q=r := Nat.dvd_antisymm h₁ h₂
    subst r
    exact hne (by simp [Nat.eq_of_mul_eq_mul_right hq h])
  let k : ℤ := (a:ℤ)*r-(b:ℤ)*q
  have hk : k≠0 := by
    intro hz
    apply hcross
    exact_mod_cast (sub_eq_zero.mp hz)
  have h : (a:ℝ)/q-(b:ℝ)/r=(k:ℝ)/((q:ℝ)*(r:ℝ)) := by
    dsimp [k]
    push_cast
    field_simp
  rw [h,abs_div,abs_of_pos hqr]
  apply div_le_div_of_nonneg_right _ hqr.le
  rcases lt_or_gt_of_ne hk with hn | hp
  · have hc : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hc : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [abs_of_nonneg (by linarith)]
    exact hc

private theorem arc_unique {n Q q a r b : ℕ} {V t : ℝ} (hV : 0 ≤ V)
    (hn : 2*(Q:ℝ)*V < n) (hq : 1 ≤ q) (hr : 1 ≤ r) (hqQ : q ≤ Q) (hrQ : r ≤ Q)
    (ha : a.Coprime q) (hb : b.Coprime r) (htq : t ∈ arc n q a V) (htr : t ∈ arc n r b V) :
    (q,a) = (r,b) := by
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hsmall : radius n q V+radius n r V < 1/((q:ℝ)*(r:ℝ)) := by
    have hB : ((q:ℝ)+(r:ℝ))*V < n := by
      have h₁ : (q:ℝ) ≤ Q := Nat.cast_le.mpr hqQ
      have h₂ : (r:ℝ) ≤ Q := Nat.cast_le.mpr hrQ
      exact (mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂] : (q:ℝ)+r ≤ 2*(Q:ℝ)) hV).trans_lt hn
    apply (mul_lt_mul_iff_of_pos_right (show 0 < (q:ℝ)*(r:ℝ)*(n:ℝ) by positivity)).mp
    unfold radius
    convert hB using 1 <;> field_simp <;> ring
  by_contra hne
  rw [arc,mem_ofPred_eq,abs_sub_comm] at htq
  change |t-(b:ℝ)/r| ≤ radius n r V at htr
  have hsum := (abs_sub_le ((a:ℝ)/q) t ((b:ℝ)/r)).trans (add_le_add htq htr)
  exact (not_lt_of_ge ((arc_spacing hq hr ha hb hne).trans hsum)) hsmall

private theorem coprimeNarrow_mask_eq {n L Q : ℕ} {U W V : ℝ}
    (hLQ : L ≤ Q) (hU : U ≤ V) (hW : W ≤ V) (hV : 0 ≤ V) (hSep : 2*(Q:ℝ)*V < n) :
    (((arcs n Q V (fun _ => True) \ arcs n L U (fun _ => True)) \
      (arcs n L V (fun _ => True) \ arcs n L U (fun _ => True))) ∩
        arcs n Q W (fun _ => True) ∩ arcs n Q W (fun q => q.Coprime n)) =
      arcs n Q W (fun q => L < q ∧ q.Coprime n) := by
  ext t
  constructor
  · rintro ⟨⟨⟨⟨_,hNarrow⟩,hShell⟩,_⟩,⟨q,a,hq,hqQ,ha,hc,hN,hArc⟩⟩
    refine ⟨q,a,hq,hqQ,ha,hc,⟨?_ ,hN⟩,hArc⟩
    apply lt_of_not_ge
    intro hqL
    exact hShell ⟨⟨q,a,hq,hqL,ha,hc,trivial,arc_width_mono hW hArc⟩,hNarrow⟩
  · rintro ⟨q,a,hq,hqQ,ha,hc,⟨hqL,hCN⟩,hArc⟩
    have hWide := arc_width_mono hW hArc
    have hNo {X : ℝ} (hX : X ≤ V) : t ∉ arcs n L X (fun _ => True) := by
      rintro ⟨r,b,hr,hrL,hb,hbc,_,hR⟩
      have he := arc_unique hV hSep hq hr hqQ (hrL.trans hLQ) hc hbc hWide (arc_width_mono hX hR)
      exact (not_le_of_gt hqL) ((Prod.mk.inj he).1 ▸ hrL)
    have hNoV := hNo (X:=V) le_rfl
    have hNoU := hNo hU
    exact ⟨⟨⟨⟨⟨q,a,hq,hqQ,ha,hc,trivial,hWide⟩,hNoU⟩,fun z => hNoV z.1⟩,
      ⟨q,a,hq,hqQ,ha,hc,trivial,hArc⟩⟩,⟨q,a,hq,hqQ,ha,hc,hCN,hArc⟩⟩

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Set Finset MeasureTheory
open scoped Interval

private abbrev ArcIndex := Σ _q : ℕ, ℕ

private def arcIndices (n L Q : ℕ) : Finset ArcIndex :=
  ((Finset.Ioc L Q).filter (fun q => q.Coprime n)).sigma
    (fun q => (range (q+1)).filter (fun a => a.Coprime q))

private theorem arcIndices_mem {n L Q : ℕ} {i : ArcIndex} :
    i∈arcIndices n L Q ↔ L < i.1 ∧ i.1 ≤ Q ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1 ∧ i.1.Coprime n := by
  simp only [arcIndices,mem_sigma,mem_filter,Finset.mem_Ioc,Finset.mem_range,Nat.lt_succ_iff]
  tauto

private theorem arc_eq_Icc (n q a : ℕ) (W : ℝ) :
    arc n q a W = Icc ((a:ℝ)/q-radius n q W) ((a:ℝ)/q+radius n q W) := by
  ext t
  change |t-(a:ℝ)/q| ≤ radius n q W ↔ _ ∧ _
  rw [abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

private theorem arc_subset_circle {n q a : ℕ} {W : ℝ}
    (hq : 1<q) (ha : a≤q) (hc : a.Coprime q) (hW : W<(n:ℝ))
    (hW₀ : 0≤W) : arc n q a W ⊆ Ioc (0:ℝ) 1 := by
  have hna : 0 < (n:ℝ) := hW₀.trans_lt hW
  have hqR : 0 < (q:ℝ) := by exact_mod_cast (show 0<q from by omega)
  have h₁ : 0<a := by
    by_contra! hn
    have hz : a=0 := by omega
    have he : q=1 := by simpa only [hz,Nat.coprime_zero_left] using hc
    omega
  have h₂ : a<q := by
    by_contra! hn
    have hz : a=q := le_antisymm ha hn
    have he : q=1 := by simpa [hz,Nat.Coprime] using hc
    omega
  have hrad : radius n q W < 1/(q:ℝ) := by
    unfold radius
    apply (div_lt_div_iff₀ (mul_pos hqR hna) hqR).2
    nlinarith only [hW,hqR]
  have h₁' : (1:ℝ) ≤ a := by exact_mod_cast h₁
  have h₂' : (a:ℝ)+1 ≤ q := by exact_mod_cast (show a+1≤q by omega)
  have hL := div_le_div_of_nonneg_right h₁' hqR.le
  have hR := div_le_div_of_nonneg_right h₂' hqR.le
  rw [add_div,div_self hqR.ne'] at hR
  intro t ht
  rw [arc_eq_Icc] at ht
  exact ⟨by linarith only [ht.1,hL,hrad],by linarith only [ht.2,hR,hrad]⟩

private theorem arc_selected_iff {n L Q : ℕ} {W t : ℝ} :
    t∈arcs n Q W (fun q => L<q ∧ q.Coprime n) ↔
      ∃ i∈arcIndices n L Q,t∈arc n i.1 i.2 W := by
  constructor
  · rintro ⟨q,a,hq,hQ,ha,hc,⟨hL,hN⟩,hT⟩
    exact ⟨⟨q,a⟩,arcIndices_mem.mpr ⟨hL,hQ,ha,hc,hN⟩,hT⟩
  · rintro ⟨i,hi,hT⟩
    obtain ⟨hL,hQ,ha,hc,hN⟩ := arcIndices_mem.mp hi
    exact ⟨i.1,i.2,by omega,hQ,ha,hc,⟨hL,hN⟩,hT⟩

private theorem arc_interval_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n L Q : ℕ} {W : ℝ} (hL : 1≤L) (hW : 0≤W)
    (hWN : W < n) (hSep : 2*(Q:ℝ)*W < n) {f : ℝ → E} (hf : Continuous f) :
    (∫ t in (0:ℝ)..1,(arcs n Q W (fun q => L<q ∧ q.Coprime n)).indicator f t) =
      ∑ i ∈ arcIndices n L Q,
        ∫ t in (i.2:ℝ)/i.1-radius n i.1 W..(i.2:ℝ)/i.1+radius n i.1 W, f t := by
  classical
  have hPoint (t : ℝ) : (arcs n Q W (fun q => L<q ∧ q.Coprime n)).indicator f t =
      ∑ i ∈ arcIndices n L Q,(arc n i.1 i.2 W).indicator f t := by
    by_cases h : t∈arcs n Q W (fun q => L<q ∧ q.Coprime n)
    · obtain ⟨i,hi,hTi⟩ := arc_selected_iff.mp h
      rw [indicator_of_mem h,sum_eq_single_of_mem i hi,indicator_of_mem hTi]
      intro j hj hne
      apply indicator_of_notMem
      intro hTj
      obtain ⟨hiL,hiQ,_,hiC,_⟩ := arcIndices_mem.mp hi
      obtain ⟨hjL,hjQ,_,hjC,_⟩ := arcIndices_mem.mp hj
      have he := arc_unique hW hSep (by omega) (by omega) hjQ hiQ hjC hiC hTj hTi
      obtain ⟨jQ,jA⟩ := j
      obtain ⟨iQ,iA⟩ := i
      rcases Prod.mk.inj he with ⟨rfl,rfl⟩
      exact hne rfl
    · rw [indicator_of_notMem h]
      symm
      exact sum_eq_zero (fun i hi => indicator_of_notMem
        (fun hTi => h (arc_selected_iff.mpr ⟨i,hi,hTi⟩)) _)
  have hM (i : ArcIndex) : MeasurableSet (arc n i.1 i.2 W) := by rw [arc_eq_Icc]; exact measurableSet_Icc
  have hi (i : ArcIndex) : IntervalIntegrable ((arc n i.1 i.2 W).indicator f) volume 0 1 :=
    ⟨(hf.intervalIntegrable 0 1).1.indicator (hM i),(hf.intervalIntegrable 0 1).2.indicator (hM i)⟩
  simp_rw [hPoint]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  apply sum_congr rfl
  intro i hi'
  obtain ⟨hiL,_,hia,hiC,_⟩ := arcIndices_mem.mp hi'
  have hs := arc_subset_circle (by omega : 1 < i.1) hia hiC hWN hW
  have hRad : 0≤radius n i.1 W := by unfold radius; positivity
  rw [intervalIntegral.integral_of_le zero_le_one,integral_indicator (hM i),
    Measure.restrict_restrict (hM i),inter_eq_left.mpr hs,
    arc_eq_Icc,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith)]

end GoldbachCoprimeNarrow
namespace GoldbachCoprimeNarrow

open Set Filter
open scoped Topology

private def coprimeLower (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2
private noncomputable def coprimeUpper (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
private def coprimeWideHeight (n Q : ℕ) : ℕ := 256*Q*coprimeLower n
private noncomputable def coprimeNarrowHeight (n : ℕ) : ℝ := (coprimeLower n:ℝ)*(n:ℝ)^(1/6:ℝ)

private theorem coprime_binaryLog_le (n : ℕ) (hn : 2≤n) :
    (Nat.log 2 (n+2):ℝ)≤4*Real.log (n:ℝ) := by
  let h := Nat.log 2 (n+2)
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hp : (2:ℝ)^h≤((n+2:ℕ):ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2≠0)
  have hlogL := Real.log_le_log (by positivity : 0<(2:ℝ)^h)
    (hp.trans (by push_cast; linarith : ((n+2:ℕ):ℝ)≤2*(n:ℝ)))
  rw [Real.log_pow,Real.log_mul (by norm_num) hn0.ne'] at hlogL
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : 0<(2:ℝ))
    norm_num at hh
    exact hh
  have hlogN := Real.log_le_log (by norm_num : 0<(2:ℝ)) hn2
  have hh := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α:=ℝ) h)
  change (h:ℝ)≤_
  linarith only [hh,hlogL,hlogN]

private theorem coprimeNarrow_scales_eventually :
    ∀ᶠ n : ℕ in atTop, let L := coprimeLower n
      let Q := coprimeUpper n
      let V : ℝ := coprimeWideHeight n Q
      let W := coprimeNarrowHeight n
      1≤L ∧ L≤Q ∧ (L:ℝ)≤V ∧ 0≤W ∧ W≤V ∧ V<(n:ℝ) ∧
        2*(Q:ℝ)*V < (n:ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hSmall := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/3)).bound
    (show (0:ℝ)<1/16384 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),hNat.eventually hSmall] with n hn hSmall
  let X : ℝ := n
  let L := coprimeLower n
  let Q := coprimeUpper n
  let V : ℝ := coprimeWideHeight n Q
  let W := coprimeNarrowHeight n
  have hX : 1≤X := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1≤n by omega)
  have hX₀ : 0<X := zero_lt_one.trans_le hX
  have hlogs : (Real.log X)^2 ≤ (1/16384:ℝ)*X^(1/3:ℝ) := by
    change ‖(Real.log X)^(2:ℝ)‖ ≤ (1/16384:ℝ)*‖X^(1/3:ℝ)‖ at hSmall
    simpa only [Real.rpow_ofNat,Real.norm_of_nonneg (sq_nonneg (Real.log X)),
      Real.norm_of_nonneg (Real.rpow_nonneg hX₀.le _)] using hSmall
  have hL₀ : 1≤L := by
    have hl : 0<Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
    exact Nat.succ_le_of_lt (pow_pos hl 2)
  have hLn : (L:ℝ) ≤ 16*(Real.log X)^2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+2))) (coprime_binaryLog_le n hn) 2
    simpa only [L,coprimeLower,Nat.cast_pow,mul_pow,show (4:ℝ)^2=16 by norm_num] using h
  have hUp : (Q:ℝ) ≤ X^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hQ₀ : 1≤Q := Nat.le_floor (by simpa using Real.one_le_rpow hX (by norm_num : (0:ℝ)≤1/3))
  have hQu : X^(1/3:ℝ) ≤ 2*(Q:ℝ) := by
    have h := Nat.lt_floor_add_one (X^(1/3:ℝ))
    have hQ : (1:ℝ)≤Q := by exact_mod_cast hQ₀
    change X^(1/3:ℝ) < (Q:ℝ)+1 at h
    linarith only [h,hQ]
  have hLQ : L≤Q := by
    have hcQ : (L:ℝ) ≤ (Q:ℝ) := by
      linarith only [hLn,hlogs,hQu,Real.rpow_nonneg hX₀.le (1/3:ℝ)]
    exact_mod_cast hcQ
  have hV : V=256*(Q:ℝ)*L := by dsimp [V,coprimeWideHeight]; push_cast; rfl
  have hQ₁ : (1:ℝ)≤Q := by exact_mod_cast hQ₀
  have hLV : (L:ℝ)≤V := by
    rw [hV]
    nlinarith only [mul_le_mul_of_nonneg_right hQ₁ (Nat.cast_nonneg (α:=ℝ) L)]
  have hWV : W≤V := by
    have hh : X^(1/6:ℝ) ≤ X^(1/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    have hu : X^(1/6:ℝ)≤256*(Q:ℝ) := hh.trans (hQu.trans (by linarith only [hQ₁]))
    rw [hV]
    dsimp [W,coprimeNarrowHeight]
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) L)]
  have hE : X^(1/3:ℝ)*X^(1/3:ℝ)*X^(1/3:ℝ)=X := by
    rw [← Real.rpow_add hX₀,← Real.rpow_add hX₀,show (1/3:ℝ)+1/3+1/3=1 by norm_num,Real.rpow_one]
  have hSep : 2*(Q:ℝ)*V<X := by
    rw [hV]
    calc
      _ ≤ 8192*(X^(1/3:ℝ)*X^(1/3:ℝ))*(Real.log X)^2 := by
        have he : 2*(Q:ℝ)*(256*(Q:ℝ)*(L:ℝ)) = 512*((Q:ℝ)*(Q:ℝ))*(L:ℝ) := by ring
        rw [he]
        calc
          _ ≤ 512*(X^(1/3:ℝ)*X^(1/3:ℝ))*(16*(Real.log X)^2) := by gcongr
          _ = _ := by ring
      _ ≤ X/2 := by
        have h := mul_le_mul_of_nonneg_left hlogs (show 0≤8192*(X^(1/3:ℝ)*X^(1/3:ℝ)) by positivity)
        linarith only [h,hE]
      _ < _ := by linarith only [hX₀]
  have hVN : V<X := by
    have hv0 : 0≤V := (Nat.cast_nonneg (α:=ℝ) L).trans hLV
    have h := mul_le_mul_of_nonneg_right hQ₁ hv0
    nlinarith only [h,hSep,hv0]
  exact ⟨hL₀,hLQ,hLV,by dsimp [W,coprimeNarrowHeight]; positivity,hWV,hVN,hSep⟩

end GoldbachCoprimeNarrow
namespace GoldbachCoprimeNarrow

open Finset Filter MeasureTheory GoldbachMajorArc GoldbachBDH
open scoped Interval Topology

private noncomputable def coprimeActualBand (n A B : ℕ) (W : ℝ) : ℂ :=
  ∑ q ∈ (Finset.Ioc A B).filter (fun q => q.Coprime n),
    ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
      ∫ t in (a:ℝ)/q-radius n q W..(a:ℝ)/q+radius n q W,
        (primeSum n t)^2*phase (-(n:ℝ)*t)

private theorem coprimeNumerators_eq {q : ℕ} (hq : 1<q) :
    (Finset.range (q+1)).filter (fun a => a.Coprime q) = num q := by
  ext a
  simp only [num,mem_filter,mem_range]
  constructor
  · rintro ⟨ha,hc⟩
    have hn : a≠q := by
      intro h
      subst a
      have h1 : q=1 := by simpa [Nat.Coprime] using hc
      omega
    exact ⟨by omega,hc⟩
  · rintro ⟨ha,hc⟩
    exact ⟨ha.trans (Nat.lt_succ_self q),hc⟩

private theorem coprimeActualBand_norm_le (n A B : ℕ) {W : ℝ} (hn : 2≤n)
    (hA : 1≤A) (hB : 0<B) (hBn : B^2≤n) (hW : 0≤W) :
    ‖coprimeActualBand n A B W‖ ≤ 18*(n:ℝ)*W*Real.log (n:ℝ)/(A:ℝ) := by
  let R := W/((A:ℝ)*(n:ℝ))
  let F (q a : ℕ) (s : ℝ) := ‖primeSum n (s+(a:ℝ)/q)‖^2
  let J (q a : ℕ) := ∫ s in -R..R,F q a s
  let S := (Finset.Ioc A B).filter (fun q => q.Coprime n)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hN₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have hA₀ : 0 < (A:ℝ) := by exact_mod_cast (show 0<A from hA)
  have hR : 0≤R := by unfold R; positivity
  have hF (q a : ℕ) : Continuous (F q a) := by unfold F primeSum phase; fun_prop
  have hJ (q a : ℕ) : 0≤J q a :=
    intervalIntegral.integral_nonneg (neg_le_self hR) (fun t _ => sq_nonneg _)
  have hs (q : ℕ) (hq : q∈S) :
      1<q ∧ q∈Finset.Icc 1 B := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    exact ⟨hA.trans_lt h₁,Finset.mem_Icc.mpr ⟨hA.trans h₁.le,h₂⟩⟩
  have hpt (q : ℕ) (hq : q∈S) (a : ℕ) :
      ‖∫ t in (a:ℝ)/q-radius n q W..(a:ℝ)/q+radius n q W,
        (primeSum n t)^2*phase (-(n:ℝ)*t)‖ ≤ J q a := by
    let r := radius n q W
    let c := (a:ℝ)/q
    let f (t : ℝ) := (primeSum n t)^2*phase (-(n:ℝ)*t)
    have hr₀ : 0≤r := by unfold r radius; positivity
    have hrR : r≤R := by
      unfold r radius R
      apply div_le_div_of_nonneg_left hW (mul_pos hA₀ hN₀)
      apply mul_le_mul_of_nonneg_right _ hN₀.le
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1.le
    change ‖∫ t in c-r..c+r,f t‖ ≤ _
    have he : (∫ t in c-r..c+r,f t) = ∫ t in -r..r,f (t+c) := by
      symm
      simpa only [sub_eq_add_neg,add_comm] using
        intervalIntegral.integral_comp_add_right (a:=-r) (b:=r) f c
    rw [he]
    refine (intervalIntegral.norm_integral_le_integral_norm (neg_le_self hr₀)).trans ?_
    have hNorm (t : ℝ) : ‖f (t+c)‖ = F q a t := by
      unfold f F c
      rw [norm_mul,norm_pow,bandPhase_norm,mul_one]
    simp only [hNorm]
    exact intervalIntegral.integral_mono_interval (neg_le_neg hrR) (neg_le_self hr₀) hrR
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) ((hF q a).intervalIntegrable ..)
  have hJs : (∑ q ∈ S,∑ a ∈ num q,J q a) ≤
      2*R*(((n:ℝ)+1+(B:ℝ)^2)*weightEnergy n) := by
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 B,∑ a ∈ num q,J q a :=
        sum_le_sum_of_subset_of_nonneg (fun q hq => (hs q hq).2)
          (fun q _ _ => sum_nonneg fun a _ => hJ q a)
      _ = ∫ t in -R..R,∑ q ∈ Finset.Icc 1 B,∑ a ∈ num q,F q a t := by
        rw [intervalIntegral.integral_finsetSum]
        · apply sum_congr rfl
          intro q _
          rw [intervalIntegral.integral_finsetSum (fun a _ => (hF q a).intervalIntegrable ..)]
        · exact fun q _ => (continuous_finsetSum _ fun a _ => hF q a).intervalIntegrable ..
      _ ≤ ∫ (_ : ℝ) in -R..R,(((n:ℝ)+1+(B:ℝ)^2)*weightEnergy n) :=
        intervalIntegral.integral_mono (neg_le_self hR)
          ((continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ => hF q a).intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..) (shifted_spectrum n B hB)
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  have hBr : (B:ℝ)^2 ≤ n := by exact_mod_cast hBn
  have hLog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn'
  have hEnergy : weightEnergy n ≤ 3*(n:ℝ)*Real.log (n:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    have hh : Real.log (4:ℝ)≤3 := by norm_num at h ⊢; exact h
    exact (energy_bound n (by omega)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hN₀.le) hLog)
  have hWeight : 0≤weightEnergy n := sum_nonneg (fun _ _ => sq_nonneg _)
  change ‖_‖ ≤ 18*(n:ℝ)*W*Real.log (n:ℝ)/(A:ℝ)
  unfold coprimeActualBand
  refine (norm_sum_le ..).trans ((sum_le_sum (fun q hq => (norm_sum_le ..).trans
    (sum_le_sum (fun a _ => hpt q hq a)))).trans ?_)
  have hReduce :
      (∑ q ∈ S,∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),J q a) =
        ∑ q ∈ S,∑ a ∈ num q,J q a :=
    sum_congr rfl (fun q hq => by rw [coprimeNumerators_eq (hs q hq).1])
  change (∑ q ∈ S,∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),J q a)≤_
  rw [hReduce]
  refine hJs.trans ?_
  calc
    _ ≤ 2*R*((3*(n:ℝ))*(3*(n:ℝ)*Real.log (n:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hBr,hn']) hEnergy hWeight (by positivity))
        (by positivity)
    _ = _ := by unfold R; field_simp; ring

end GoldbachCoprimeNarrow
namespace GoldbachCoprimeNarrow

open Finset Filter MeasureTheory GoldbachMajorArc GoldbachBDH
open scoped Interval Topology

private noncomputable def coprimeMiddle (n : ℕ) : ℕ := ⌊(n:ℝ)^(11/60:ℝ)⌋₊

private theorem coprimeMiddle_scales_eventually :
    ∀ᶠ n : ℕ in atTop, coprimeLower n ≤ coprimeMiddle n ∧ coprimeMiddle n ≤ coprimeUpper n := by
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hSmall := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<11/60)).bound
    (show (0:ℝ)<1/16 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),hNat.eventually hSmall] with n hn hSmall
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hBound := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+2))) (coprime_binaryLog_le n hn) 2
  have h₀ : 0≤(n:ℝ)^(11/60:ℝ) := by positivity
  change ‖(Real.log (n:ℝ))^(2:ℝ)‖ ≤ (1/16:ℝ)*‖(n:ℝ)^(11/60:ℝ)‖ at hSmall
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg h₀] at hSmall
  constructor
  · apply Nat.le_floor
    unfold coprimeLower
    push_cast
    rw [mul_pow,show (4:ℝ)^2=16 by norm_num] at hBound
    exact hBound.trans (by linarith only [hSmall])
  · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))

private theorem coprimeActualTail_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖coprimeActualBand n (coprimeMiddle n) (coprimeUpper n) (coprimeNarrowHeight n)‖ ≤ ε*(n:ℝ) := by
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hSmall := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1/60)).bound
    (show 0<ε/576 by positivity)
  filter_upwards [eventually_ge_atTop (2:ℕ),hNat.eventually hSmall] with n hn hSmall
  let X : ℝ := n
  let A := coprimeMiddle n
  let B := coprimeUpper n
  let l := Real.log (n:ℝ)
  have hX : 1≤X := by
    change (1:ℝ)≤(n:ℝ)
    exact_mod_cast (show 1≤n by omega)
  have hX₀ : 0<X := zero_lt_one.trans_le hX
  have hL : 0≤l := Real.log_nonneg hX
  have hA : 1≤A := Nat.le_floor (by simpa using Real.one_le_rpow hX (by norm_num : (0:ℝ)≤11/60))
  have hA₁ : (1:ℝ)≤A := by exact_mod_cast hA
  have hHalf : X^(11/60:ℝ)/2 ≤ (A:ℝ) := by
    have h := Nat.lt_floor_add_one (X^(11/60:ℝ))
    change X^(11/60:ℝ)<(A:ℝ)+1 at h
    linarith only [h,hA₁]
  have hB : 0<B := Nat.floor_pos.mpr (Real.one_le_rpow hX (by norm_num))
  have hB₂ : B^2≤n := FrontierBand.denomSquare n hn (1/3) (by norm_num)
  have hW : 0≤coprimeNarrowHeight n := by unfold coprimeNarrowHeight; positivity
  have hWl : coprimeNarrowHeight n*l≤16*l^3*X^(1/6:ℝ) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+2))) (coprime_binaryLog_le n hn) 2
    have hR : (coprimeLower n:ℝ)≤16*l^2 := by
      simpa only [l,coprimeLower,Nat.cast_pow,mul_pow,show (4:ℝ)^2=16 by norm_num] using h
    unfold coprimeNarrowHeight l X
    calc
      _ ≤ 16*Real.log (n:ℝ)^2*(n:ℝ)^(1/6:ℝ)*Real.log (n:ℝ) := by gcongr
      _ = _ := by ring
  have hSmall' : l^3≤(ε/576)*X^(1/60:ℝ) := by
    change ‖l^(3:ℝ)‖ ≤ (ε/576)*‖X^(1/60:ℝ)‖ at hSmall
    rw [Real.rpow_ofNat l 3,Real.norm_of_nonneg (by positivity : 0≤l^3),
      Real.norm_of_nonneg (Real.rpow_nonneg hX₀.le _)] at hSmall
    exact hSmall
  refine (coprimeActualBand_norm_le n A B hn hA hB hB₂ hW).trans ?_
  apply (div_le_iff₀ (zero_lt_one.trans_le hA₁)).2
  have hP : X^(1/6:ℝ)*X^(1/60:ℝ)=X^(11/60:ℝ) := by rw [←Real.rpow_add hX₀]; norm_num
  calc
    _ = 18*X*(coprimeNarrowHeight n*l) := by ring
    _ ≤ 18*X*(16*l^3*X^(1/6:ℝ)) := mul_le_mul_of_nonneg_left hWl (by positivity)
    _ ≤ 18*X*(16*((ε/576)*X^(1/60:ℝ))*X^(1/6:ℝ)) := by gcongr
    _ = ε*X*(X^(11/60:ℝ)/2) := by rw [←hP]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hHalf (by positivity)

private theorem coprimeActualBand_split (n : ℕ) (W : ℝ) {A B C : ℕ} (hAB : A≤B) (hBC : B≤C) :
    coprimeActualBand n A C W=coprimeActualBand n A B W+coprimeActualBand n B C W := by
  unfold coprimeActualBand
  nth_rw 1 [←Finset.Ioc_union_Ioc_eq_Ioc hAB hBC]
  rw [Finset.filter_union]
  exact Finset.sum_union ((Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))

private theorem coprimeBand_is_masked (n L Q : ℕ) (U W V : ℝ) (hL : 1≤L) (hLQ : L≤Q)
    (hU : U≤V) (hW₀ : 0≤W) (hWV : W≤V) (hVN : V<n)
    (hSep : 2*(Q:ℝ)*V<n) :
    (∫ t in (0:ℝ)..1,(((arcs n Q V (fun _ => True) \ arcs n L U (fun _ => True)) \
      (arcs n L V (fun _ => True) \ arcs n L U (fun _ => True))) ∩
      arcs n Q W (fun _ => True) ∩ arcs n Q W (fun q => q.Coprime n)).indicator
      (fun t => (primeSum n t)^2*phase (-(n:ℝ)*t)) t) = coprimeActualBand n L Q W := by
  have hV₀ := hW₀.trans hWV
  rw [coprimeNarrow_mask_eq hLQ hU hWV hV₀ hSep,arc_interval_density hL hW₀
    (hWV.trans_lt hVN)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hWV (by positivity)) hSep)]
  · rw [arcIndices,Finset.sum_sigma]
    rfl
  · unfold primeSum phase
    fun_prop

private def SmallBandFloor : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, Even n →
    -(ε*(n:ℝ)) ≤ (coprimeActualBand n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n)).re

private theorem coprimeFullBand_of_small (h : SmallBandFloor) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      -(ε*(n:ℝ)) ≤ (coprimeActualBand n (coprimeLower n) (coprimeUpper n) (coprimeNarrowHeight n)).re := by
  filter_upwards [h _ (half_pos hε),coprimeMiddle_scales_eventually,coprimeActualTail_eventually (half_pos hε)] with n hLow hMid hHigh hn
  rw [coprimeActualBand_split n _ hMid.1 hMid.2,Complex.add_re]
  have hHi := le_abs_self (-(coprimeActualBand n (coprimeMiddle n) (coprimeUpper n) (coprimeNarrowHeight n)).re)
  rw [abs_neg] at hHi
  linarith only [hLow hn,hHi,(Complex.abs_re_le_norm _).trans hHigh]

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow
open Filter MeasureTheory GoldbachMajorArc
open scoped Interval

private def FrozenCoprimeFloor : Prop := (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ → ℝ → Set ℝ := fun (x5 x6 : ℕ) (x7 : ℝ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x6 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ x7 / ((↑x9 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 x6 (x4 x6) (↑(x4 x6) : ℝ); have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => x3 x7 x1 x8 ^ (2 : ℕ) * x2 (-(↑x7 : ℝ) * x8); have x8 : ℕ → ℕ := fun (x8 : ℕ) => ⌊(↑x8 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x9 : ℕ → ℕ := fun (x9 : ℕ) => (256 : ℕ) * x8 x9 * x4 x9; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => x5 x10 (x8 x10) (↑(x9 x10) : ℝ); have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x5 x11 (x4 x11) (↑(x9 x11) : ℝ); have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => x11 x12 \ x6 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => (x10 x13 \ x6 x13) \ x12 x13; have x14 : ℕ → Set ℝ := fun (x14 : ℕ) => x5 x14 (x8 x14) ((↑(x4 x14) : ℝ) * (↑x14 : ℝ) ^ (1 / 6 : ℝ)); have x15 : ℕ → Set ℝ → ℝ := fun (x15 : ℕ) (x16 : Set ℝ) => (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), x16.indicator (x7 x15) x17).re; have x16 : (ℕ → Set ℝ) → Prop := fun (x16 : ℕ → Set ℝ) => ∀ (x17 : ℝ), (0 : ℝ) < x17 → ∃ (x19 : ℕ), ∀ (x20 : ℕ), x19 ≤ x20 → Even x20 → -(x17 * (↑x20 : ℝ)) ≤ x15 x20 (x16 x20); have x17 : ℕ → Set ℝ := fun (x17 : ℕ) => {x18 : ℝ | ∃ (x19 : ℕ) (x20 : ℕ), ((1 : ℕ) ≤ x19 ∧ x19 ≤ x8 x17 ∧ x20 ≤ x19 ∧ x20.Coprime x19) ∧ x19.Coprime x17 ∧ |x18 - (↑x20 : ℝ) / (↑x19 : ℝ)| ≤ (↑(x4 x17) : ℝ) * (↑x17 : ℝ) ^ (1 / 6 : ℝ) / ((↑x19 : ℝ) * (↑x17 : ℝ))}; x16 fun (x18 : ℕ) => x13 x18 ∩ x14 x18 ∩ x17 x18)

private theorem frozenCoprimeFloor_of_smallBand (h : SmallBandFloor) : FrozenCoprimeFloor := by
  unfold FrozenCoprimeFloor
  dsimp only
  intro ε hε
  have ht : ∀ᶠ n : ℕ in atTop, Even n →
      -(ε*(n:ℝ)) ≤
        (coprimeActualBand n (coprimeLower n) (coprimeUpper n) (coprimeNarrowHeight n)).re :=
    coprimeFullBand_of_small h hε
  have hEnd := ht.and coprimeNarrow_scales_eventually
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hEnd
  refine ⟨N,fun n hn he => ?_⟩
  obtain ⟨hA,hSc⟩ := hN n hn
  let L := coprimeLower n
  let Q := coprimeUpper n
  let W := coprimeNarrowHeight n
  let V : ℝ := coprimeWideHeight n Q
  obtain ⟨hL,hLQ,hLV,hW,hWV,hVN,hSep⟩ := hSc
  have hModel := coprimeBand_is_masked n L Q (L:ℝ) W V hL hLQ hLV hW hWV hVN hSep
  have hArc (r : ℕ) (w : ℝ) :
      {t : ℝ | ∃ q a : ℕ,1 ≤ q ∧ q ≤ r ∧ a ≤ q ∧ a.Coprime q ∧
        |t-(a:ℝ)/q| ≤ w/((q:ℝ)*(n:ℝ))} = arcs n r w (fun _ => True) := by
    ext t
    simp [arcs,arc,radius]
  have hArcC :
      {t : ℝ | ∃ q a : ℕ,((1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q) ∧ q.Coprime n ∧
        |t-(a:ℝ)/q| ≤ W/((q:ℝ)*(n:ℝ)))} = arcs n Q W (fun q => q.Coprime n) := by
    ext t
    simp only [arcs,arc,radius,Set.mem_ofPred_eq,and_assoc]
  have hEq := congrArg Complex.re hModel
  rw [← hEq] at hA
  change -(ε*(n:ℝ)) ≤
    (∫ t in (0:ℝ)..1, ((({v : ℝ | ∃ q a : ℕ,1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |v-(a:ℝ)/q| ≤ V/((q:ℝ)*(n:ℝ))} \
      {v : ℝ | ∃ q a : ℕ,1 ≤ q ∧ q ≤ L ∧ a ≤ q ∧ a.Coprime q ∧
      |v-(a:ℝ)/q| ≤ (L:ℝ)/((q:ℝ)*(n:ℝ))}) \
      ({v : ℝ | ∃ q a : ℕ,1 ≤ q ∧ q ≤ L ∧ a ≤ q ∧ a.Coprime q ∧
      |v-(a:ℝ)/q| ≤ V/((q:ℝ)*(n:ℝ))} \
      {v : ℝ | ∃ q a : ℕ,1 ≤ q ∧ q ≤ L ∧ a ≤ q ∧ a.Coprime q ∧
      |v-(a:ℝ)/q| ≤ (L:ℝ)/((q:ℝ)*(n:ℝ))})) ∩
      {v : ℝ | ∃ q a : ℕ,1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |v-(a:ℝ)/q| ≤ W/((q:ℝ)*(n:ℝ))} ∩
      {v : ℝ | ∃ q a : ℕ,((1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q) ∧ q.Coprime n ∧
        |v-(a:ℝ)/q| ≤ W/((q:ℝ)*(n:ℝ)))}).indicator
      (fun t => (primeSum n t)^2*phase (-(n:ℝ)*t)) t).re
  rw [hArc,hArc,hArc,hArc,hArcC]
  exact hA he

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset MeasureTheory Filter GoldbachBDH
open scoped Interval Topology

private noncomputable def coprimeBandEnergy (n A B : ℕ) (W : ℝ)
    (E : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ q ∈ (Ioc A B).filter (fun q => q.Coprime n), ∑ a ∈ num q,
    ∫ t in -radius n q W..radius n q W, ‖E q a t‖^2

private theorem coprimeBandEnvelope {n A B : ℕ} {W C : ℝ} (hn : 2≤n)
    (hA : 1≤A) (hB : 1≤B) (hW : 0≤W) (hC : 0≤C)
    (E : ℕ → ℕ → ℝ → ℂ) (hE : ∀ q a, Continuous (E q a))
    (hpoint : ∀ q ∈ (Ioc A B).filter (fun q => q.Coprime n), ∀ a ∈ num q,
      ∀ t ∈ Set.Icc (-radius n q W) (radius n q W),
        ‖E q a t‖ ≤ C*(q:ℝ)*(n:ℝ)^(31/50:ℝ)) :
    coprimeBandEnergy n A B W E ≤
      4*C^2*W*(n:ℝ)^(6/25:ℝ)*(B:ℝ)^3 := by
  let X : ℝ := n
  let S := (Ioc A B).filter (fun q => q.Coprime n)
  have hX₀ : 0<X := by dsimp [X]; exact_mod_cast (show 0<n by omega)
  have hB₀ : (1:ℝ)≤B := by exact_mod_cast hB
  let J (q a : ℕ) := ∫ t in -radius n q W..radius n q W, ‖E q a t‖^2
  have hq (q : ℕ) (hq : q∈S) : 0<q ∧ q≤B := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    exact ⟨zero_lt_one.trans_le hA |>.trans h₁,h₂⟩
  have hJ (q : ℕ) (hq' : q∈S) (a : ℕ) (ha : a ∈ num q) :
      J q a ≤ (2*C^2*W*X^(6/25:ℝ))*(q:ℝ) := by
    let r := radius n q W
    have hr : 0≤r := by unfold r radius; positivity
    have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (hq q hq').1
    let M := C*(q:ℝ)*X^(31/50:ℝ)
    have hm (t : ℝ) (ht : t ∈ Set.Icc (-r) r) : ‖E q a t‖^2 ≤ M^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hpoint q hq' a ha t ht) 2
    change (∫ t in -r..r, ‖E q a t‖^2) ≤ _
    calc
      _ ≤ ∫ _ in -r..r, M^2 := by
        apply intervalIntegral.integral_mono_on (neg_le_self hr)
          ((hE q a).norm.pow 2 |>.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
        exact hm
      _ = (2*r)*M^2 := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
      _ = (2*C^2*W*X^(6/25:ℝ))*(q:ℝ) := by
        have hpow : (X^(31/50:ℝ))^2 = X*X^(6/25:ℝ) := by
          calc
            _ = X^((31/50:ℝ)+31/50) := by rw [pow_two,←Real.rpow_add hX₀]
            _ = X^((1:ℝ)+6/25) := by norm_num
            _ = _ := by rw [Real.rpow_add hX₀,Real.rpow_one]
        dsimp only [r,radius,M]
        change _ * ((C*(q:ℝ)*X^(31/50:ℝ))^2) = _
        rw [mul_pow,mul_pow,hpow]
        field_simp
        <;> ring
  have hnum (q : ℕ) : (num q).card ≤ q := by
    simpa [num] using (card_filter_le (s:=range q) (p:=fun a => a.Coprime q))
  have hS : (S.card:ℝ) ≤ 2*(B:ℝ) := by
    have hsub : S⊆range (B+1) := fun q hq' => mem_range.mpr ((hq q hq').2.trans_lt (Nat.lt_succ_self _))
    have h := card_le_card hsub
    rw [card_range] at h
    have hc : (S.card:ℝ) ≤ (B:ℝ)+1 := by exact_mod_cast h
    linarith only [hc,hB₀]
  let K := 2*C^2*W*X^(6/25:ℝ)
  have hK : 0≤K := by unfold K; positivity
  change ∑ q ∈ S,∑ a ∈ num q,J q a ≤ _
  calc
    _ ≤ ∑ q ∈ S,∑ _a ∈ num q,K*(q:ℝ) :=
      sum_le_sum (fun q hq' => sum_le_sum (fun a ha => hJ q hq' a ha))
    _ ≤ ∑ _q ∈ S,K*(B:ℝ)^2 := by
      apply sum_le_sum
      intro q hq'
      simp only [sum_const,nsmul_eq_mul]
      have hN : ((num q).card:ℝ)≤q := by exact_mod_cast hnum q
      have hR : (q:ℝ)≤B := by exact_mod_cast (hq q hq').2
      calc
        _ ≤ (q:ℝ)*(K*(q:ℝ)) := mul_le_mul_of_nonneg_right hN (by positivity)
        _ = K*(q:ℝ)^2 := by ring
        _ ≤ K*(B:ℝ)^2 := by gcongr
    _ = (S.card:ℝ)*(K*(B:ℝ)^2) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (2*(B:ℝ))*(K*(B:ℝ)^2) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = _ := by unfold K X; ring

end GoldbachCoprimeNarrow


namespace GoldbachCoprimeNarrow

open Finset Filter MeasureTheory GoldbachMajorArc GoldbachBDH
open Set (mem_iUnion indicator_of_mem indicator_of_notMem)
open scoped Interval ComplexConjugate

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private theorem integral_phase (k : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [phase]
  let c : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((k : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (by exact_mod_cast hk)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hk, c, Complex.exp_int_mul_two_pi_mul_I]

private noncomputable def additiveCharacter (n : ℕ) (t : ℝ) : ℂ := phase ((n : ℝ) * t)

private theorem additiveCharacter_add (m n : ℕ) (t : ℝ) :
    additiveCharacter (m + n) t = additiveCharacter m t * additiveCharacter n t := by
  unfold additiveCharacter
  rw [Nat.cast_add, add_mul, phase_add]

private theorem additiveCharacter_continuous (n : ℕ) :
    Continuous (additiveCharacter n) := by
  unfold additiveCharacter phase
  fun_prop

private theorem additiveCharacter_orthogonal (m n : ℕ) :
    (∫ t in (0 : ℝ)..1, additiveCharacter m t * conj (additiveCharacter n t)) =
      if m = n then 1 else 0 := by
  have h (t : ℝ) :
      additiveCharacter m t * conj (additiveCharacter n t) =
        phase (((m : ℤ) - (n : ℤ) : ℤ) * t) := by
    rw [additiveCharacter, additiveCharacter, conj_phase, ← phase_add]
    congr 1
    push_cast
    ring
  simp_rw [h, integral_phase, sub_eq_zero, Nat.cast_inj]

private theorem finite_weighted_parseval {ι : Type*} (s : Finset ι) (c : ι → ℝ) (freq : ι → ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ s, (c n : ℂ) * additiveCharacter (freq n) t‖ ^ 2) =
      ∑ m ∈ s, ∑ n ∈ s, if freq m = freq n then c m * c n else 0 := by
  classical
  let u (m n : ι) (t : ℝ) :=
    ((c m : ℂ) * (c n : ℂ)) * (additiveCharacter (freq m) t * conj (additiveCharacter (freq n) t))
  have hu (m n : ι) : Continuous (u m n) := by
    dsimp only [u]
    have hc := (additiveCharacter_continuous (freq n)).star
    exact continuous_const.mul ((additiveCharacter_continuous (freq m)).mul hc)
  have expand (t : ℝ) :
      ((‖∑ n ∈ s, (c n : ℂ) * additiveCharacter (freq n) t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s, u m n t := by
    push_cast
    rw [← Complex.mul_conj', map_sum, sum_mul]
    apply sum_congr rfl
    intro m _
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [map_mul, Complex.conj_ofReal, u]
    ring
  have diagonal (m n : ι) :
      (∫ t in (0 : ℝ)..1, u m n t) =
        if freq m = freq n then ((c m : ℂ) * (c n : ℂ)) else 0 := by
    rw [show u m n = _ from rfl, intervalIntegral.integral_const_mul,
      additiveCharacter_orthogonal]
    split_ifs with h
    · simp
    · simp
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (continuous_finsetSum s (fun n _ => hu m n)).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_finsetSum (fun n _ => (hu _ n).intervalIntegrable 0 1),
    diagonal]
  push_cast
  simp only [apply_ite, Complex.ofReal_zero, Complex.ofReal_mul]

private theorem finite_parseval (s : Finset ℕ) (c : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ s, (c n : ℂ) * additiveCharacter n t‖ ^ 2) =
      ∑ n ∈ s, (c n) ^ 2 := by
  classical
  have h := finite_weighted_parseval s c id
  simp only [id_eq] at h
  rw [h]
  apply sum_congr rfl
  intro m hm
  rw [sum_eq_single_of_mem m hm (by intro n _ hn; simp [Ne.symm hn])]
  simp [pow_two]

private noncomputable def shiftedPrimeSum (n q a : ℕ) (t : ℝ) : ℂ :=
  primeSum n (t+(a:ℝ)/q)

private theorem continuous_shiftedPrimeSum (n q a : ℕ) : Continuous (shiftedPrimeSum n q a) := by
  unfold shiftedPrimeSum primeSum phase
  fun_prop

private theorem coprimeBandActualEnergy {n A B d : ℕ} {W : ℝ} (hA : 1≤A) (hW : 0≤W)
    (hWn : W<n) (hSep : 2*(B:ℝ)*W<n) :
    coprimeBandEnergy n A B W (shiftedPrimeSum d) ≤ weightEnergy d := by
  classical
  let F (t : ℝ) : ℝ := ‖primeSum d t‖^2
  have hF : Continuous F := by unfold F primeSum phase; fun_prop
  have hPack :
      (∑ i ∈ arcIndices n A B,
        ∫ t in (i.2:ℝ)/i.1-radius n i.1 W..(i.2:ℝ)/i.1+radius n i.1 W, F t) =
      coprimeBandEnergy n A B W (shiftedPrimeSum d) := by
    unfold arcIndices coprimeBandEnergy
    rw [sum_sigma]
    apply sum_congr rfl
    intro q hq
    have hq₁ : 1<q := hA.trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
    rw [coprimeNumerators_eq hq₁]
    apply sum_congr rfl
    intro a _
    simpa only [F,shiftedPrimeSum,sub_eq_add_neg,add_comm] using
      (intervalIntegral.integral_comp_add_right (a:=-radius n q W) (b:=radius n q W) F ((a:ℝ)/q)).symm
  rw [←hPack,←arc_interval_density hA hW hWn hSep hF]
  let U := arcs n B W (fun q => A<q ∧ q.Coprime n)
  have hU : MeasurableSet U := by
    have he : U = ⋃ i ∈ arcIndices n A B, arc n i.1 i.2 W := by
      ext t
      simp only [mem_iUnion]
      simpa only [U, exists_prop] using (arc_selected_iff (n:=n) (L:=A) (Q:=B) (W:=W) (t:=t))
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro _
    rw [arc_eq_Icc]
    exact measurableSet_Icc
  refine (intervalIntegral.integral_mono_on zero_le_one ?_ (hF.intervalIntegrable ..) ?_).trans_eq ?_
  · exact ⟨(hF.intervalIntegrable 0 1).1.indicator hU,(hF.intervalIntegrable 0 1).2.indicator hU⟩
  · intro t _
    change U.indicator F t ≤ F t
    by_cases ht : t∈U
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      exact sq_nonneg _
  · exact finite_parseval (range (d+1)) primeWeight

private noncomputable def coprimeBandSigned (n A B : ℕ) (W : ℝ) (F : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ (Ioc A B).filter (fun q => q.Coprime n), ∑ a ∈ num q,
    ∫ t in -radius n q W..radius n q W, (F q a t)^2*phase (-(n:ℝ)*(t+(a:ℝ)/q))

private theorem coprimeActualBand_eq_shifted (n A B : ℕ) (W : ℝ) (hA : 1≤A) :
    coprimeActualBand n A B W = coprimeBandSigned n A B W (shiftedPrimeSum n) := by
  unfold coprimeActualBand coprimeBandSigned
  apply sum_congr rfl
  intro q hq
  have hq₁ : 1<q := hA.trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [coprimeNumerators_eq hq₁]
  apply sum_congr rfl
  intro a _
  let f (t : ℝ) := (primeSum n t)^2*phase (-(n:ℝ)*t)
  simpa only [f,shiftedPrimeSum,sub_eq_add_neg,add_comm] using
    (intervalIntegral.integral_comp_add_right (a:=-radius n q W) (b:=radius n q W) f ((a:ℝ)/q)).symm

private theorem sq_sub_sq_le_band (x y : ℂ) {η : ℝ} (hη : 0<η) :
    ‖x^2-y^2‖ ≤ η*‖x‖^2 + (1+η⁻¹)*‖x-y‖^2 := by
  have he : x^2-y^2 = 2*x*(x-y)-(x-y)^2 := by ring
  rw [he]
  have h := norm_sub_le (2*x*(x-y)) ((x-y)^2)
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,norm_pow] at h
  refine h.trans ?_
  have hpos := sq_nonneg (η*‖x‖-‖x-y‖)
  have hE : 2*‖x‖*‖x-y‖ ≤ η*‖x‖^2+η⁻¹*‖x-y‖^2 := by
    apply (mul_le_mul_iff_right₀ hη).mp
    have hinv : η*(η⁻¹*‖x-y‖^2)=‖x-y‖^2 := by
      rw [←mul_assoc,mul_inv_cancel₀ hη.ne',one_mul]
    rw [mul_add,hinv]
    nlinarith only [hpos]
  linarith only [hE]


private theorem coprimeBandSigned_sub_bound (n A B : ℕ) {W η : ℝ} (hW : 0≤W) (hη : 0<η)
    (F G : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a, Continuous (F q a)) (hG : ∀ q a, Continuous (G q a)) :
    ‖coprimeBandSigned n A B W F - coprimeBandSigned n A B W G‖ ≤
      η*coprimeBandEnergy n A B W F+
        (1+η⁻¹)*coprimeBandEnergy n A B W (fun q a t => F q a t-G q a t) := by
  let S := (Ioc A B).filter (fun q => q.Coprime n)
  let P (q a : ℕ) (t : ℝ) := phase (-(n:ℝ)*(t+(a:ℝ)/q))
  have hP (q a : ℕ) : Continuous (P q a) := by unfold P phase; fun_prop
  let U (q a : ℕ) := fun t => (F q a t)^2*P q a t
  let V (q a : ℕ) := fun t => (G q a t)^2*P q a t
  let D (q a : ℕ) := fun t => (‖F q a t‖)^2
  let E (q a : ℕ) := fun t => (‖F q a t-G q a t‖)^2
  let r (q : ℕ) := radius n q W
  have hU (q a : ℕ) : Continuous (U q a) := ((hF q a).pow 2).mul (hP q a)
  have hV (q a : ℕ) : Continuous (V q a) := ((hG q a).pow 2).mul (hP q a)
  have hD (q a : ℕ) : Continuous (D q a) := (hF q a).norm.pow 2
  have hE (q a : ℕ) : Continuous (E q a) := ((hF q a).sub (hG q a)).norm.pow 2
  have hRad (q : ℕ) : 0≤r q := by unfold r radius; positivity
  have hpoint (q a : ℕ) :
      ‖(∫ t in -(r q)..r q,U q a t)-(∫ t in -(r q)..r q,V q a t)‖ ≤
      η*(∫ t in -(r q)..r q,D q a t)+(1+η⁻¹)*(∫ t in -(r q)..r q,E q a t) := by
    have hr := neg_le_self (hRad q)
    rw [←intervalIntegral.integral_sub ((hU q a).intervalIntegrable ..)
      ((hV q a).intervalIntegrable ..)]
    refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
    have h1 : Continuous (fun t => η*D q a t) := (hD q a).const_mul _
    have h2 : Continuous (fun t => (1+η⁻¹)*E q a t) := (hE q a).const_mul _
    have ht (t : ℝ) :
        ‖U q a t-V q a t‖ ≤ η*D q a t+(1+η⁻¹)*E q a t := by
      change ‖(F q a t)^2*P q a t-(G q a t)^2*P q a t‖ ≤ _
      exact (by
        rw [←sub_mul,norm_mul,bandPhase_norm,mul_one]
        exact sq_sub_sq_le_band (F q a t) (G q a t) hη)
    calc
      _ ≤ ∫ t in -(r q)..r q,η*D q a t+(1+η⁻¹)*E q a t :=
        intervalIntegral.integral_mono_on hr (((hU q a).sub (hV q a)).norm.intervalIntegrable ..)
          ((h1.add h2).intervalIntegrable ..) (fun t _ => ht t)
      _ = _ := by
        rw [intervalIntegral.integral_add (h1.intervalIntegrable ..) (h2.intervalIntegrable ..),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change ‖(∑ q ∈ S,∑ a ∈ num q,∫ t in -(r q)..r q,U q a t)-
      (∑ q ∈ S,∑ a ∈ num q,∫ t in -(r q)..r q,V q a t)‖ ≤
    η*(∑ q ∈ S,∑ a ∈ num q,∫ t in -(r q)..r q,D q a t)+
      (1+η⁻¹)*(∑ q ∈ S,∑ a ∈ num q,∫ t in -(r q)..r q,E q a t)
  simp only [←sum_sub_distrib,mul_sum,←sum_add_distrib]
  exact (norm_sum_le ..).trans (sum_le_sum fun q _ => (norm_sum_le ..).trans
    (sum_le_sum fun a _ => hpoint q a))

private theorem coprimeBandApproximation_eventually
    (G : ℕ → ℕ → ℕ → ℝ → ℂ) (hG : ∀ n q a, Continuous (G n q a))
    (hEnergy : ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop,
      coprimeBandEnergy n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n)
        (fun q a t => shiftedPrimeSum n q a t-G n q a t) ≤
          C*(n:ℝ)/(1+Real.log (n:ℝ))^3)
    (hModel : ∀ δ : ℝ,0<δ → ∀ᶠ n : ℕ in atTop, Even n →
      -(δ*(n:ℝ)) ≤
        (coprimeBandSigned n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n) (G n)).re) :
    SmallBandFloor := by
  intro ε hε
  obtain ⟨C,hC,hEnergyC⟩ := hEnergy
  let L (n : ℕ) := 1+Real.log (n:ℝ)
  have hL : Tendsto L atTop atTop := by
    exact tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  let K := 1+C*(1+12/ε)
  have hK : 0<K := by dsimp [K]; positivity
  filter_upwards [coprimeNarrow_scales_eventually,coprimeMiddle_scales_eventually,
    hEnergyC,hModel _ (half_pos hε), hL.eventually_ge_atTop (max 1 (4*K/ε))] with n hSc hMid hE hModelN hLg hn
  obtain ⟨hA,_,_,hW,hWV,hVn,hSep⟩ := hSc
  let η := ε/(12*L n)
  have hL₁ : 1≤L n := (le_max_left _ _).trans hLg
  have hL₀ : 0<L n := zero_lt_one.trans_le hL₁
  have hη : 0<η := by dsimp [η]; positivity
  have hR := (mul_le_mul_of_nonneg_right (show (coprimeMiddle n:ℝ)≤coprimeUpper n by exact_mod_cast hMid.2)
    hW).trans (mul_le_mul_of_nonneg_left hWV (Nat.cast_nonneg _))
  have hSum := coprimeBandActualEnergy (d:=n) hA hW (hWV.trans_lt hVn) (show
    2*(coprimeMiddle n:ℝ)*coprimeNarrowHeight n<n by linarith only [hR,hSep])
  have hn₁ : 1≤n := by
    change coprimeWideHeight n (coprimeUpper n) < (n:ℝ) at hVn
    have hpos : (0:ℝ) < n := (Nat.cast_nonneg _).trans_lt hVn
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
  have hLog := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn₁)
  have hWeight : weightEnergy n ≤ 3*(n:ℝ)*L n := by
    have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    norm_num at hlog
    exact (energy_bound n hn₁).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _))
        (show Real.log (n:ℝ)≤L n by dsimp [L]; linarith) hLog (by positivity))
  have hD := coprimeBandSigned_sub_bound n (coprimeLower n) (coprimeMiddle n)
    hW hη _ _ (continuous_shiftedPrimeSum n) (hG n)
  rw [←coprimeActualBand_eq_shifted n _ _ _ hA] at hD
  have hD' := hD.trans (add_le_add (mul_le_mul_of_nonneg_left (hSum.trans hWeight) hη.le)
    (mul_le_mul_of_nonneg_left hE (by positivity)))
  have hFirst : η*(3*(n:ℝ)*L n) = (ε/4)*(n:ℝ) := by dsimp [η]; field_simp; ring
  have hInv : η⁻¹ = (12/ε)*(L n) := by dsimp [η]; field_simp
  have hSecond : (1+η⁻¹)*(C*(n:ℝ)/(L n)^3) ≤ (ε/4)*(n:ℝ) := by
    have hk1 : C*(1+12/ε)≤K := by dsimp [K]; linarith
    have hk2 : K ≤ (ε/4)*L n := by
      have hp := (le_max_right (1:ℝ) _).trans hLg
      apply (div_le_iff₀ hε).mp at hp
      linarith only [hp]
    have hs : (1+(12/ε)*L n) ≤ (1+12/ε)*L n := by nlinarith only [hL₁]
    have hM : (ε/4)*L n ≤ (ε/4)*(L n)^2 := by
      exact mul_le_mul_of_nonneg_left ((le_self_pow₀ hL₁ (by decide : (2:ℕ) ≠ 0))) (by positivity)
    rw [hInv]
    calc
      _ ≤ ((1+12/ε)*L n)*(C*(n:ℝ)/(L n)^3) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = ((C*(1+12/ε))*(n:ℝ))/(L n)^2 := by field_simp
      _ ≤ (((ε/4)*(L n)^2)*(n:ℝ))/(L n)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hk1.trans (hk2.trans hM))
          (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by field_simp
  have hsmall : ‖coprimeActualBand n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n) -
    coprimeBandSigned n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n) (G n)‖ ≤
      (ε/2)*(n:ℝ) := by rw [hFirst] at hD'; linarith only [hD',hSecond]
  let e := coprimeActualBand n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n) -
    coprimeBandSigned n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n) (G n)
  have hRe : -e.re ≤ (ε/2)*(n:ℝ) := calc
    _ ≤ |-e.re| := le_abs_self _
    _ = |e.re| := abs_neg _
    _ ≤ ‖e‖ := Complex.abs_re_le_norm _
    _ ≤ _ := hsmall
  dsimp only [e] at hRe
  rw [Complex.sub_re] at hRe
  linarith only [hRe,hModelN hn]

open Set (Icc)
open scoped Interval Topology ENNReal

private noncomputable def bandPhase (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

private noncomputable def normalizedPairKernel (R : ℝ) (m : ℕ) (f g : ℝ → ℂ) : ℂ :=
  ∫ t in -R..R, f t*g t*bandPhase (-(m:ℝ)*t)

private theorem normalizedPairKernel_le {R A B : ℝ} {m : ℕ} (hR : 0≤R)
    (hA : 0≤A) (hB : 0≤B) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfE : (∫ t in Icc (-R) R, ‖f t‖^2) ≤ A^2)
    (hgE : (∫ t in Icc (-R) R, ‖g t‖^2) ≤ B^2) :
    ‖normalizedPairKernel R m f g‖ ≤ A*B := by
  let μ : Measure ℝ := volume.restrict (Icc (-R) R)
  have hFn : Integrable (fun t => ‖f t‖^2) μ := ((hf.norm.pow 2).integrableOn_Icc)
  have hGn : Integrable (fun t => ‖g t‖^2) μ := ((hg.norm.pow 2).integrableOn_Icc)
  have memF : MemLp (fun t => ‖f t‖) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2:ℝ)=2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm hf.norm.aestronglyMeasurable).mpr (by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hFn)
  have memG : MemLp (fun t => ‖g t‖) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2:ℝ)=2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm hg.norm.aestronglyMeasurable).mpr (by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hGn)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (ae_of_all _ (fun t => norm_nonneg (f t))) (ae_of_all _ (fun t => norm_nonneg (g t))) memF memG
  rw [normalizedPairKernel,intervalIntegral.integral_of_le (neg_le_self hR),←integral_Icc_eq_integral_Ioc]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hPt (t : ℝ) : ‖f t*g t*bandPhase (-(m:ℝ)*t)‖=‖f t‖*‖g t‖ := by
    simp only [bandPhase,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  simp only [hPt]
  have h1 (u : ℝ) (hu : 0≤u) {D : ℝ} (hD : 0≤D) (h : u≤D^2) : u^(1/2:ℝ)≤D := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hD)
  calc
    _ ≤ (∫ t in Icc (-R) R, ‖f t‖^2)^(1/2:ℝ) *
        (∫ t in Icc (-R) R, ‖g t‖^2)^(1/2:ℝ) := by
          simpa only [μ,Real.rpow_two] using hCS
    _ ≤ _ := mul_le_mul (h1 _ (integral_nonneg (fun _ => sq_nonneg _)) hA hfE)
      (h1 _ (integral_nonneg (fun _ => sq_nonneg _)) hB hgE)
      (Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _) hA

private theorem coprimeBandSigned_modePairs {ι : Type*}
    (n A B : ℕ) (W : ℝ) (S : Finset ι)
    (c : ℕ → ℕ → ι → ℂ) (f : ι → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) :
    coprimeBandSigned n A B W (fun q a t => ∑ i ∈ S,c q a i*f i t) =
      ∑ i ∈ S,∑ j ∈ S,∑ q ∈ (Ioc A B).filter (fun q => q.Coprime n),
        (∑ a ∈ num q,c q a i*c q a j*phase (-(n:ℝ)*((a:ℝ)/q))) *
        normalizedPairKernel (radius n q W) n (f i) (f j) := by
  let Q := (Ioc A B).filter (fun q => q.Coprime n)
  let D (q a : ℕ) (i j : ι) : ℂ := c q a i*c q a j*phase (-(n:ℝ)*((a:ℝ)/q))
  let P (q : ℕ) (i j : ι) := normalizedPairKernel (radius n q W) n (f i) (f j)
  have hContinuous (i j : ι) :
      Continuous (fun t => f i t*f j t*bandPhase (-(n:ℝ)*t)) :=
    ((hf i).mul (hf j)).mul (by unfold bandPhase; fun_prop)
  have hTerm (q a : ℕ) (t : ℝ) :
      (∑ i ∈ S,c q a i*f i t)^2*phase (-(n:ℝ)*(t+(a:ℝ)/q)) =
        ∑ i ∈ S,∑ j ∈ S,D q a i j*(f i t*f j t*bandPhase (-(n:ℝ)*t)) := by
    rw [pow_two,Finset.sum_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_add,phase_add]
    change _ = (c q a i*c q a j*phase (-(n:ℝ)*((a:ℝ)/q)))*
      (f i t*f j t*phase (-(n:ℝ)*t))
    ring
  have hInt (q a : ℕ) :
      (∫ t in -radius n q W..radius n q W,
        (∑ i ∈ S,c q a i*f i t)^2*phase (-(n:ℝ)*(t+(a:ℝ)/q))) =
      ∑ i ∈ S,∑ j ∈ S,D q a i j*P q i j := by
    simp_rw [hTerm]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum _ (fun j _ => (hContinuous i j).const_mul _)).intervalIntegrable ..)]
    apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => ((hContinuous i j).const_mul _).intervalIntegrable ..)]
    apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul]
    rfl
  unfold coprimeBandSigned
  simp_rw [hInt]
  change (∑ q ∈ Q,∑ a ∈ num q,∑ i ∈ S,∑ j ∈ S,D q a i j*P q i j) =
    ∑ i ∈ S,∑ j ∈ S,∑ q ∈ Q,(∑ a ∈ num q,D q a i j)*P q i j
  calc
    _ = ∑ q ∈ Q,∑ i ∈ S,∑ j ∈ S,∑ a ∈ num q,D q a i j*P q i j := by
      apply sum_congr rfl
      intro q _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow
open Finset

private def dyadicBound (j : ℕ) : ℕ := 2^j+1

private theorem dyadicBound_step (j : ℕ) : dyadicBound (j+1)+1=2*dyadicBound j := by
  unfold dyadicBound
  rw [pow_succ]
  omega

private theorem dyadicBound_mono : Monotone dyadicBound := by
  intro i j h
  exact Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) h) _

private theorem dyadic_clipped_sum {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (n r J : ℕ) :
    (∑ k ∈ Ioc (min n (dyadicBound r)) (min n (dyadicBound (r+J))),f k) =
      ∑ j ∈ range J, ∑ k ∈ Ioc (min n (dyadicBound (r+j))) (min n (dyadicBound (r+j+1))),f k := by
  induction J with
  | zero => simp
  | succ J hJ =>
    rw [sum_range_succ,←hJ]
    exact (sum_Ioc_consecutive f
      (min_le_min_left _ (dyadicBound_mono (by omega)))
      (min_le_min_left _ (dyadicBound_mono (by omega)))).symm

private theorem dyadic_all_after {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (n r : ℕ) (hr : r≤Nat.log 2 n + 1) :
    (∑ k ∈ Ioc (min n (dyadicBound r)) n,f k) =
      ∑ j ∈ range (Nat.log 2 n + 1-r),
        ∑ k ∈ Ioc (min n (dyadicBound (r+j))) (min n (dyadicBound (r+j+1))),f k := by
  let J := Nat.log 2 n + 1-r
  have hJ : r+J=Nat.log 2 n+1 := by dsimp [J]; omega
  have htop : n≤dyadicBound (r+J) := by
    unfold dyadicBound
    rw [hJ]
    have hb := Nat.lt_pow_succ_log_self (by norm_num : 1<2) n
    omega
  simpa only [J,min_eq_left htop] using dyadic_clipped_sum f n r J

private theorem dyadic_positive_geometry (n j : ℕ)
    (hab : min n (dyadicBound j) < min n (dyadicBound (j+1))) :
    2 ≤ dyadicBound j ∧ min n (dyadicBound j) = dyadicBound j ∧
      min n (dyadicBound (j+1))+1 ≤ 2*dyadicBound j ∧ dyadicBound j < n := by
  have p : 0<2^j := pow_pos (by norm_num) _
  have hlt : dyadicBound j < n := by omega
  refine ⟨by unfold dyadicBound; omega,min_eq_right hlt.le,?_,hlt⟩
  rw [←dyadicBound_step]
  exact Nat.add_le_add_right (min_le_right _ _) _

private theorem dyadic_sqrt_sum (n : ℕ) {r J : ℕ} (hn : 0<n) (hJ : r+J≤Nat.log 2 n+1) :
    (∑ j ∈ range J, Real.sqrt ((dyadicBound (r+j):ℕ):ℝ)) ≤ 6*Real.sqrt (n:ℝ) := by
  let a := Real.sqrt 2
  have hA : 0<a := by dsimp [a]; positivity
  have hAa : a^2=2 := Real.sq_sqrt (by norm_num)
  have haLow : (4/3:ℝ)≤a := by nlinarith only [hAa,hA,sq_nonneg (a-(4/3:ℝ))]
  let M := Nat.log 2 n
  let G (k : ℕ) := a^k
  have hsub : (range J).image (fun j => r+j) ⊆ range (M+1) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hh := mem_range.mp hk
    exact mem_range.mpr (by dsimp [M] at *; omega)
  have hinj : Function.Injective (fun j : ℕ => r+j) := fun _ _ h => Nat.add_left_cancel h
  have hGP (j : ℕ) : Real.sqrt ((2:ℝ)^j)=a^j := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (pow_nonneg hA.le _)).mp
    rw [Real.sq_sqrt (by positivity),←pow_mul,mul_comm j 2,pow_mul,hAa]
  have hP (j : ℕ) : Real.sqrt (dyadicBound j:ℝ) ≤ a*G j := by
    have hpow : 1≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
    have he : (dyadicBound j:ℝ) ≤ 2*(2:ℝ)^j := by
      simp only [dyadicBound,Nat.cast_add,Nat.cast_pow,Nat.cast_two,Nat.cast_one]
      linarith only [hpow]
    refine (Real.sqrt_le_sqrt he).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num),hGP]
  have hb : G M≤Real.sqrt (n:ℝ) := by
    have hh : (2:ℝ)^M≤n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    dsimp only [G]
    rw [←hGP]
    exact Real.sqrt_le_sqrt hh
  have ha₁ : 1<a := by linarith only [haLow]
  have hgeom : (∑ k ∈ range (M+1), G k) ≤ (a/(a-1))*G M := by
    change (∑ k ∈ range (M+1), a^k) ≤ _
    have hh := geom_sum_mul a (M+1)
    simp only [pow_succ] at hh
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr ha₁)).mp
    change _ ≤ (a-1)*(a/(a-1)*a^M)
    calc
      _ = a^M*a-1 := by rw [mul_comm]; exact hh
      _ ≤ a^M*a := by linarith only
      _ = _ := by field_simp
  have ht : a*(a/(a-1))≤6 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (sub_pos.mpr ha₁)).mpr
    rw [←pow_two,hAa]
    linarith only [haLow]
  calc
    _ ≤ ∑ j ∈ range J,a*G (r+j) := sum_le_sum (fun j _ => hP (r+j))
    _ = a*(∑ j ∈ (range J).image (fun j => r+j),G j) := by rw [Finset.sum_image hinj.injOn,mul_sum]
    _ ≤ a*∑ j ∈ range (M+1),G j := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [G]; positivity)) hA.le
    _ ≤ a*((a/(a-1))*G M) := mul_le_mul_of_nonneg_left hgeom hA.le
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul ht hb (by dsimp [G]; positivity) (by norm_num)

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Filter
open scoped Topology

private noncomputable def dyadicDiscard (n : ℕ) : ℕ :=
  dyadicBound (Nat.log 2 ⌊(n:ℝ)^(49/50:ℝ)⌋₊)

private theorem dyadicDiscard_bounds (n : ℕ) (hn : 2≤n) :
    (n:ℝ)^(49/50:ℝ)/2 ≤ dyadicDiscard n ∧
      (dyadicDiscard n:ℝ) ≤ (n:ℝ)^(49/50:ℝ)+1 ∧
      Nat.log 2 ⌊(n:ℝ)^(49/50:ℝ)⌋₊ ≤ Nat.log 2 n := by
  let N : ℝ := n
  let U := N^(49/50:ℝ)
  let r := Nat.log 2 ⌊U⌋₊
  have hN₁ : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hU : 1≤U := Real.one_le_rpow hN₁ (by norm_num)
  have hD : 1≤⌊U⌋₊ := Nat.le_floor (by simpa using hU)
  have hPow : 2^r ≤ ⌊U⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hFloor := Nat.lt_floor_add_one U
  have hh := Nat.lt_pow_succ_log_self (by norm_num : 1<2) ⌊U⌋₊
  change ⌊U⌋₊ < 2^(r+1) at hh
  have hr : (⌊U⌋₊:ℝ)+1 ≤ 2*(2^r:ℕ) := by
    have h : ⌊U⌋₊+1 ≤ 2*2^r := by rw [pow_succ] at hh; omega
    exact_mod_cast h
  have hlo : U/2≤(dyadicBound r:ℝ) := by
    rw [dyadicBound,Nat.cast_add,Nat.cast_one]
    linarith only [hr,hFloor]
  have hhi : (dyadicBound r:ℝ)≤U+1 := by
    have hh : ((2^r:ℕ):ℝ) ≤ (⌊U⌋₊:ℝ) := Nat.cast_le.mpr hPow
    rw [dyadicBound,Nat.cast_add,Nat.cast_one]
    linarith only [hh,Nat.floor_le (show 0≤U by positivity)]
  have hUN : U ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁
      (show (49/50:ℝ)≤1 by norm_num)
  have hmd : ⌊U⌋₊≤n := (Nat.floor_le (by positivity : 0≤U)).trans hUN |> Nat.cast_le.mp
  exact ⟨hlo,hhi,Nat.log_mono_right hmd⟩

private theorem sharp_wide_and_cutoff_eventually :
    ∀ᶠ n : ℕ in atTop,
      (coprimeNarrowHeight n ≤ coprimeMiddle n) ∧
      coprimeNarrowHeight n ≤ (n:ℝ)^(7/40:ℝ) ∧
      ∀ X : ℕ, dyadicDiscard n ≤ X → (coprimeMiddle n:ℝ) ≤ (X:ℝ)^(19/100:ℝ) := by
  have hnT := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLog := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/120)).bound
    (show (0:ℝ)<1/16 by norm_num)
  have hnPow := (tendsto_rpow_atTop (show (0:ℝ)<43/15000 by norm_num)).comp hnT
  have hnPow' := (tendsto_rpow_atTop (show (0:ℝ)<1/120 by norm_num)).comp hnT
  filter_upwards [eventually_ge_atTop (2:ℕ),hnT.eventually hLog,hnPow.eventually_ge_atTop 2,
    hnPow'.eventually_ge_atTop 2] with n hn hLog hsp hsp'
  let N : ℝ := n
  have hN : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hN₀ := zero_lt_one.trans_le hN
  have hL := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+2))) (coprime_binaryLog_le n hn) 2
  have hL' : (coprimeLower n:ℝ) ≤ 16*(Real.log N)^2 := by
    simpa only [N,coprimeLower,Nat.cast_pow,mul_pow,show (4:ℝ)^2=16 by norm_num] using hL
  have hL'' : 16*(Real.log N)^2 ≤ N^(1/120:ℝ) := by
    change ‖(Real.log N)^(2:ℝ)‖ ≤ (1/16:ℝ)*‖N^(1/120:ℝ)‖ at hLog
    rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg hN₀.le _)] at hLog
    linarith only [hLog]
  have hW : coprimeNarrowHeight n≤N^(7/40:ℝ) := by
    unfold coprimeNarrowHeight
    refine (mul_le_mul_of_nonneg_right (hL'.trans hL'') (Real.rpow_nonneg hN₀.le _)).trans_eq ?_
    change N^(1/120:ℝ)*N^(1/6:ℝ)=_
    rw [←Real.rpow_add hN₀]
    norm_num
  have hP₁ : 1≤coprimeMiddle n := Nat.le_floor (by simpa using Real.one_le_rpow hN (by norm_num : (0:ℝ)≤11/60))
  have hHalf : N^(11/60:ℝ)/2≤(coprimeMiddle n:ℝ) := by
    have hh := Nat.lt_floor_add_one (N^(11/60:ℝ))
    have hP' : (1:ℝ)≤coprimeMiddle n := Nat.cast_le.mpr hP₁
    change N^(11/60:ℝ)<(coprimeMiddle n:ℝ)+1 at hh
    linarith only [hh,hP']
  have hW' : N^(7/40:ℝ)≤N^(11/60:ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    calc
      _ ≤ N^(7/40:ℝ)*N^(1/120:ℝ) :=
        mul_le_mul_of_nonneg_left hsp' (Real.rpow_nonneg hN₀.le _)
      _ = _ := by rw [←Real.rpow_add hN₀]; norm_num
  refine ⟨hW.trans (hW'.trans hHalf),hW,?_⟩
  intro X hX
  have hX' : N^(49/50:ℝ)/2≤(X:ℝ) :=
    (dyadicDiscard_bounds n hn).1.trans (Nat.cast_le.mpr hX)
  have hBase : N^(11/60:ℝ)≤(N^(49/50:ℝ)/2)^(19/100:ℝ) := by
    rw [Real.div_rpow (Real.rpow_nonneg hN₀.le _) (by norm_num),←Real.rpow_mul hN₀.le]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
    have h2 : (2:ℝ)^(19/100:ℝ)≤2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ)≤2 by norm_num) (show (19/100:ℝ)≤1 by norm_num)
    calc
      _ ≤ N^(11/60:ℝ)*N^(43/15000:ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans hsp) (Real.rpow_nonneg hN₀.le _)
      _ = _ := by rw [←Real.rpow_add hN₀]; norm_num
  exact (Nat.floor_le (Real.rpow_nonneg hN₀.le _)).trans
    (hBase.trans (Real.rpow_le_rpow (by positivity) hX' (by norm_num)))

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Filter Finset
open scoped Topology

private theorem coprimeBandEnvelope_eventually
    {C : ℝ} (hC : 0≤C) (E : ℕ → ℕ → ℕ → ℝ → ℂ)
    (hE : ∀ n q a, Continuous (E n q a))
    (hPoint : ∀ᶠ n : ℕ in atTop,
      ∀ q ∈ (Ioc (coprimeLower n) (coprimeMiddle n)).filter (fun q => q.Coprime n),
        ∀ a ∈ GoldbachBDH.num q,
          ∀ t ∈ Set.Icc (-radius n q (coprimeNarrowHeight n)) (radius n q (coprimeNarrowHeight n)),
            ‖E n q a t‖ ≤ C*(q:ℝ)*(n:ℝ)^(31/50:ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      coprimeBandEnergy n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n) (E n) ≤
        (32*C^2)*(n:ℝ)/(1+Real.log (n:ℝ))^3 := by
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLog := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<7/200)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [hPoint, eventually_ge_atTop (2:ℕ),coprimeNarrow_scales_eventually,
    sharp_wide_and_cutoff_eventually,hNat.eventually hLog,
    (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1] with n hPoint hn hSc hW hLog hl
  let N : ℝ := n
  let l := Real.log N
  let P := coprimeMiddle n
  have hN : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hNp := zero_lt_one.trans_le hN
  have hl₀ : 0≤l := by dsimp [l]; exact Real.log_nonneg hN
  have hl₁ : 1≤l := hl
  have hLp : 0<1+l := by positivity
  have hP : (P:ℝ)≤N^(11/60:ℝ) := Nat.floor_le (by positivity)
  have hP₁ : 1≤P := Nat.le_floor (by simpa using Real.one_le_rpow hN (by norm_num : (0:ℝ)≤11/60))
  have hlog : l^3≤N^(7/200:ℝ) := by
    change ‖l^(3:ℝ)‖≤1*‖N^(7/200:ℝ)‖ at hLog
    simpa only [Real.rpow_ofNat,Real.norm_of_nonneg (pow_nonneg hl₀ _),one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hNp.le _)] using hLog
  have hlog' : (1+l)^3≤8*N^(7/200:ℝ) := calc
    _ ≤ (2*l)^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hl₁]) _
    _ = 8*l^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by norm_num)
  refine (coprimeBandEnvelope hn hSc.1 hP₁ hSc.2.2.2.1 hC (E n) (hE n) hPoint).trans ?_
  have hp3 : (N^(11/60:ℝ))^3=N^(11/20:ℝ) := by
    rw [←Real.rpow_mul_natCast hNp.le]
    norm_num
  have hpow : N^(7/40:ℝ)*N^(6/25:ℝ)*N^(11/20:ℝ)*N^(7/200:ℝ)=N := by
    rw [←Real.rpow_add hNp,←Real.rpow_add hNp,←Real.rpow_add hNp]
    norm_num
  apply (le_div_iff₀ (pow_pos hLp _)).mpr
  change 4*C^2*coprimeNarrowHeight n*N^(6/25:ℝ)*(P:ℝ)^3*(1+l)^3 ≤ 32*C^2*N
  calc
    _ ≤ 4*C^2*N^(7/40:ℝ)*N^(6/25:ℝ)*(N^(11/60:ℝ))^3*(8*N^(7/200:ℝ)) := by
      gcongr
      · exact hW.2.1
    _ = 32*C^2*(N^(7/40:ℝ)*N^(6/25:ℝ)*N^(11/20:ℝ)*N^(7/200:ℝ)) := by rw [hp3]; ring
    _ = _ := by rw [hpow]

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Filter Finset GoldbachBDH GoldbachMajorArc
open scoped Topology

private theorem coprimeBandDiscard_eventually :
    ∀ᶠ n : ℕ in atTop,
      coprimeBandEnergy n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n)
        (shiftedPrimeSum (min n (dyadicDiscard n))) ≤
      48*(n:ℝ)/(1+Real.log (n:ℝ))^3 := by
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLog := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ)<1/50)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),coprimeNarrow_scales_eventually,coprimeMiddle_scales_eventually,
    hNat.eventually hLog,(Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1] with n hn hSc hMid hLog hl
  let N : ℝ := n
  let l := Real.log N
  let d := min n (dyadicDiscard n)
  have hN₁ : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hN₀ := zero_lt_one.trans_le hN₁
  have hD₁ : 1≤d := by
    apply le_min (by omega)
    unfold dyadicDiscard dyadicBound
    exact Nat.succ_le_succ (Nat.zero_le _)
  have hD₁' : (1:ℝ)≤d := Nat.cast_le.mpr hD₁
  have hd : (d:ℝ)≤N^(49/50:ℝ)+1 :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (dyadicDiscard_bounds n hn).2.1
  have hp : 1≤N^(49/50:ℝ) := Real.one_le_rpow hN₁ (by norm_num)
  have hD : (d:ℝ)≤2*N^(49/50:ℝ) := by linarith only [hd,hp]
  have hdl : Real.log d≤l := Real.log_le_log (zero_lt_one.trans_le hD₁')
    (Nat.cast_le.mpr (min_le_left _ _))
  have hW : 0≤coprimeNarrowHeight n := hSc.2.2.2.1
  have hWV := hSc.2.2.2.2.1
  have hVn := hSc.2.2.2.2.2.1
  have hSep := hSc.2.2.2.2.2.2
  have hR := (mul_le_mul_of_nonneg_right (show (coprimeMiddle n:ℝ)≤coprimeUpper n by exact_mod_cast hMid.2)
    hW).trans (mul_le_mul_of_nonneg_left hWV (Nat.cast_nonneg _))
  have hE := coprimeBandActualEnergy (d:=d) hSc.1 hW (hWV.trans_lt hVn) (show
    2*(coprimeMiddle n:ℝ)*coprimeNarrowHeight n<n by linarith only [hR,hSep])
  have hM : weightEnergy d ≤ 6*N^(49/50:ℝ)*l := by
    have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    norm_num at hlog
    refine (energy_bound d hD₁).trans ?_
    calc
      _ ≤ (3*(2*N^(49/50:ℝ)))*l := by
        gcongr
      _ = _ := by ring
  have hl₁ : 1≤l := hl
  have hl₀ : 0≤l := zero_le_one.trans hl₁
  have hLpos : 0<1+l := by positivity
  have hLog' : l^4≤N^(1/50:ℝ) := by
    change ‖l^(4:ℝ)‖≤1*‖N^(1/50:ℝ)‖ at hLog
    simpa only [Real.rpow_ofNat,Real.norm_of_nonneg (pow_nonneg hl₀ _),one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hN₀.le _)] using hLog
  have hL : l*(1+l)^3≤8*N^(1/50:ℝ) := calc
    _ ≤ l*(2*l)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hl₁]) _) hl₀
    _ = 8*l^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLog' (by norm_num)
  refine (hE.trans hM).trans ?_
  apply (le_div_iff₀ (pow_pos hLpos _)).mpr
  calc
    _ = (6*N^(49/50:ℝ))*(l*(1+l)^3) := by ring
    _ ≤ (6*N^(49/50:ℝ))*(8*N^(1/50:ℝ)) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = 48*(N^(49/50:ℝ)*N^(1/50:ℝ)) := by ring
    _ = 48*N := by
      have hPow : N^(49/50:ℝ)*N^(1/50:ℝ)=N := by rw [←Real.rpow_add hN₀]; norm_num
      rw [hPow]

end GoldbachCoprimeNarrow



namespace GoldbachCoprimeNarrow

open Finset
open scoped Topology

private noncomputable def reciprocalSeries : ℝ := ∑' k : ℕ, (k:ℝ)^(-7/4:ℝ)

private theorem conductor_multiple_tail {B : ℝ} (hB : 0 ≤ B)
    (htot : ∀ q : ℕ, 0 < q → (q:ℝ)/(q.totient:ℝ) ≤ B*(q:ℝ)^(1/16:ℝ))
    (S : Finset ℕ) {L D : ℕ} (hL : 0 < L) (hD : 0 < D)
    (hS : ∀ q ∈ S,L<q ∧ D∣q) :
    (∑ q ∈ S,(D:ℝ)^(3/2:ℝ)/(q.totient:ℝ)^2) ≤
      B^2*reciprocalSeries*(L:ℝ)^(-1/8:ℝ) := by
  have hdR : 0<(D:ℝ) := by exact_mod_cast hD
  have hdR' : 1≤(D:ℝ) := by exact_mod_cast hD
  have hlR : 0<(L:ℝ) := by exact_mod_cast hL
  have hinj : Set.InjOn (fun q : ℕ => q/D) (S:Set ℕ) := by
    intro q hq r hr he
    change q/D=r/D at he
    rw [← Nat.div_mul_cancel (hS q hq).2,← Nat.div_mul_cancel (hS r hr).2,he]
  have hpoint (q : ℕ) (hq : q∈S) :
      (D:ℝ)^(3/2:ℝ)/(q.totient:ℝ)^2 ≤
        (B^2*(L:ℝ)^(-1/8:ℝ))*((q/D:ℕ):ℝ)^(-7/4:ℝ) := by
    obtain ⟨hqL,hqD⟩ := hS q hq
    have hq0 : 0<q := hL.trans hqL
    have hqR : 0<(q:ℝ) := by exact_mod_cast hq0
    have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hInv : (q.totient:ℝ)⁻¹ ≤ B*(q:ℝ)^(-15/16:ℝ) := by
      calc
        _ = ((q:ℝ)/(q.totient:ℝ))/(q:ℝ) := by field_simp
        _ ≤ (B*(q:ℝ)^(1/16:ℝ))/(q:ℝ) :=
          div_le_div_of_nonneg_right (htot q hq0) hqR.le
        _ = _ := by rw [mul_div_assoc,←Real.rpow_sub_one hqR.ne']; norm_num
    have hφ' : 1/(q.totient:ℝ)^2 ≤ B^2*(q:ℝ)^(-15/8:ℝ) := by
      have h := pow_le_pow_left₀ (inv_nonneg.mpr hφ.le) hInv 2
      rw [inv_pow,mul_pow,←Real.rpow_mul_natCast hqR.le] at h
      norm_num at h
      simpa only [one_div,neg_div] using h
    have hcut : (q:ℝ)^(-1/8:ℝ) ≤ (L:ℝ)^(-1/8:ℝ) :=
      Real.rpow_le_rpow_of_nonpos hlR (Nat.cast_le.mpr hqL.le) (by norm_num)
    let k := q/D
    have hcast : (q:ℝ)=(D:ℝ)*(k:ℝ) := by
      exact_mod_cast (by rw [mul_comm,Nat.div_mul_cancel hqD] : q=D*(q/D))
    calc
      _ ≤ (D:ℝ)^(3/2:ℝ)*(B^2*(q:ℝ)^(-15/8:ℝ)) := by
        simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hφ'
          (Real.rpow_nonneg hdR.le _)
      _ = (D:ℝ)^(3/2:ℝ)*(B^2*((q:ℝ)^(-1/8:ℝ)*(q:ℝ)^(-7/4:ℝ))) := by
        rw [←Real.rpow_add hqR]; norm_num
      _ ≤ (D:ℝ)^(3/2:ℝ)*(B^2*((L:ℝ)^(-1/8:ℝ)*(q:ℝ)^(-7/4:ℝ))) := by
        gcongr
      _ = (D:ℝ)^(-1/4:ℝ)*(B^2*(L:ℝ)^(-1/8:ℝ))*((k:ℝ)^(-7/4:ℝ)) := by
        have he : (D:ℝ)^(3/2:ℝ)*(D:ℝ)^(-7/4:ℝ)=(D:ℝ)^(-1/4:ℝ) := by
          rw [←Real.rpow_add hdR]
          norm_num
        rw [hcast,Real.mul_rpow hdR.le (Nat.cast_nonneg k),←he]
        ring
      _ ≤ _ := by
        have h := Real.rpow_le_one_of_one_le_of_nonpos hdR' (by norm_num : (-1/4:ℝ)≤0)
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (by positivity) h) (by positivity)
  have hSum : Summable (fun k : ℕ => (k:ℝ)^(-7/4:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  calc
    _ ≤ ∑ q ∈ S,(B^2*(L:ℝ)^(-1/8:ℝ))*((q/D:ℕ):ℝ)^(-7/4:ℝ) :=
      sum_le_sum hpoint
    _ = (B^2*(L:ℝ)^(-1/8:ℝ))*∑ k ∈ S.image (fun q => q/D),(k:ℝ)^(-7/4:ℝ) := by
      rw [←Finset.mul_sum,Finset.sum_image hinj]
    _ ≤ (B^2*(L:ℝ)^(-1/8:ℝ))*reciprocalSeries :=
      mul_le_mul_of_nonneg_left (hSum.sum_le_tsum _ (fun k _ => by positivity)) (by positivity)
    _ = _ := by ring

end GoldbachCoprimeNarrow



namespace GoldbachCoprimeNarrow

open GoldbachSignedPairs GoldbachTwistedMellin
open B13BilateralVaughanReductionProof.DyadicMixedB4CharacterFactorBound

private theorem coprime_unitPair_norm_le {q n : ℕ} [NeZero q]
    (h : n.Coprime q) (χ ψ : DirichletCharacter ℂ q) :
    ‖unitPair χ ψ (n:ZMod q)‖ ≤
      ((χ.conductor.lcm ψ.conductor:ℕ):ℝ)^(3/2:ℝ)/(q.totient:ℝ)^2 := by
  let D := χ.conductor.lcm ψ.conductor
  have hd : 0<D := Nat.pos_of_ne_zero (Nat.lcm_ne_zero χ.conductor_ne_zero ψ.conductor_ne_zero)
  have hD : 0<(D:ℝ) := Nat.cast_pos.mpr hd
  have hχ : χ.conductor≤D := Nat.le_of_dvd hd (Nat.dvd_lcm_left ..)
  have hψ : ψ.conductor≤D := Nat.le_of_dvd hd (Nat.dvd_lcm_right ..)
  have hprod : (χ*ψ).conductor≤D := Nat.le_of_dvd hd
    (DirichletCharacter.conductor_mul_dvd_lcm_conductor χ ψ)
  have hWeight (α : DirichletCharacter ℂ q) (ha : α.conductor≤D) :
      ‖additiveWeight 1 α‖≤Real.sqrt (D:ℝ)/(q.totient:ℝ) := by
    rw [additiveWeight_one_eq_gauss,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (norm_dirichlet_gauss_standard α⁻¹).trans
    rw [DirichletCharacter.conductor_inv]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr ha)
  have hunit : IsUnit (-(n:ZMod q)) := ((ZMod.isUnit_iff_coprime n q).mpr h).neg
  have hx : ‖gaussSum (χ*ψ) (ZMod.stdAddChar.mulShift (-(n:ZMod q)))‖ ≤ Real.sqrt (D:ℝ) := by
    rw [← hunit.unit_spec,gaussSum_mulShift_eq,norm_mul,
      ((χ*ψ)⁻¹).unit_norm_eq_one hunit.unit,one_mul]
    exact (norm_dirichlet_gauss_standard (χ*ψ)).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hprod))
  rw [unitPair_eq_gauss,norm_mul,norm_mul]
  calc
    _ ≤ (Real.sqrt (D:ℝ)/(q.totient:ℝ))*(Real.sqrt (D:ℝ)/(q.totient:ℝ))*Real.sqrt (D:ℝ) := by
      gcongr
      · exact hWeight χ hχ
      · exact hWeight ψ hψ
    _ = _ := by
      have he : Real.sqrt (D:ℝ)*Real.sqrt (D:ℝ)*Real.sqrt (D:ℝ)=(D:ℝ)^(3/2:ℝ) := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_add hD,←Real.rpow_add hD]
        norm_num
      rw [show (Real.sqrt (D:ℝ)/(q.totient:ℝ))*(Real.sqrt (D:ℝ)/(q.totient:ℝ))*Real.sqrt (D:ℝ) =
        (Real.sqrt (D:ℝ)*Real.sqrt (D:ℝ)*Real.sqrt (D:ℝ))/(q.totient:ℝ)^2 by ring,he]

end GoldbachCoprimeNarrow


namespace GoldbachCoprimeNarrow

open Finset GoldbachBDH GoldbachMajorArc GoldbachSignedPairs
open scoped Classical

private noncomputable def liftedRationalWeight (q a : ℕ) (i : GlobalMode) : ℂ :=
  if hq : q ≠ 0 then
    let _ : NeZero q := ⟨hq⟩
    if globalLevel i ∣ q then rationalWeight q a (globalLift q i) else 0
  else 0

private theorem liftedRational_pair_eq (n q : ℕ) (hq : 0<q) (i j : GlobalMode) :
    (∑ a ∈ num q,liftedRationalWeight q a i*liftedRationalWeight q a j*
      phase (-(n:ℝ)*((a:ℝ)/q))) = globalPairCoefficient n q i j := by
  let _ : NeZero q := ⟨hq.ne'⟩
  by_cases hi : globalLevel i ∣ q
  · by_cases hj : globalLevel j ∣ q
    · simp only [liftedRationalWeight,dite_eq_left hq.ne',if_pos hi,if_pos hj,globalPairCoefficient,
        if_pos (And.intro hi hj)]
      change pairCoefficient (num q) (fun a : ℕ => (a:ℝ)/q) n (rationalWeight q)
        (globalLift q i) (globalLift q j) = _
      simpa only [num] using (rational_pair_eq_unitPair (q:=q) n
        (globalLift q i) (globalLift q j)).trans
        (unitPair_eq_peer_coefficient (modeCharacter q (globalLift q i))
          (modeCharacter q (globalLift q j)) n)
    · simp [liftedRationalWeight,globalPairCoefficient,hq.ne',hj]
  · simp [liftedRationalWeight,globalPairCoefficient,hq.ne',hi]

private theorem globalPairCoefficient_coprime_tail (n A B : ℕ) (hA : 0<A)
    (i j : GlobalMode) (hi : 0<globalLevel i) (hj : 0<globalLevel j) :
    (∑ q ∈ (Ioc A B).filter (fun q => q.Coprime n),‖globalPairCoefficient n q i j‖) ≤
      72^2*reciprocalSeries*(A:ℝ)^(-1/8:ℝ) := by
  let _ : NeZero (globalLevel i) := ⟨hi.ne'⟩
  let _ : NeZero (globalLevel j) := ⟨hj.ne'⟩
  let D := (globalLevel i).lcm (globalLevel j)
  let Q := (Ioc A B).filter (fun q => q.Coprime n)
  let S := Q.filter (fun q => D∣q)
  have hD : 0<D := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hi.ne' hj.ne')
  have hSum : (∑ q ∈ Q,‖globalPairCoefficient n q i j‖) =
      ∑ q ∈ S,‖globalPairCoefficient n q i j‖ := by
    symm
    rw [show S=Q.filter (fun q => D∣q) from rfl,sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases h : D∣q
    · rw [if_pos h]
    · rw [if_neg h]
      have hq0 : q ≠ 0 := (hA.trans (mem_Ioc.mp (mem_filter.mp hq).1).1).ne'
      have hd : ¬(globalLevel i ∣ q ∧ globalLevel j ∣ q) := fun hh => h (Nat.lcm_dvd hh.1 hh.2)
      simp [globalPairCoefficient,hq0,hd]
  rw [hSum]
  refine (sum_le_sum (fun q hq => ?_)).trans
    (conductor_multiple_tail (B:=72) (by norm_num) ?_ S hA hD
      (fun q hq => ⟨(mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1,(mem_filter.mp hq).2⟩))
  · obtain ⟨hq,hDq⟩ := mem_filter.mp hq
    have hq0 := hA.trans (mem_Ioc.mp (mem_filter.mp hq).1).1
    let _ : NeZero q := ⟨hq0.ne'⟩
    have hqi : globalLevel i ∣ q := (Nat.dvd_lcm_left ..).trans hDq
    have hqj : globalLevel j ∣ q := (Nat.dvd_lcm_right ..).trans hDq
    let χ := modeCharacter q (globalLift q i)
    let ψ := modeCharacter q (globalLift q j)
    have hχ : χ.conductor ∣ globalLevel i := by
      dsimp [χ]
      rw [modeCharacter_globalLift hqi,DirichletCharacter.conductor_changeLevel]
      exact (globalSourceCharacter i).conductor_dvd_level
    have hψ : ψ.conductor ∣ globalLevel j := by
      dsimp [ψ]
      rw [modeCharacter_globalLift hqj,DirichletCharacter.conductor_changeLevel]
      exact (globalSourceCharacter j).conductor_dvd_level
    have hcond : χ.conductor.lcm ψ.conductor≤D :=
      Nat.le_of_dvd hD (Nat.lcm_dvd (hχ.trans (Nat.dvd_lcm_left ..)) (hψ.trans (Nat.dvd_lcm_right ..)))
    have he : globalPairCoefficient n q i j = unitPair χ ψ (n:ZMod q) := by
      simp only [globalPairCoefficient,dite_eq_left hq0.ne',if_pos (And.intro hqi hqj)]
      exact (unitPair_eq_peer_coefficient χ ψ n).symm
    rw [he]
    exact (coprime_unitPair_norm_le (mem_filter.mp hq).2.symm χ ψ).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hcond)
        (by norm_num)) (by positivity))
  · intro q hq
    convert DeepThreeQuarters.totient_ratio_le_rpow (ε:=(1/16:ℝ)) (by norm_num) q hq using 2
    norm_num

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Filter MeasureTheory GoldbachSignedPairs GoldbachBDH GoldbachMajorArc
open scoped Classical Topology

private theorem sharpBand_model_norm {ι : Type*} (n A B : ℕ) (W : ℝ) (S : Finset ι)
    (i : ι → GlobalMode) (f : ι → ℝ → ℂ) (d : ι → ℝ)
    (hA : 0<A) (hW : 0≤W) (hi : ∀ j ∈ S,0<globalLevel (i j))
    (hf : ∀ i, Continuous (f i)) (hd : ∀ j ∈ S,0≤d j)
    (hE : ∀ (j : ι), j∈S → ∀ R : ℝ,0≤R →
      (∫ t in Set.Icc (-R) R, ‖f j t‖^2) ≤ (d j)^2) :
    ‖coprimeBandSigned n A B W (fun q a t => ∑ j ∈ S,liftedRationalWeight q a (i j)*f j t)‖ ≤
      (72^2*reciprocalSeries*(A:ℝ)^(-1/8:ℝ))*(∑ j ∈ S,d j)^2 := by
  let Q := (Ioc A B).filter (fun q => q.Coprime n)
  have HQ (q : ℕ) (hq : q∈Q) : 0<q := hA.trans (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [coprimeBandSigned_modePairs n A B W S (fun q a j => liftedRationalWeight q a (i j)) f hf]
  have he :
      (∑ j ∈ S,∑ k ∈ S,∑ q ∈ Q,
        (∑ a ∈ num q,liftedRationalWeight q a (i j)*liftedRationalWeight q a (i k)*
          phase (-(n:ℝ)*((a:ℝ)/q))) * normalizedPairKernel (radius n q W) n (f j) (f k)) =
      ∑ j ∈ S,∑ k ∈ S,∑ q ∈ Q,globalPairCoefficient n q (i j) (i k) *
        normalizedPairKernel (radius n q W) n (f j) (f k) := by
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => sum_congr rfl (fun q hq => ?_)))
    rw [liftedRational_pair_eq n q (HQ q hq)]
  change ‖_‖≤_
  rw [he]
  have hs := norm_weighted_pair_difference S Q d
    (fun q j k => globalPairCoefficient n q (i j) (i k))
    (fun q j k => normalizedPairKernel (radius n q W) n (f j) (f k))
    (C:=1) hd (by norm_num)
    (fun j hj k hk => globalPairCoefficient_coprime_tail n A B hA (i j) (i k) (hi j hj) (hi k hk))
    (fun q _ j hj k hk => by
      have hR : 0≤radius n q W := by unfold radius; positivity
      simpa only [one_mul] using normalizedPairKernel_le hR (hd j hj) (hd k hk) (hf j) (hf k)
        (hE j hj _ hR) (hE k hk _ hR))
  simpa only [one_mul] using hs

private theorem coprimeLower_tendsto : Tendsto (fun n : ℕ => (coprimeLower n:ℝ)) atTop atTop := by
  have ht : Tendsto coprimeLower atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (2^a)] with n hn
    have hh : a≤Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    unfold coprimeLower
    have hSq : Nat.log 2 (n+2) ≤ (Nat.log 2 (n+2))^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) _
    exact hh.trans hSq
  exact (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht

private theorem coprimeBandSigned_model_eventually (G : ℕ → ℕ → ℕ → ℝ → ℂ)
    (hG : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ‖coprimeBandSigned n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n) (G n)‖ ≤
        C*(n:ℝ)*(coprimeLower n:ℝ)^(-1/8:ℝ)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n : ℕ in atTop, Even n →
      -(δ*(n:ℝ)) ≤
        (coprimeBandSigned n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n) (G n)).re := by
  intro δ hδ
  obtain ⟨C,hC,hG⟩ := hG
  have hT := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/8 by norm_num)).comp coprimeLower_tendsto
  have hSmall := (tendsto_order.mp hT).2 (δ/C) (by positivity)
  filter_upwards [hG,hSmall] with n hn hs _
  have hh : C*(coprimeLower n:ℝ)^(-1/8:ℝ) ≤ δ := by
    have he : (coprimeLower n:ℝ)^(-1/8:ℝ) ≤ δ/C := by
      simpa only [neg_div] using (show (coprimeLower n:ℝ)^(-(1/8:ℝ))<δ/C from hs).le
    nlinarith only [(le_div_iff₀ hC).mp he]
  let z := coprimeBandSigned n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n) (G n)
  have hz : ‖z‖≤δ*(n:ℝ) := by
    refine hn.trans ?_
    calc
      _ = (C*(coprimeLower n:ℝ)^(-1/8:ℝ))*(n:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
  change -(δ*(n:ℝ))≤z.re
  have he : -z.re≤‖z‖ := by simpa only [abs_neg] using
    (le_abs_self (-z.re)).trans (by rw [abs_neg]; exact Complex.abs_re_le_norm _)
  linarith only [hz,he]

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Goldbach GoldbachDensitySlices GoldbachTypeII GoldbachTwistedMellin OAI.Ostmann
open scoped Classical

private def ostmannTag {Q : ℕ} (i : ↥(primitiveNonprincipalFamily Q)) :
    PrimitiveComplexCharacter :=
  ⟨i.val.1.val+1,Nat.succ_pos _,i.val.2,
    (mem_primitiveNonprincipalFamily.mp i.property).1,
    (mem_primitiveNonprincipalFamily.mp i.property).2⟩

private theorem ostmannTag_injective (Q : ℕ) :
    Function.Injective (ostmannTag (Q:=Q)) := by
  intro i j h
  have hq : i.val.1=j.val.1 :=
    Fin.ext (Nat.add_right_cancel (congrArg PrimitiveComplexCharacter.modulus h))
  have he := congrArg
    (fun k : PrimitiveComplexCharacter => (⟨k.modulus,k.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q)) h
  exact Subtype.ext (Sigma.ext hq (Sigma.mk.inj_iff.mp he).2)

private theorem nonprincipal_family_raw_density :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1≤Q → ∀ {σ T : ℝ}, (1/2:ℝ)≤σ → σ≤1 → 2≤T →
      (∑ r ∈ familyZeroTags Q σ T,(analyticOrderNatAt (regularizedL r.1.2) r.2 : ℝ)) ≤
        C*((Q:ℝ)^2*T)^(4*(1-σ))*(Real.log ((Q:ℝ)*T))^13 := by
  obtain ⟨C,hC,hCount⟩ := V1eq.V1xi
  refine ⟨C,hC,?_⟩
  intro Q hQ σ T hσ hσ₁ hT
  let F := (primitiveNonprincipalFamily Q).attach
  let j : (↥(primitiveNonprincipalFamily Q)) ↪ PrimitiveComplexCharacter :=
    ⟨ostmannTag,ostmannTag_injective Q⟩
  let S := F.map j
  have hS : ∀ c∈S,c.modulus≤Q := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_map.mp hc
    exact i.val.1.isLt
  have hFam :
      (∑ r ∈ familyZeroTags Q σ T,(analyticOrderNatAt (regularizedL r.1.2) r.2 : ℝ)) ≤
      ∑ c∈S,((V1 c).count σ T:ℝ) := by
    rw [familyZeroTags,Finset.sum_sigma,show S=F.map j from rfl,Finset.sum_map]
    rw [←Finset.sum_attach (s:=primitiveNonprincipalFamily Q)]
    apply sum_le_sum
    intro i _
    have hi := GoldbachScaledDensity.densityZeros_order_le_ostmann_count i
      (show 0<σ by linarith only [hσ]) (le_refl T)
    have ht : (∑ ρ ∈ densityZeros i.val.2 σ T, analyticOrderNatAt (regularizedL i.val.2) ρ) ≤
        (V1 (j i)).count σ T := hi
    exact_mod_cast ht
  exact hFam.trans (hCount Q hQ T σ hT hσ hσ₁ S hS)

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Goldbach GoldbachSmoothing GoldbachGRHWindow
open scoped ComplexConjugate Classical

private noncomputable def sharpPrimeBlock (a b q c : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioc a b, (GoldbachMajorArc.primeWeight k:ℂ) *
    GoldbachMajorArc.phase ((k:ℝ)*(t+(c:ℝ)/q))

private noncomputable def sharpFullCharacter {q : ℕ} [NeZero q]
    (X a b : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  let γ := 2*Real.pi*t
  principalFlag χ*GoldbachTwistedMellin.transform a b γ 1 -
    GoldbachTwistedMellin.fixedZeroTerm χ a b (X:ℝ) γ

private noncomputable def sharpFullBlock (X a b q c : ℕ) (t : ℝ) : ℂ :=
  if hq : q ≠ 0 then
    let _ : NeZero q := ⟨hq⟩
    ∑ χ : DirichletCharacter ℂ q, GoldbachTwistedMellin.additiveWeight (c:ZMod q) χ *
      sharpFullCharacter X a b χ t
  else 0

private theorem sharpWeight_bound {q : ℕ} [NeZero q] (c : ZMod q) (χ : DirichletCharacter ℂ q) :
    ‖GoldbachTwistedMellin.additiveWeight c χ‖ ≤ (q:ℝ)/q.totient := by
  rw [GoldbachTwistedMellin.weight_expansion,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ (_ : ZMod q), (1:ℝ) := by
      apply sum_le_sum
      intro r _
      rw [norm_mul,Complex.norm_conj,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
      exact χ.norm_le_one _
    _ = _ := by simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]

private theorem sharpPrimeBlock_character (a b q c : ℕ) [NeZero q] (t : ℝ) :
    sharpPrimeBlock a b q c t =
      (∑ χ : DirichletCharacter ℂ q, GoldbachTwistedMellin.additiveWeight (c:ZMod q) χ *
        (∑ k ∈ Ioc a b,(primeLog k*GoldbachTwistedMellin.phase (2*Real.pi*t) k)*χ (k:ZMod q))) +
      ∑ k ∈ (Ioc a b).filter (fun k : ℕ => ¬IsUnit (k:ZMod q)),
        (primeLog k*GoldbachTwistedMellin.phase (2*Real.pi*t) k)*ZMod.stdAddChar ((c:ZMod q)*(k:ZMod q)) := by
  rw [←GoldbachTwistedMellin.sum_character_transfer]
  unfold sharpPrimeBlock
  apply sum_congr rfl
  intro k _
  rw [mul_assoc,GoldbachTwistedMellin.rational_phase]
  change primeLog k * GoldbachMajorArc.phase ((k:ℝ)*(t+(c:ℝ)/q)) =
    primeLog k * DeepThreeQuarters.geometricPhase ((k:ℝ)*((c:ℝ)/q+t))
  congr 1
  unfold GoldbachMajorArc.phase DeepThreeQuarters.geometricPhase
  congr 1
  push_cast
  ring

private theorem sharpBlock_explicit_error :
    ∃ C : ℝ, 0<C ∧ ∀ (n X a b q c : ℕ) [NeZero q], 1≤X → X≤a → a<b → b+1≤2*X →
      b≤n → q≤n → ∀ t : ℝ, |2*Real.pi*t|≤1 →
      |2*Real.pi*t| *(X:ℝ) ≤ 8*(n:ℝ)^(7/40:ℝ) →
      ‖sharpPrimeBlock a b q c t-sharpFullBlock X a b q c t‖ ≤ C*(q:ℝ)*(n:ℝ)^(61/100:ℝ) := by
  obtain ⟨K,hK,hModel⟩ := GoldbachTwistedMellin.fixed_dyadic_model (d:=1/400) (by norm_num) (by norm_num)
  obtain ⟨D,hD,hLog⟩ := GoldbachTwistedMellin.quartic_log_scale (e:=1/100) (by norm_num)
  refine ⟨(6000*K+10)*D,by positivity,?_⟩
  intro n X a b q c _ hX ha hab hb hbn hqn t ht hAmp
  let N : ℝ := n
  let L := GoldbachTwistedMellin.logScale N
  let γ := 2*Real.pi*t
  let F (χ : DirichletCharacter ℂ q) :=
    ∑ k ∈ Ioc a b,(primeLog k*GoldbachTwistedMellin.phase γ k)*χ (k:ZMod q)
  let R (χ : DirichletCharacter ℂ q) :=
    ∑ k ∈ Ioc a b,twistedCoefficient χ k*GoldbachTwistedMellin.phase γ k
  let U := ∑ k ∈ (Ioc a b).filter (fun k : ℕ => ¬IsUnit (k:ZMod q)),
    (primeLog k*GoldbachTwistedMellin.phase γ k)*ZMod.stdAddChar ((c:ZMod q)*(k:ZMod q))
  let w (χ : DirichletCharacter ℂ q) := GoldbachTwistedMellin.additiveWeight (c:ZMod q) χ
  have hN : 1 ≤ n := hX.trans (ha.trans (hab.le.trans hbn))
  have hNR : 1≤N := Nat.cast_le.mpr hN
  have hNp := zero_lt_one.trans_le hNR
  have hL : 1≤L := GoldbachTwistedMellin.logScale_one hNR
  have hL₀ : 0≤L := zero_le_one.trans hL
  have hXr : 1≤(X:ℝ) := Nat.cast_le.mpr hX
  have hXn : (X:ℝ)≤N := Nat.cast_le.mpr (ha.trans (hab.le.trans hbn))
  have hqn' : (q:ℝ)≤N := Nat.cast_le.mpr hqn
  have hq₀ : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hqφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  obtain ⟨hLogQ,hLogH⟩ := GoldbachTwistedMellin.log_window_scale hXr hXn hqn'
  have hLogQ₀ : 0≤GoldbachTwistedMellin.logBudget q (X:ℝ) := by
    unfold GoldbachTwistedMellin.logBudget
    linarith only [Goldbach.logHeight_ge_one q (GoldbachTwistedMellin.heightCut X)]
  let V := N^(7/80:ℝ)
  let Y := N^(237/400:ℝ)
  have hV : 1≤V := Real.one_le_rpow hNR (by norm_num)
  have hY : 1≤Y := Real.one_le_rpow hNR (by norm_num)
  have hV0 := zero_le_one.trans hV
  have hY₀ := zero_le_one.trans hY
  have hS : Real.sqrt (1+4*|γ| *(X:ℝ))≤6*V := by
    have hE : V^2=N^(7/40:ℝ) := by dsimp only [V]; rw [←Real.rpow_mul_natCast hNp.le]; norm_num
    have hZ : 1 + 4*|γ| *(X:ℝ) ≤ (6*V)^2 := by
      rw [mul_pow,hE]
      have hV' : 1≤N^(7/40:ℝ) := Real.one_le_rpow hNR (by norm_num)
      change |γ| *(X:ℝ) ≤ 8*N^(7/40:ℝ) at hAmp
      nlinarith only [hV',hAmp]
    exact (Real.sqrt_le_sqrt hZ).trans_eq (Real.sqrt_sq (by positivity))
  have hS' : 1+Real.sqrt (1+4*|γ| *(X:ℝ))+Real.log (GoldbachTwistedMellin.heightCut X) ≤ 15*L*V := by
    have hLV : L≤L*V := le_mul_of_one_le_right hL₀ hV
    have hVL : V≤L*V := le_mul_of_one_le_left hV0 hL
    linarith only [hS,hLogH,hLV,hVL,hL]
  have hPow : (X:ℝ)^(1/2+2*(1/400:ℝ)) * V≤Y := by
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hXn (by norm_num)) hV0).trans_eq ?_
    dsimp [V,Y]
    rw [←Real.rpow_add hNp]
    norm_num
  have h1 (χ : DirichletCharacter ℂ q) : ‖F χ-R χ‖≤2*Y*L^3 := by
    have hs := GoldbachTwistedMellin.prime_removal χ a b n hbn hN γ
    have hsq : Real.sqrt (n:ℝ)≤Y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hNR (by norm_num)
    have hl : Real.log (n:ℝ)≤L := GoldbachTwistedMellin.log_le_scale hNR
    refine hs.trans ?_
    calc
      _ ≤ 2*Y*L := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) (by positivity)
  have h2 (χ : DirichletCharacter ℂ q) : ‖R χ-sharpFullCharacter X a b χ t‖≤(1500*K)*Y*L^3 := by
    have hbR : (b:ℝ)+1≤2*(X:ℝ) := by exact_mod_cast hb
    have haR : (X:ℝ)≤a := Nat.cast_le.mpr ha
    have hba : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b from hab)
    refine (hModel q χ a b (X:ℝ) γ hXr haR hba hbR ht).trans ?_
    have hbLog : 0≤Real.log (GoldbachTwistedMellin.heightCut (X:ℝ)) :=
      Real.log_nonneg (by linarith only [GoldbachTwistedMellin.heightCut_ge hXr,hXr])
    have hGeo : 0≤1+Real.sqrt (1+4*|γ| *(X:ℝ))+Real.log (GoldbachTwistedMellin.heightCut X) := by positivity
    calc
      _ ≤ K*(X:ℝ)^(1/2+2*(1/400:ℝ))*(10*L)^2*(15*L*V) := by gcongr
      _ = (1500*K)*((X:ℝ)^(1/2+2*(1/400:ℝ))*V)*L^3 := by ring
      _ ≤ _ := by gcongr
  have hU : ‖U‖≤L := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ = ∑ k ∈ (Ioc a b).filter (fun k : ℕ => ¬IsUnit (k:ZMod q)),‖primeLog k‖ := by
        simp only [norm_mul,GoldbachTwistedMellin.norm_phase,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
      _ ≤ Real.log (q:ℝ) := GoldbachGRHWindow.primeLog_nonunit_mass_le _
      _ ≤ Real.log N := Real.log_le_log hq₀ hqn'
      _ ≤ L := GoldbachTwistedMellin.log_le_scale hNR
  have hCard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [←Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hEq : sharpPrimeBlock a b q c t-sharpFullBlock X a b q c t =
      (∑ χ : DirichletCharacter ℂ q,w χ*(F χ-sharpFullCharacter X a b χ t))+U := by
    rw [sharpPrimeBlock_character,sharpFullBlock,dite_eq_left (NeZero.ne q)]
    simp only [w,F,U,γ,mul_sub,sum_sub_distrib]
    abel
  rw [hEq]
  have hF (χ : DirichletCharacter ℂ q) : ‖F χ-sharpFullCharacter X a b χ t‖≤(1500*K+2)*Y*L^3 := by
    rw [show F χ-sharpFullCharacter X a b χ t =
      (F χ-R χ)+(R χ-sharpFullCharacter X a b χ t) by ring]
    calc
      _ ≤ ‖F χ-R χ‖+‖R χ-sharpFullCharacter X a b χ t‖ := norm_add_le ..
      _ ≤ 2*Y*L^3+(1500*K)*Y*L^3 := add_le_add (h1 χ) (h2 χ)
      _ = _ := by ring
  have hBound :
      ‖∑ χ : DirichletCharacter ℂ q,w χ*(F χ-sharpFullCharacter X a b χ t)‖ ≤
        (q:ℝ)*((1500*K+2)*Y*L^3) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q,(q:ℝ)/q.totient*((1500*K+2)*Y*L^3) := by
        apply sum_le_sum
        intro χ _
        rw [norm_mul]
        exact mul_le_mul (sharpWeight_bound _ _) (hF χ) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [sum_const,card_univ,hCard,nsmul_eq_mul]; field_simp
  calc
    _ ≤ (q:ℝ)*((1500*K+2)*Y*L^3)+L := (norm_add_le ..).trans (add_le_add hBound hU)
    _ ≤ (1500*K+3)*(q:ℝ)*Y*L^4 := by
      have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
      have hL4 : L≤L^4 := le_self_pow₀ hL (by decide)
      have hL3 : L^3≤L^4 := pow_le_pow_right₀ hL (by decide)
      have hT : L≤(q:ℝ)*Y*L^4 := by
        exact hL4.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hq1 hY))
      have hA := mul_le_mul_of_nonneg_left hL3 (show 0≤(1500*K+2)*(q:ℝ)*Y by positivity)
      nlinarith only [hT,hA]
    _ ≤ (1500*K+3)*(q:ℝ)*Y*(D*N^(1/100:ℝ)) := mul_le_mul_of_nonneg_left (hLog N hNR) (by positivity)
    _ = ((1500*K+3)*D)*(q:ℝ)*N^(241/400:ℝ) := by
      dsimp only [Y]
      rw [show (241/400:ℝ)=237/400+1/100 by norm_num,Real.rpow_add hNp]
      ring
    _ ≤ _ := by
      have h : (1500*K+3)*D≤(6000*K+10)*D :=
        mul_le_mul_of_nonneg_right (by linarith only [hK]) hD.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
        (Real.rpow_le_rpow_of_exponent_le hNR (by norm_num)) (by positivity) (by positivity)

end GoldbachCoprimeNarrow


namespace GoldbachCoprimeNarrow
open Finset
open scoped Classical

private theorem finite_height_reciprocal {ι : Type*} (S : Finset ι) (h m : ι → ℝ)
    {B M : ℝ} (hM : 1≤M) (hB : 0≤B)
    (hh : ∀ i ∈ S,1≤h i ∧ h i≤M) (hm : ∀ i ∈ S,0 ≤ m i)
    (hUnit : ∀ t, (∑ i ∈ S.filter (fun i => t≤h i ∧ h i≤t+1),m i)≤B) :
    (∑ i ∈ S,m i/(h i)) ≤ B*(1+Real.log M) := by
  let F (i : ι) := ⌊h i⌋₊
  let Q : Finset ℕ := Icc 1 ⌊M⌋₊
  have hF (i : ι) (hi : i∈S) : F i∈Q := by
    exact mem_Icc.mpr ⟨Nat.le_floor (by simpa using (hh i hi).1),Nat.floor_mono (hh i hi).2⟩
  have hEq := sum_fiberwise_of_maps_to hF (fun i => m i/h i)
  rw [←hEq]
  calc
    _ ≤ ∑ k ∈ Q,B*(k:ℝ)⁻¹ := by
      apply sum_le_sum
      intro k hk
      let U := S.filter (fun i => F i=k)
      have hk0 : 0<(k:ℝ) := by exact_mod_cast (zero_lt_one.trans_le (mem_Icc.mp hk).1)
      have hbound (i : ι) (hi : i∈U) : (k:ℝ)≤h i ∧ h i≤(k:ℝ)+1 := by
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        rw [←he]
        exact ⟨Nat.floor_le (zero_le_one.trans (hh i hi).1),(Nat.lt_floor_add_one _).le⟩
      have hsub : U ⊆ S.filter (fun i => (k:ℝ)≤h i ∧ h i≤(k:ℝ)+1) :=
        fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,hbound i hi⟩
      have hs : (∑ i ∈ U,m i)≤B :=
        (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hm i (mem_filter.mp hi).1)).trans (hUnit k)
      calc
        (∑ i ∈ U,m i/(h i)) ≤ ∑ i ∈ U,m i*(k:ℝ)⁻¹ := by
          apply sum_le_sum
          intro i hi
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hk0 (hbound i hi).1) (hm i (mem_filter.mp hi).1)
        _ = (∑ i ∈ U,m i)*(k:ℝ)⁻¹ := by rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = B*(harmonic ⌊M⌋₊:ℝ) := by
      rw [←mul_sum]
      simp only [Q,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log M hM) hB

private theorem finite_nonstationary_sq {ι : Type*} (S : Finset ι) (m h b : ι → ℝ)
    (K : ι → ℂ) {X D : ℝ} (hX : 0≤X) (hD : 0≤D)
    (hh : ∀ i ∈ S,0<h i) (hm : ∀ i ∈ S,0 ≤ m i)
    (hb : ∀ i ∈ S,0≤b i)
    (hK : ∀ i ∈ S,‖K i‖≤20*X*b i/(h i))
    (hMass : (∑ i ∈ S,m i/(h i))≤D) :
    ‖∑ i ∈ S,(m i:ℂ)*K i‖^2 ≤ 400*X^2*D*(∑ i ∈ S,m i*b i^2/(h i)) := by
  let w (i : ι) := m i/(h i)
  have hw (i : ι) (hi : i∈S) : 0≤w i := div_nonneg (hm i hi) (hh i hi).le
  have ha (i : ι) (hi : i∈S) : 0≤w i*b i := mul_nonneg (hw i hi) (hb i hi)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r:=fun i => w i*b i)
    (f:=w) (g:=fun i => w i*(b i)^2) hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => by rw [mul_pow,←mul_assoc,←pow_two])
  have hnorm : ‖∑ i ∈ S,(m i:ℂ)*K i‖ ≤ 20*X*(∑ i ∈ S,w i*b i) := calc
    _ ≤ ∑ i ∈ S,‖(m i:ℂ)*K i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S,(20*X)*(w i*b i) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hm i hi)]
      refine (mul_le_mul_of_nonneg_left (hK i hi) (hm i hi)).trans_eq ?_
      dsimp [w]
      ring
    _ = _ := by rw [mul_sum]
  calc
    _ ≤ (20*X*(∑ i ∈ S,w i*b i))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (400*X^2)*(∑ i ∈ S,w i*b i)^2 := by ring
    _ ≤ (400*X^2)*((∑ i ∈ S,w i)*(∑ i ∈ S,w i*(b i)^2)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (400*X^2)*(D*(∑ i ∈ S,w i*(b i)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMass
        (sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))) (by positivity)
    _ = _ := by
      have h (i : ι) : w i*(b i)^2=m i*b i^2/(h i) := by dsimp [w]; ring
      simp_rw [h]
      ring

end GoldbachCoprimeNarrow



namespace GoldbachCoprimeNarrow

private theorem spectral_height_factor {X P D v s : ℝ}
    (hX : 1≤X) (hP : 0<P) (hD : 0<D) (hv : 1≤v)
    (hPD : P≤4*X^(41/200:ℝ)) (hDD : D≤4*X^(41/200:ℝ))
    (hs₀ : (79/100:ℝ)≤ s) (hs₁ : s ≤ 1) :
    let T := 32*X^(1/25:ℝ)*P/D*v
    P/(D*T)*X^(2*s-2)*(D^2*(2*T))^(4*(1-s)) ≤
      32*X^(-1/25:ℝ)*v^(-4/25:ℝ) := by
  let T := 32*X^(1/25:ℝ)*P/D*v
  let a := 4*(1-s)
  have hX₀ : 0<X := zero_lt_one.trans_le hX
  have hv₀ : 0<v := zero_lt_one.trans_le hv
  have ha : 0≤a := by dsimp [a]; linarith
  have ha₁ : a≤1 := by dsimp [a]; linarith
  have hScale : D^2*(2*T) ≤ 1024*X^(9/20:ℝ)*v := by
    have h := mul_le_mul hDD hPD hP.le (by positivity)
    have he : (4*X^(41/200:ℝ))*(4*X^(41/200:ℝ)) = 16*X^(41/100:ℝ) := by
      calc
        _ = 16*(X^(41/200:ℝ)*X^(41/200:ℝ)) := by ring
        _ = _ := by rw [←Real.rpow_add hX₀]; norm_num
    rw [he] at h
    calc
      _ = (D*P)*(64*X^(1/25:ℝ)*v) := by dsimp [T]; field_simp; ring
      _ ≤ (16*X^(41/100:ℝ))*(64*X^(1/25:ℝ)*v) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1024*(X^(41/100:ℝ)*X^(1/25:ℝ))*v := by ring
      _ = _ := by rw [←Real.rpow_add hX₀]; norm_num
  have hRatio : P/(D*T) = (1/32:ℝ)*X^(-1/25:ℝ)*v^(-1:ℝ) := by
    rw [neg_div,Real.rpow_neg hX₀.le,Real.rpow_neg hv₀.le,Real.rpow_one]
    dsimp [T]
    field_simp
    <;> ring
  have hPower : (1024*X^(9/20:ℝ)*v)^a =
      (1024:ℝ)^a*X^((9/20:ℝ)*a)*v^a := by
    rw [Real.mul_rpow (by positivity) hv₀.le,Real.mul_rpow (by norm_num) (by positivity),
      ←Real.rpow_mul hX₀.le]
  have hConst : (1024:ℝ)^a≤1024 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤1024 by norm_num) ha₁
  have hXS : X^(2*s-2)*X^((9/20:ℝ)*a) ≤ 1 := by
    rw [←Real.rpow_add hX₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hX (by dsimp [a]; linarith)
  have hVS : v^(-1:ℝ)*v^a ≤ v^(-4/25:ℝ) := by
    rw [←Real.rpow_add hv₀]
    exact Real.rpow_le_rpow_of_exponent_le hv (by dsimp [a]; linarith)
  change P/(D*T)*X^(2*s-2)*(D^2*(2*T))^a ≤ _
  calc
    _ ≤ P/(D*T)*X^(2*s-2)*(1024*X^(9/20:ℝ)*v)^a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hScale ha) (by positivity)
    _ = ((1/32:ℝ)*(1024:ℝ)^a)*X^(-1/25:ℝ)*(X^(2*s-2)*X^((9/20:ℝ)*a))*(v^(-1:ℝ)*v^a) := by
      rw [hRatio,hPower]
      ring
    _ ≤ ((1/32:ℝ)*1024)*X^(-1/25:ℝ)*1*v^(-4/25:ℝ) := by
      gcongr
    _ = _ := by ring

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset

private theorem spectral_height_density_sum {ι : Type*} (S : Finset ι) (re mass : ι → ℝ)
    {X P D v C : ℝ} (hLog : 100 ≤ Real.log X) (hX : 1≤X)
    (hP : 0<P) (hD : 0<D) (hv : 1≤v) (hC : 0≤C)
    (hPD : P≤4*X^(41/200:ℝ)) (hDD : D≤4*X^(41/200:ℝ))
    (hRe : ∀ i ∈ S, (4/5:ℝ) ≤ re i ∧ re i≤1)
    (hMass : ∀ i ∈ S,0 ≤ mass i)
    (hCount : ∀ s : ℝ, (79/100:ℝ) ≤ s → s ≤ 1 →
      (∑ i ∈ S.filter (fun i => s ≤ re i),mass i) ≤
        C*(D^2*(2*(32*X^(1/25:ℝ)*P/D*v)))^(4*(1-s))) :
    (P/(D*(32*X^(1/25:ℝ)*P/D*v))) * (∑ i ∈ S,mass i*X^(2*re i-2)) ≤
      (32*Real.exp 2*C)*(1+Real.log X)*X^(-1/25:ℝ)*v^(-4/25:ℝ) := by
  classical
  let l := Real.log X
  let T := 32*X^(1/25:ℝ)*P/D*v
  let k (i : ι) := ⌊(1-re i)*l⌋₊
  let M := ⌊l/5⌋₊+1
  let τ (j : ℕ) := 1-((j:ℝ)+1)/l
  have hl : 0<l := zero_lt_one.trans (by linarith only [hLog])
  have hX₀ : 0<X := zero_lt_one.trans_le hX
  have hv₀ : 0<v := zero_lt_one.trans_le hv
  have hT : 0<T := by dsimp [T]; positivity
  have hScale : 0≤P/(D*T) := by positivity
  have hMaps (i : ι) (hi : i∈S) : k i∈range M := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    dsimp [k]
    apply Nat.floor_mono
    have h := mul_le_mul_of_nonneg_right (sub_le_sub_left (hRe i hi).1 1) hl.le
    linarith only [h]
  have hτ (j : ℕ) (hj : j∈range M) : (79/100:ℝ) ≤ τ j ∧ τ j ≤ 1 := by
    have hj' : j ≤ ⌊l/5⌋₊ := Nat.le_of_lt_succ (mem_range.mp hj)
    have hmem : (j:ℝ)≤l/5 := (Nat.cast_le.mpr hj').trans (Nat.floor_le (by positivity))
    have hdivide : ((j:ℝ)+1)/l ≤ (21/100:ℝ) :=
      (div_le_iff₀ hl).mpr (by linarith only [hmem,hLog])
    unfold τ
    have hnon : 0≤((j:ℝ)+1)/l := by positivity
    exact ⟨by linarith only [hdivide],by linarith only [hnon]⟩
  have hFiber (j : ℕ) (hj : j∈range M) :
      P/(D*T)*(∑ i ∈ S.filter (fun i => k i=j),mass i*X^(2*re i-2)) ≤
        (32*Real.exp 2*C)*X^(-1/25:ℝ)*v^(-4/25:ℝ) := by
    let A := S.filter (fun i => k i=j)
    have hI (i : ι) (hi : i∈A) : τ j ≤ re i ∧ X^(2*re i-2) ≤ Real.exp 2*X^(2*τ j-2) := by
      obtain ⟨hS,hk⟩ := mem_filter.mp hi
      have hd : 0≤(1-re i)*l := mul_nonneg (sub_nonneg.mpr (hRe i hS).2) hl.le
      have hlo : (j:ℝ) ≤ (1-re i)*l := by
        rw [←hk]
        exact Nat.floor_le hd
      have hup : (1-re i)*l < (j:ℝ)+1 := by
        rw [←hk]
        exact Nat.lt_floor_add_one _
      have hDiv := (div_le_iff₀ hl).mpr hlo
      have hDiv' := (lt_div_iff₀ hl).2 hup
      have hPow : X^(2*re i-2) ≤ X^(-2*(j:ℝ)/l) :=
        Real.rpow_le_rpow_of_exponent_le hX (by
          rw [show -2*(j:ℝ)/l = -2*((j:ℝ)/l) by ring]
          linarith only [hDiv])
      refine ⟨by unfold τ; linarith only [hDiv'],hPow.trans_eq ?_⟩
      rw [Real.rpow_def_of_pos hX₀,Real.rpow_def_of_pos hX₀,← Real.exp_add]
      congr 1
      change l * (-2*(j:ℝ)/l)=2+l*(2*τ j-2)
      dsimp [τ]
      field_simp
      ring
    have hsub : A ⊆ S.filter (fun i => τ j ≤ re i) := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(hI i hi).1⟩
    have hSum : (∑ i ∈ A,mass i) ≤ C*(D^2*(2*T))^(4*(1-τ j)) :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hMass i (mem_filter.mp hi).1)).trans
        (hCount _ (hτ j hj).1 (hτ j hj).2)
    have hF : (∑ i ∈ A,mass i*X^(2*re i-2)) ≤
        (∑ i ∈ A,mass i)*(Real.exp 2*X^(2*τ j-2)) := by
      rw [sum_mul]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hI i hi).2 (hMass i (mem_filter.mp hi).1))
    change P/(D*T)*(∑ i ∈ A,mass i*X^(2*re i-2)) ≤ _
    calc
      _ ≤ P/(D*T)*((C*(D^2*(2*T))^(4*(1-τ j)))*(Real.exp 2*X^(2*τ j-2))) :=
        mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul_of_nonneg_right hSum (by positivity))) hScale
      _ = (Real.exp 2*C)*(P/(D*T)*X^(2*τ j-2)*(D^2*(2*T))^(4*(1-τ j))) := by ring
      _ ≤ (Real.exp 2*C)*(32*X^(-1/25:ℝ)*v^(-4/25:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (spectral_height_factor hX hP hD hv hPD hDD (hτ j hj).1 (hτ j hj).2) (by positivity)
      _ = _ := by ring
  have hSum := sum_fiberwise_of_maps_to hMaps (fun i => mass i*X^(2*re i-2))
  have hM : (M:ℝ)≤1+l := by
    dsimp [M]
    push_cast
    have h := Nat.floor_le (show 0≤l/5 by positivity)
    linarith only [h,hl]
  change P/(D*T) * (∑ i ∈ S, mass i*X^(2*re i-2)) ≤ _
  rw [←hSum,mul_sum]
  calc
    _ ≤ ∑ _j ∈ range M,(32*Real.exp 2*C)*X^(-1/25:ℝ)*v^(-4/25:ℝ) :=
      sum_le_sum hFiber
    _ = (M:ℝ)*((32*Real.exp 2*C)*X^(-1/25:ℝ)*v^(-4/25:ℝ)) := by
      simp only [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (1+l)*((32*Real.exp 2*C)*X^(-1/25:ℝ)*v^(-4/25:ℝ)) :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    _ = _ := by ring

end GoldbachCoprimeNarrow



namespace GoldbachCoprimeNarrow

open Finset MeasureTheory Goldbach GoldbachTwistedMellin GoldbachWeightedMajorResidual
  GoldbachConductorRegroup GoldbachBDH
open scoped Classical Interval

private theorem continuous_sharpTransform {a b : ℝ} (ha : 0 < a) (hab : a+1≤b) (z : ℂ) :
    Continuous (fun t : ℝ => GoldbachTwistedMellin.transform a b t z) := by
  let f (t x : ℝ) := (taper a b x : ℂ) *
    (GoldbachTwistedMellin.phase t x * ((max (a/2) x : ℝ) : ℂ)^(z-1))
  have hp : Continuous (fun x : ℝ => ((max (a/2) x : ℝ) : ℂ)^(z-1)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : 0 < max (a/2) x := (half_pos ha).trans_le (le_max_left _ _)
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).comp
      (continuous_const.max continuous_id).continuousAt
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry
    have ht : Continuous (fun p : ℝ × ℝ => (taper a b p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
    have hphase : Continuous (fun p : ℝ × ℝ => GoldbachTwistedMellin.phase p.1 p.2) := by
      unfold GoldbachTwistedMellin.phase
      fun_prop
    exact ht.mul (hphase.mul (hp.comp continuous_snd))
  have he (t : ℝ) : GoldbachTwistedMellin.transform a b t z = ∫ x in a..(b+1),f t x := by
    rw [transform_eq_taper_integral ha hab]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a≤b+1)] at hx
    simp only [f,density,max_eq_right (show a/2≤x by linarith only [hx.1,ha])]
  simp_rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a (b+1)

private noncomputable def sharpZeroTerm {q : ℕ} [NeZero q] (X a b : ℕ)
    (χ : DirichletCharacter ℂ q) (keep : ℕ → ℂ → Prop) (t : ℝ) : ℂ :=
  ∑ z ∈ (exceptionalZeros χ (heightCut (X:ℝ))).filter (keep χ.conductor),
    (analyticOrderNatAt (regularizedL χ) z:ℂ) *
      GoldbachTwistedMellin.transform a b (2*Real.pi*t) z

private noncomputable def sharpProfile (X a b q : ℕ)
    (χ : DirichletCharacter ℂ q) (keep : ℕ → ℂ → Prop) : ℝ → ℂ :=
  if hq : q ≠ 0 then
    @sharpZeroTerm q ⟨hq⟩ X a b χ keep
  else 0

private noncomputable def sharpCorrection (X a b : ℕ) (keep : ℕ → ℂ → Prop)
    (q c : ℕ) (t : ℝ) : ℂ :=
  if hq : q ≠ 0 then
    let _ : NeZero q := ⟨hq⟩
    ∑ χ : DirichletCharacter ℂ q, additiveWeight (c:ZMod q) χ * sharpZeroTerm X a b χ keep t
  else 0

private theorem sharpZeroTerm_primitive {q : ℕ} [NeZero q] (X a b : ℕ) (χ : DirichletCharacter ℂ q)
    (keep : ℕ → ℂ → Prop) :
    sharpZeroTerm X a b χ keep = sharpProfile X a b χ.conductor χ.primitiveCharacter keep := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq : χ.conductor ≠ 0 := NeZero.ne _
  rw [sharpProfile,dite_eq_left hq]
  funext t
  unfold sharpZeroTerm
  apply sum_congr (filtered_exceptionalZeros_eq_primitive χ keep (heightCut X))
  intro z hz
  have hr := ((mem_exceptionalZeros χ.primitiveCharacter (heightCut (X:ℝ)) z).mp
    (mem_filter.mp hz).1).1
  have hpos := (show (0:ℝ)<1/2 by norm_num).trans hr
  exact congrArg (fun (k : ℕ) => (k:ℂ)*_) (GoldbachConductorZeros.regularized_primitive_order χ hpos)

private theorem continuous_sharpZeroTerm {q : ℕ} [NeZero q] {a b : ℕ}
    (ha : 0<a) (hab : a<b) (X : ℕ) (χ : DirichletCharacter ℂ q) (keep : ℕ → ℂ → Prop) :
    Continuous (sharpZeroTerm X a b χ keep) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have habR : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b from hab)
  apply continuous_finsetSum
  intro z _
  exact ((continuous_sharpTransform haR habR z).comp
    (by fun_prop : Continuous (fun t : ℝ => 2*Real.pi*t))).const_mul _

private theorem continuous_sharpProfile {a b : ℕ} (ha : 0<a) (hab : a<b)
    (X q : ℕ) (χ : DirichletCharacter ℂ q) (keep : ℕ → ℂ → Prop) :
    Continuous (sharpProfile X a b q χ keep) := by
  unfold sharpProfile
  split
  · rename_i hq
    let _ : NeZero q := ⟨hq⟩
    exact continuous_sharpZeroTerm ha hab X χ keep
  · exact continuous_const

private theorem continuous_sharpCorrection {a b : ℕ} (ha : 0<a) (hab : a<b)
    (X : ℕ) (keep : ℕ → ℂ → Prop) (q c : ℕ) : Continuous (sharpCorrection X a b keep q c) := by
  by_cases hq : q=0
  · simp only [sharpCorrection,hq,ne_eq,not_true_eq_false,dite_false]
    exact continuous_const
  · let _ : NeZero q := ⟨hq⟩
    have he : sharpCorrection X a b keep q c =
        fun t => ∑ χ : DirichletCharacter ℂ q,additiveWeight (c:ZMod q) χ * sharpZeroTerm X a b χ keep t := by
      funext t
      simp only [sharpCorrection,dite_eq_left hq]
    rw [he]
    exact continuous_finsetSum _ (fun χ _ => (continuous_sharpZeroTerm ha hab X χ keep).const_mul _)

private theorem sharpReduced_num_eq_units {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    (∑ c ∈ num q,f c) = ∑ c : (ZMod q)ˣ, f (c:ZMod q).val := by
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u:ZMod q).val)
  · intro u _
    exact mem_filter.mpr
      ⟨mem_range.mpr (ZMod.val_lt (u:ZMod q)),ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x:ZMod q)) huv
  · intro r hr
    obtain ⟨hrange,hcop⟩ := mem_filter.mp hr
    let hu : IsUnit (r:ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
    exact ⟨hu.unit,mem_univ _,by rw [IsUnit.unit_spec,ZMod.val_natCast_of_lt (mem_range.mp hrange)]⟩
  · intro u _
    rfl

private theorem sharpCorrection_fiber {q X a b : ℕ} [NeZero q]
    (ha : 0<a) (hab : a<b) (keep : ℕ → ℂ → Prop) (R : ℝ) :
    (∑ c ∈ num q,bandEnergy (sharpCorrection X a b keep q c) R) ≤
      ∑ χ : DirichletCharacter ℂ q,(χ.conductor:ℝ)/q.totient *
        bandEnergy (sharpProfile X a b χ.conductor χ.primitiveCharacter keep) R := by
  simp_rw [←sharpZeroTerm_primitive]
  rw [sharpReduced_num_eq_units]
  simp only [bandEnergy,←integral_const_mul]
  rw [← integral_finsetSum,← integral_finsetSum]
  · apply integral_mono
    · exact integrable_finsetSum _ (fun c _ =>
        (((continuous_sharpCorrection ha hab X keep q (c:ZMod q).val).norm.pow 2).integrableOn_Icc))
    · exact integrable_finsetSum _ (fun χ _ =>
        (((continuous_sharpZeroTerm ha hab X χ keep).norm.pow 2).const_mul _).integrableOn_Icc)
    · intro t
      have he (c : (ZMod q)ˣ) : sharpCorrection X a b keep q (c:ZMod q).val t =
          ∑ χ : DirichletCharacter ℂ q,sharpZeroTerm X a b χ keep t*additiveWeight (c:ZMod q) χ := by
        simp only [sharpCorrection,dite_eq_left (NeZero.ne q),ZMod.natCast_zmod_val,mul_comm]
      simp_rw [he]
      exact GoldbachMajorEnergy.reduced_fraction_energy_le (fun χ => sharpZeroTerm X a b χ keep t)
  · intro χ _
    exact (((continuous_sharpZeroTerm ha hab X χ keep).norm.pow 2).const_mul _).integrableOn_Icc
  · intro c _
    exact ((continuous_sharpCorrection ha hab X keep q (c:ZMod q).val).norm.pow 2).integrableOn_Icc

private theorem sharpCorrection_primitives {n A P X a b : ℕ} {W : ℝ}
    (hn : 0<n) (hA : 1≤A) (hP : 1≤P) (hW : 0<W) (ha : 0<a) (hab : a<b)
    (keep : ℕ → ℂ → Prop) :
    coprimeBandEnergy n A P W (sharpCorrection X a b keep) ≤
      (4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P) *
        (∑ r ∈ Icc 1 P,∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          bandEnergy (sharpProfile X a b r χ keep) (radius n r W)) := by
  let Y := ((P:ℝ)*(n:ℝ))/W
  have hY : 0<Y := by dsimp [Y]; positivity
  let F (r : ℕ) (χ : DirichletCharacter ℂ r) := sharpProfile X a b r χ keep
  have hR (q : ℕ) (hq : 1≤q) : (P:ℝ)/((q:ℝ)*Y)=radius n q W := by
    unfold radius
    dsimp only [Y]
    have hq₀ : 0<(q:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hq)
    have hP₀ : 0<(P:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hP)
    have hn₀ : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    field_simp
  have hx : (∑ q ∈ Icc 1 P,∑ χ : DirichletCharacter ℂ q,(χ.conductor:ℝ)/q.totient*
      bandEnergy (F χ.conductor χ.primitiveCharacter) (radius n q W)) ≤
      (4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P) *
        (∑ r ∈ Icc 1 P,∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          bandEnergy (F r χ) (radius n r W)) := by
    have hu := primitive_major_energy_le P Y hY F
      (fun r χ => continuous_sharpProfile ha hab X r χ keep)
    have he (f : (r : ℕ) → ℝ → ℝ) :
        (∑ r ∈ Icc 1 P,f r ((P:ℝ)/((r:ℝ)*Y))) =
        ∑ r ∈ Icc 1 P,f r (radius n r W) :=
      sum_congr rfl (fun r hr => by rw [hR r (mem_Icc.mp hr).1])
    rw [he (fun q R => ∑ χ : DirichletCharacter ℂ q,(χ.conductor:ℝ)/q.totient*
      bandEnergy (F χ.conductor χ.primitiveCharacter) R),
      he (fun r R => ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        bandEnergy (F r ψ) R)] at hu
    exact hu
  refine le_trans ?_ hx
  let S := (Ioc A P).filter (fun q => q.Coprime n)
  have hSub : S⊆Icc 1 P := by
    intro q hq
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨hA.trans hlo.le,hhi⟩
  unfold coprimeBandEnergy
  calc
    _ = ∑ q ∈ S,∑ c ∈ num q,bandEnergy (sharpCorrection X a b keep q c) (radius n q W) := by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro c _
      have hr : 0≤radius n q W := by unfold radius; positivity
      unfold bandEnergy
      rw [intervalIntegral.integral_of_le (neg_le_self hr),integral_Icc_eq_integral_Ioc]
    _ ≤ ∑ q ∈ S,∑ χ : DirichletCharacter ℂ q,(χ.conductor:ℝ)/q.totient*
        bandEnergy (F χ.conductor χ.primitiveCharacter) (radius n q W) := by
      apply sum_le_sum
      intro q hq
      let _ : NeZero q := ⟨(zero_lt_one.trans_le (mem_Icc.mp (hSub hq)).1).ne'⟩
      exact sharpCorrection_fiber ha hab keep _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ =>
      sum_nonneg (fun χ _ => mul_nonneg (by positivity) (bandEnergy_nonneg _ _)))

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset MeasureTheory Goldbach GoldbachTwistedMellin GoldbachConductorRegroup
open scoped Classical

private theorem sharpLowRe_primitive :
    ∃ C : ℝ, 0<C ∧ ∀ (n X a b P : ℕ) {W : ℝ},
      1≤X → X≤a → a<b → b+1≤2*X → b≤n → 1≤P →
      (P:ℝ)≤(X:ℝ)^(19/100:ℝ) → 0≤W → W≤(P:ℝ) →
      ∀ keep : ℕ → ℂ → Prop,
      (∀ r z, keep r z → z.re≤(4/5:ℝ)) →
      (∑ r ∈ Icc 1 P,∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        bandEnergy (sharpProfile X a b r χ keep) (radius n r W)) ≤
      C*(logScale (X:ℝ))^5*(X:ℝ)^(49/50:ℝ) := by
  obtain ⟨K,hK,hNear⟩ := near_line_residues
  refine ⟨2*(150*K)^2,by positivity,?_⟩
  intro n X a b P W hX hXa hab hb hbn hP hXP hW hWP keep hKeep
  let x : ℝ := X
  let P' : ℝ := P
  let L := logScale x
  let S := Icc 1 P
  let U (r : ℕ) := (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive)
  have hx : 1≤x := Nat.cast_le.mpr hX
  have hxp := zero_lt_one.trans_le hx
  have hL : 1≤L := logScale_one hx
  have hL₀ := zero_le_one.trans hL
  have hPp : 0<P' := Nat.cast_pos.mpr (zero_lt_one.trans_le hP)
  have hXn : x≤(n:ℝ) := Nat.cast_le.mpr (hXa.trans (hab.le.trans hbn))
  have hN : 0<(n:ℝ) := hxp.trans_le hXn
  have hpX : P'≤x := hXP.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
      (show (19/100:ℝ)≤1 by norm_num))
  let M := 2*(150*K)^2*L^4*x^(3/5:ℝ)*P'^2
  have hM : 0≤M := by dsimp [M]; positivity
  have hper (r : ℕ) (hr : r∈S) (χ : DirichletCharacter ℂ r) :
      bandEnergy (sharpProfile X a b r χ keep) (radius n r W) ≤ M/(r:ℝ)^2 := by
    obtain ⟨hr1,hrP⟩ := mem_Icc.mp hr
    let _ : NeZero r := ⟨(zero_lt_one.trans_le hr1).ne'⟩
    let R := radius n r W
    let V := Real.sqrt (P'/(r:ℝ))
    let B := heightCut x
    let Z := (exceptionalZeros χ B).filter (keep χ.conductor)
    let C := 150*K*x^(4/5:ℝ)*L^2*V
    have hrr : 0<(r:ℝ) := by exact_mod_cast NeZero.pos r
    have hR : 0≤R := by unfold R radius; positivity
    have hR' : R≤P'/((r:ℝ)*x) := by
      unfold R radius
      exact (div_le_div_of_nonneg_right hWP (by positivity)).trans
        (div_le_div_of_nonneg_left hPp.le (by positivity) (mul_le_mul_of_nonneg_left hXn hrr.le))
    have hRx : R*x≤P'/(r:ℝ) := by
      calc
        _ ≤ (P'/((r:ℝ)*x))*x := mul_le_mul_of_nonneg_right hR' hxp.le
        _ = _ := by field_simp
    have hrrP : (r:ℝ)≤P' := Nat.cast_le.mpr hrP
    have hVq : 1≤P'/(r:ℝ) := (one_le_div hrr).mpr hrrP
    have hV : 1≤V := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hVq
    have hV₀ := zero_le_one.trans hV
    obtain ⟨hLogQ,hLogH⟩ := log_window_scale hx le_rfl (hrrP.trans hpX)
    have hLogB : Goldbach.logHeight r B≤10*L := by
      unfold logBudget at hLogQ
      linarith only [hLogQ]
    have hB : 2≤B := by
      have h := heightCut_ge hx
      dsimp [B] at *
      linarith only [h,hx]
    have hPoint (t : ℝ) (ht : t∈Set.Icc (-R) R) : ‖sharpProfile X a b r χ keep t‖≤C := by
      let γ := 2*Real.pi*t
      have hT : |t|≤R := abs_le.mpr ht
      have hγ : |γ| *x≤8*(P'/(r:ℝ)) := by
        change |2*Real.pi*t| *x≤_
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
        calc
          _ = (2*Real.pi)*(|t| *x) := by ring
          _ ≤ (2*Real.pi)*(R*x) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hT hxp.le) (by positivity)
          _ ≤ 8*(P'/(r:ℝ)) := mul_le_mul (by linarith only [Real.pi_lt_four]) hRx
            (by positivity) (by norm_num)
      have hS : Real.sqrt (1+4*|γ| *x)≤6*V := by
        have hv : V^2=P'/(r:ℝ) := Real.sq_sqrt (by positivity)
        have hZ : 1+4*|γ| *x≤(6*V)^2 := by rw [mul_pow,hv]; nlinarith only [hVq,hγ]
        exact (Real.sqrt_le_sqrt hZ).trans_eq (Real.sqrt_sq (by positivity))
      have hG : 1+Real.sqrt (1+4*|γ| *x)+Real.log B≤15*L*V := by
        have hLV : L≤L*V := le_mul_of_one_le_right hL₀ hV
        have hVL : V≤L*V := le_mul_of_one_le_left hV₀ hL
        linarith only [hS,hLogH,hLV,hVL,hL]
      have geo (z : ℂ) (hz : z∈Z) : 1/2≤z.re ∧ z.re≤(4/5:ℝ) ∧ |z.im|≤B := by
        obtain ⟨hz,hKz⟩ := mem_filter.mp hz
        obtain ⟨hr,hi,_⟩ := (mem_exceptionalZeros χ B z).mp hz
        exact ⟨hr.le,hKeep _ _ hKz,hi⟩
      have ha : (x:ℝ)≤a := Nat.cast_le.mpr hXa
      have hab' : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b from hab)
      have hb' : (b:ℝ)+1≤2*x := by
        have hh : ((b+1:ℕ):ℝ) ≤ ((2*X:ℕ):ℝ) := Nat.cast_le.mpr hb
        simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_two,x] using hh
      have hNear' := hNear r χ Z a b x γ B (4/5) hx ha hab' hb' hB (by norm_num) geo
      rw [sharpProfile,dite_eq_left (NeZero.ne r)]
      unfold sharpZeroTerm
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul,Complex.norm_natCast]
      refine hNear'.trans ?_
      unfold C
      calc
        _ ≤ K*x^(4/5:ℝ)*(10*L)*(15*L*V) := by
          have hBL : 0≤Real.log B := Real.log_nonneg (by linarith only [hB])
          have hGeo : 0≤1+Real.sqrt (1+4*|γ| *x)+Real.log B := by positivity
          gcongr
        _ = _ := by ring
    have hC : 0≤C := by unfold C; positivity
    have hs : bandEnergy (sharpProfile X a b r χ keep) R ≤ (2*R)*C^2 := by
      unfold bandEnergy
      have hCont := continuous_sharpProfile (hX.trans hXa |> zero_lt_one.trans_le) hab X r χ keep
      refine (setIntegral_mono_on (hCont.norm.pow 2).integrableOn_Icc
        (integrableOn_const (isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
        (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hPoint t ht) 2)).trans_eq ?_
      rw [setIntegral_const,Real.volume_real_Icc_of_le (neg_le_self hR),smul_eq_mul]
      ring
    refine hs.trans ?_
    calc
      _ ≤ (2*(P'/((r:ℝ)*x)))*C^2 := by gcongr
      _ = _ := by
        have hVeq : V^2=P'/(r:ℝ) := Real.sq_sqrt (by positivity)
        have hXeq : (x^(4/5:ℝ))^2=x*x^(3/5:ℝ) := by
          calc
            _ = x^((1:ℝ)+3/5) := by rw [←Real.rpow_mul_natCast hxp.le]; norm_num
            _ = _ := by rw [Real.rpow_add hxp,Real.rpow_one]
        unfold C M
        rw [mul_pow,mul_pow,mul_pow,hVeq,hXeq]
        field_simp
  have hsum (r : ℕ) (hr : r∈S) :
      (∑ χ ∈ U r,bandEnergy (sharpProfile X a b r χ keep) (radius n r W)) ≤ M*(r:ℝ)⁻¹ := by
    have hr₀ : 0<r := zero_lt_one.trans_le (mem_Icc.mp hr).1
    let _ : NeZero r := ⟨hr₀.ne'⟩
    have hR₀ : 0<(r:ℝ) := Nat.cast_pos.mpr hr₀
    have ht : Fintype.card (DirichletCharacter ℂ r)=r.totient := by
      rw [←Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
    have hCard : ((U r).card:ℝ)≤r := by
      exact_mod_cast ((card_filter_le _ _).trans ((card_univ.trans ht).le.trans (Nat.totient_le r)))
    calc
      _ ≤ ∑ _χ ∈ U r,M/(r:ℝ)^2 := sum_le_sum (fun χ _ => hper r hr χ)
      _ = ((U r).card:ℝ)*(M/(r:ℝ)^2) := by simp only [sum_const,nsmul_eq_mul]
      _ ≤ (r:ℝ)*(M/(r:ℝ)^2) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = _ := by field_simp
  have hRec : reciprocalSum P≤L := by
    refine (reciprocalSum_le P).trans ?_
    unfold L logScale
    have hh : P'≤2*x := by linarith only [hpX,hx]
    exact add_le_add_right (Real.log_le_log hPp hh) 1
  have hPow : x^(3/5:ℝ)*(x^(19/100:ℝ))^2=x^(49/50:ℝ) := by
    rw [←Real.rpow_mul_natCast hxp.le,←Real.rpow_add hxp]
    norm_num
  change (∑ r ∈ S,∑ χ ∈ U r,_) ≤ _
  calc
    _ ≤ ∑ r ∈ S,M*(r:ℝ)⁻¹ := sum_le_sum hsum
    _ = M*reciprocalSum P := by rw [reciprocalSum,Finset.mul_sum]
    _ ≤ M*L := mul_le_mul_of_nonneg_left hRec hM
    _ = (2*(150*K)^2)*L^5*(x^(3/5:ℝ)*P'^2) := by unfold M; ring
    _ ≤ (2*(150*K)^2)*L^5*(x^(3/5:ℝ)*(x^(19/100:ℝ))^2) := by gcongr
    _ = _ := by rw [hPow]

end GoldbachCoprimeNarrow


namespace GoldbachCoprimeNarrow

open Finset Goldbach GoldbachDensitySlices GoldbachTypeII
open scoped Classical

private theorem primitive_tagged_raw_density :
    ∃ C : ℝ, 0<C ∧ ∀ (Q : ℕ), 1≤Q → ∀ {σ T : ℝ}, (1/2:ℝ)≤σ → σ≤1 → 2≤T →
      ∀ S : Finset (TaggedZero Q),
        (∀ i∈S,(i.1.2).IsPrimitive ∧ σ ≤ (i.2).re ∧ (i.2).re ≤ 1 ∧ |(i.2).im|≤T ∧ regularizedL i.1.2 i.2=0) →
        (∑ i∈S,(analyticOrderNatAt (regularizedL i.1.2) i.2:ℝ)) ≤
          C*((Q:ℝ)^2*T)^(4*(1-σ))*(Real.log ((Q:ℝ)*T))^13 := by
  obtain ⟨A,hA,hA'⟩ := nonprincipal_family_raw_density
  obtain ⟨B,hB,hB'⟩ := GoldbachPrincipalDensity.regularized_principal_finite_count_three
  refine ⟨A+B,by positivity,?_⟩
  intro Q hQ σ T hσ hσ₁ hT S hS
  let L := ((Q:ℝ)^2*T)^(4*(1-σ))*(Real.log ((Q:ℝ)*T))^13
  let w (i : TaggedZero Q) := (analyticOrderNatAt (regularizedL i.1.2) i.2:ℝ)
  let U := S.filter (fun i => i.1.2 ≠ 1)
  let V := S.filter (fun i => i.1.2 = 1)
  have hU : U⊆familyZeroTags Q σ T := by
    intro i hi
    obtain ⟨hs,hno⟩ := mem_filter.mp hi
    obtain ⟨hp,hlo,hhi,hγ,hz⟩ := hS i hs
    exact mem_sigma.mpr ⟨mem_primitiveNonprincipalFamily.mpr ⟨hp,hno⟩,
      mem_densityZeros.mpr ⟨hlo,hhi,hγ,hz⟩⟩
  have hsumU : (∑ i∈U,w i)≤A*L := by
    refine (sum_le_sum_of_subset_of_nonneg hU (fun i _ _ => Nat.cast_nonneg _)).trans ?_
    simpa only [w,L,mul_assoc] using hA' Q hQ hσ hσ₁ hT
  let p : CharacterFamily Q := ⟨⟨0,zero_lt_one.trans_le hQ⟩,1⟩
  have hp (i : TaggedZero Q) (hi : i∈V) : i.1=p := by
    rcases i with ⟨⟨r,χ⟩,z⟩
    obtain ⟨hi,hχ⟩ := mem_filter.mp hi
    change χ=1 at hχ
    subst χ
    have hp := (hS _ hi).1
    change (1 : DirichletCharacter ℂ (r.val+1)).conductor=r.val+1 at hp
    have hr : r.val=0 := by
      rw [DirichletCharacter.conductor_one] at hp
      omega
    have he : r = (⟨0,zero_lt_one.trans_le hQ⟩:Fin Q) := Fin.ext hr
    cases he
    rfl
  let Z := V.image Sigma.snd
  have hInj : Set.InjOn (Sigma.snd : TaggedZero Q→ℂ) (V:Set (TaggedZero Q)) := by
    intro i hi j hj he
    have hP : i.1=j.1 := (hp i hi).trans (hp j hj).symm
    exact Sigma.ext hP (heq_of_eq he)
  have hZ (z : ℂ) (hz : z∈Z) :
      σ≤z.re ∧ |z.im|≤T ∧ regularizedL (1:DirichletCharacter ℂ 1) z=0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨_,hlo,_,him,hzero⟩ := hS i (mem_filter.mp hi).1
    refine ⟨hlo,him,?_⟩
    rw [hp i hi] at hzero
    exact hzero
  have hBcap := hB' hT hσ hσ₁ Z hZ
  have hOne : (1:ℝ)≤Q := Nat.cast_le.mpr hQ
  have hT₀ : 0<T := by linarith only [hT]
  have hW : T≤(Q:ℝ)^2*T := le_mul_of_one_le_left hT₀.le (one_le_pow₀ hOne)
  have hLge : 1≤(Q:ℝ)^2*T := by linarith only [hT,hW]
  have hBB : T^(3*(1-σ))*(Real.log T)^13≤L := by
    unfold L
    refine mul_le_mul ?_ ?_ (pow_nonneg (Real.log_nonneg (by linarith only [hT])) _) (by positivity)
    · exact (Real.rpow_le_rpow hT₀.le hW (by linarith only [hσ₁])).trans
        (Real.rpow_le_rpow_of_exponent_le hLge (by linarith only [hσ₁]))
    · exact pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hT]))
        (Real.log_le_log hT₀ (le_mul_of_one_le_left hT₀.le hOne)) _
  have hsumV : (∑ i∈V,w i)≤B*L := by
    have hh : B*T^(3*(1-σ))*(Real.log T)^13 ≤ B*L := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hBB hB.le
    refine le_trans ?_ (hBcap.trans hh)
    refine le_of_eq ?_
    rw [show Z=V.image Sigma.snd from rfl,sum_image hInj]
    apply sum_congr rfl
    intro i hi
    unfold w
    rw [hp i hi]
  have hend := sum_filter_add_sum_filter_not S (fun i => i.1.2 = 1) w
  change (∑ i∈V,w i)+(∑ i∈U,w i) = ∑ i∈S,w i at hend
  change (∑ i∈S,w i)≤_
  calc
    _ = (∑ i∈V,w i)+(∑ i∈U,w i) := hend.symm
    _ ≤ B*L+A*L := add_le_add hsumV hsumU
    _ = _ := by unfold L; ring

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Goldbach GoldbachTypeII GoldbachTwistedMellin GoldbachSpectralGeometry
open scoped Classical

private noncomputable def sharpHeightTags (X P : ℕ) (keep : ℕ → ℂ → Prop) :
    Finset (TaggedZero P) :=
  ((univ : Finset (CharacterFamily P)).filter (fun i => i.2.IsPrimitive)).sigma
    (fun i => (exceptionalZeros i.2 (heightCut (X:ℝ))).filter (keep (i.1.val+1)))

private theorem mem_sharpHeightTags {X P : ℕ} {keep : ℕ → ℂ → Prop} {i : TaggedZero P} :
    i ∈ sharpHeightTags X P keep ↔
      (i.1.2).IsPrimitive ∧ i.2 ∈ exceptionalZeros i.1.2 (heightCut (X:ℝ)) ∧ keep ((i.1.1).val+1) i.2 := by
  simp [sharpHeightTags]

private theorem sharpHeightTags_sum (X P : ℕ) (keep : ℕ → ℂ → Prop)
    (f : (q : ℕ) → DirichletCharacter ℂ q → ℂ → ℝ) :
    (∑ i ∈ sharpHeightTags X P keep,f ((i.1.1).val+1) i.1.2 i.2) =
      ∑ q ∈ Icc 1 P,∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        if hq : q ≠ 0 then
          let _ : NeZero q := ⟨hq⟩
          ∑ z ∈ (exceptionalZeros χ (heightCut (X:ℝ))).filter (keep q),f q χ z
        else 0 := by
  let F (q : ℕ) := ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
    if hq : q ≠ 0 then
      let _ : NeZero q := ⟨hq⟩
      ∑ z ∈ (exceptionalZeros χ (heightCut (X:ℝ))).filter (keep q),f q χ z
    else 0
  have he : Ioc (0:ℕ) P = Icc 1 P := by
    ext q
    simp only [mem_Ioc,mem_Icc]
    omega
  have hq := GoldbachHybridSieve.sum_fin_Ioc (M:=0) (L:=P) F
  simp only [zero_add,he,Nat.add_comm 1] at hq
  change _ = ∑ q∈Icc 1 P,F q
  rw [←hq,sharpHeightTags,sum_sigma,sum_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro q _
  simp only [F,sum_filter,dite_eq_left (Nat.succ_ne_zero q.val)]

private theorem raw_density_within_tag_family {P Q : ℕ} (S : Finset (TaggedZero P))
    {T σ C : ℝ} (hQ : 1≤Q) (hT : 2≤T) (hσ : (1/2:ℝ)≤σ) (hσ₁ : σ≤1)
    (hS : ∀ i∈S,(i.1.1).val+1≤Q ∧ (i.1.2).IsPrimitive ∧ σ ≤ (i.2).re ∧ (i.2).re ≤ 1 ∧
      |(i.2).im|≤T ∧ regularizedL i.1.2 i.2=0)
    (hRaw : ∀ S : Finset (TaggedZero Q),
        (∀ i∈S,(i.1.2).IsPrimitive ∧ σ ≤ (i.2).re ∧ (i.2).re ≤ 1 ∧ |(i.2).im|≤T ∧ regularizedL i.1.2 i.2=0) →
        (∑ i∈S,(analyticOrderNatAt (regularizedL i.1.2) i.2:ℝ)) ≤
          C*((Q:ℝ)^2*T)^(4*(1-σ))*(Real.log ((Q:ℝ)*T))^13) :
    (∑ i∈S,(analyticOrderNatAt (regularizedL i.1.2) i.2:ℝ)) ≤
      C*((Q:ℝ)^2*T)^(4*(1-σ))*(Real.log ((Q:ℝ)*T))^13 := by
  let e (i : S) : TaggedZero Q :=
    ⟨⟨⟨(i.val.1.1).val,(hS i.val i.property).1⟩,i.val.1.2⟩,i.val.2⟩
  have he : Function.Injective e := by
    intro i j h
    rcases i with ⟨⟨⟨i,χ⟩,z⟩,hi⟩
    rcases j with ⟨⟨⟨j,ψ⟩,w⟩,hj⟩
    have hij : i=j := Fin.ext (congrArg (fun t : TaggedZero Q => (t.1.1).val) h)
    subst j
    have hχ : χ=ψ := by
      have hh := (Sigma.mk.inj_iff.mp (congrArg Sigma.fst h)).2
      exact eq_of_heq hh
    have hz : z=w := congrArg Sigma.snd h
    subst ψ
    subst w
    rfl
  let A := S.attach.image e
  have hA (i : TaggedZero Q) (hi : i∈A) :
      (i.1.2).IsPrimitive ∧ σ ≤ (i.2).re ∧ (i.2).re ≤ 1 ∧ |(i.2).im|≤T ∧ regularizedL i.1.2 i.2=0 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hS j.val j.property).2
  have hu := hRaw A hA
  rw [show A=S.attach.image e from rfl,sum_image he.injOn] at hu
  exact (sum_attach S (fun i => (analyticOrderNatAt (regularizedL i.1.2) i.2:ℝ))).symm.le.trans hu

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset
open scoped Topology Classical

private theorem spectral_height_dyadic_sum
    {ι : Type*} (S : Finset ι) (re height mass : ι → ℝ) {X P D C : ℝ}
    (hLog : 100≤Real.log X) (hX : 1≤X) (hP : 0<P) (hD : 0<D) (hC : 0≤C)
    (hPD : P≤4*X^(41/200:ℝ)) (hDD : D≤4*X^(41/200:ℝ))
    (hRe : ∀ i∈S,(4/5:ℝ)≤re i ∧ re i≤1)
    (hH : ∀ i∈S,32*X^(1/25:ℝ)*P/D≤height i)
    (hMass : ∀ i∈S,0 ≤ mass i)
    (hCount : ∀ j : ℕ, ∀ σ : ℝ, (79/100:ℝ)≤σ → σ≤1 →
      let T := 32*X^(1/25:ℝ)*P/D*((2^j:ℕ):ℝ)
      (∑ i ∈ S.filter (fun i => T≤height i ∧ height i<2*T ∧ σ≤re i),mass i) ≤
        C*(D^2*(2*T))^(4*(1-σ))) :
    (∑ i∈S,(P/(D*height i))*(mass i*X^(2*re i-2))) ≤
      (32*Real.exp 2*C)*(1+Real.log X)*X^(-1/25:ℝ)*
        (1-(2:ℝ)^(-4/25:ℝ))⁻¹ := by
  let H := 32*X^(1/25:ℝ)*P/D
  let k (i : ι) := Nat.log 2 ⌊height i/H⌋₊
  let J := S.image k
  let ρ := (2:ℝ)^(-4/25:ℝ)
  let T (j : ℕ) := H*((2^j:ℕ):ℝ)
  have hH₀ : 0<H := by unfold H; positivity
  have hρ : 0≤ρ := by unfold ρ; positivity
  have hρ₁ : ρ<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hK (i : ι) (hi : i∈S) : T (k i)≤height i ∧ height i<2*T (k i) := by
    let y := height i/H
    have hy : 1≤y := (one_le_div hH₀).mpr (hH i hi)
    have hf : 1≤⌊y⌋₊ := Nat.le_floor (by simpa using hy)
    have hab : (2^(k i):ℕ) ≤ ⌊y⌋₊ := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hf)
    have hlow : ((2^(k i):ℕ):ℝ)≤y :=
      (Nat.cast_le.mpr hab).trans (Nat.floor_le (zero_le_one.trans hy))
    have hhigh : y<2*((2^(k i):ℕ):ℝ) := by
      have hh := Nat.lt_pow_succ_log_self (by norm_num : 1<2) ⌊y⌋₊
      change ⌊y⌋₊<2^(k i+1) at hh
      have hk : ⌊y⌋₊+1≤2*2^(k i) := by rw [pow_succ] at hh; omega
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hk)
    constructor
    · have ha := (le_div_iff₀ hH₀).mp hlow
      simpa only [mul_comm,H,T] using ha
    · have ha := (div_lt_iff₀ hH₀).mp hhigh
      calc
        _ < (2*((2^(k i):ℕ):ℝ))*H := ha
        _ = _ := by unfold T; ring
  have hSum (j : ℕ) :
      (∑ i ∈ S.filter (fun i => k i=j), P/(D*height i)*(mass i*X^(2*re i-2))) ≤
        (32*Real.exp 2*C)*(1+Real.log X)*X^(-1/25:ℝ)*ρ^j := by
    let U := S.filter (fun i => k i=j)
    let v : ℝ := ((2^j:ℕ):ℝ)
    have hv : 1≤v := Nat.cast_le.mpr (show 1≤2^j from one_le_pow₀ (by norm_num))
    have hT' : 0<T j := mul_pos hH₀ (zero_lt_one.trans_le hv)
    have hsub (i : ι) (hi : i∈U) : T j≤height i ∧ height i<2*T j := by
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      simpa only [he] using hK i hi
    have hCountU (σ : ℝ) (hσ : (79/100:ℝ)≤σ) (hσ₁ : σ≤1) :
        (∑ i ∈ U.filter (fun i => σ≤re i),mass i) ≤ C*(D^2*(2*T j))^(4*(1-σ)) := by
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => hMass i (mem_filter.mp hi).1)).trans
        (hCount j σ hσ hσ₁)
      intro i hi
      obtain ⟨hU,he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hU).1,(hsub i hU).1,(hsub i hU).2,he⟩
    have hGeo : v^(-4/25:ℝ)=ρ^j := by
      dsimp [v,ρ]
      push_cast
      exact (Real.rpow_pow_comm (by norm_num) _ _).symm
    calc
      _ ≤ ∑ i ∈ U,P/(D*T j)*(mass i*X^(2*re i-2)) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hP.le
          (mul_pos hD hT') (mul_le_mul_of_nonneg_left (hsub i hi).1 hD.le))
          (mul_nonneg (hMass i (mem_filter.mp hi).1) (by positivity))
      _ = P/(D*T j)*(∑ i∈U,mass i*X^(2*re i-2)) := by rw [mul_sum]
      _ ≤ _ := by
        have hs := spectral_height_density_sum U re mass hLog hX hP hD hv hC hPD hDD
          (fun i hi => hRe i (mem_filter.mp hi).1)
          (fun i hi => hMass i (mem_filter.mp hi).1) hCountU
        rwa [hGeo] at hs
  have hF (i : ι) (hi : i∈S) : k i∈J := mem_image_of_mem _ hi
  rw [←sum_fiberwise_of_maps_to hF (fun i => P/(D*height i)*(mass i*X^(2*re i-2)))]
  refine (sum_le_sum (fun j _ => hSum j)).trans ?_
  rw [←mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := (summable_geometric_of_lt_one hρ hρ₁).sum_le_tsum J
    (fun j _ => pow_nonneg hρ j)
  rwa [tsum_geometric_of_lt_one hρ hρ₁] at h

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Goldbach GoldbachTypeII GoldbachTwistedMellin GoldbachSpectralGeometry GoldbachPowerBins
open scoped Classical Topology

private def sharpHighHeight (X P r : ℕ) (z : ℂ) : Prop :=
  (4/5:ℝ)<z.re ∧ shortHeight (X:ℝ) (P:ℝ) (r:ℝ)≤|z.im|

private theorem sharpHigh_weighted :
    ∃ K : ℝ,0<K ∧ ∀ (X P : ℕ), 2≤X → 100≤Real.log (X:ℝ) → 1≤P →
      (P:ℝ)≤(X:ℝ)^(19/100:ℝ) →
      (∑ i∈sharpHeightTags X P (sharpHighHeight X P),
        (P:ℝ)/((((i.1.1).val+1:ℕ):ℝ)*|(i.2).im|) *
          ((analyticOrderNatAt (regularizedL i.1.2) i.2:ℝ)*(X:ℝ)^(2*(i.2).re-2))) ≤
      K*(logScale (X:ℝ))^14*(X:ℝ)^(-39/1000:ℝ) := by
  obtain ⟨C,hC,hRaw⟩ := primitive_tagged_raw_density
  let geom := (1-(2:ℝ)^(-4/25:ℝ))⁻¹
  have hgeom : 0<geom := by
    dsimp [geom]
    apply inv_pos.mpr
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let K := 32*Real.exp 2*C*10^13*geom
  refine ⟨1001*K,by dsimp [K]; positivity,?_⟩
  intro X P hX hLog hP hXP
  let x : ℝ := X
  let p : ℝ := P
  let L := logScale x
  let S := sharpHeightTags X P (sharpHighHeight X P)
  let lev (i : TaggedZero P) : ℝ := (((i.1.1).val+1:ℕ):ℝ)
  let re (i : TaggedZero P) := (i.2).re
  let height (i : TaggedZero P) := |(i.2).im|
  let m (i : TaggedZero P) := (analyticOrderNatAt (regularizedL i.1.2) i.2:ℝ)
  let w (i : TaggedZero P) := p/(lev i*height i)*(m i*x^(2*re i-2))
  have hx : 1<x := Nat.cast_lt.mpr (show 1<X by omega)
  have hxp : 0<x := zero_lt_one.trans hx
  have hp : 1≤p := Nat.cast_le.mpr hP
  have hpp := zero_lt_one.trans_le hp
  have hpX : p≤x := hXP.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le
      (show (19/100:ℝ)≤1 by norm_num))
  have hLev (i : TaggedZero P) : 1≤lev i ∧ lev i≤p := by
    dsimp [lev,p]
    exact ⟨Nat.cast_le.mpr (Nat.succ_pos _),Nat.cast_le.mpr (i.1.1).isLt⟩
  have hZ (i : TaggedZero P) (hi : i∈S) :
      (i.1.2).IsPrimitive ∧ (4/5:ℝ)<re i ∧ re i≤1 ∧ height i≤heightCut x ∧
      regularizedL i.1.2 i.2=0 ∧ shortHeight x p (lev i)≤height i := by
    obtain ⟨hP',hz,hH⟩ := mem_sharpHeightTags.mp hi
    obtain ⟨_,hHt,hz⟩ := (mem_exceptionalZeros i.1.2 (heightCut x) i.2).mp hz
    exact ⟨hP',hH.1,le_of_not_gt (fun hc => regularizedL_ne_zero_right i.1.2 hc hz),
      hHt,hz,hH.2⟩
  have hM (i : TaggedZero P) : 0 ≤ m i := Nat.cast_nonneg _
  have hL₀ : 0≤L := zero_le_one.trans (logScale_one hx.le)
  have hL : 1+Real.log x≤L := by
    dsimp [L,logScale]
    linarith only [Real.log_le_log hxp (by linarith only [hx] : x≤2*x)]
  have hS (k : ℕ) :
      (∑ i ∈ S.filter (fun i => binIndex x (lev i)=k),w i) ≤ K*L^14*x^(-39/1000:ℝ) := by
    let U := S.filter (fun i => binIndex x (lev i)=k)
    by_cases hU : U.Nonempty
    · obtain ⟨i,hi⟩ := hU
      let D := binUpper x k
      let Q := ⌊D⌋₊
      have hD₀ : 0<D := binUpper_pos hxp k
      have hgeo (j : TaggedZero P) (hj : j∈U) :
          D/x^(1/1000:ℝ)≤lev j ∧ lev j≤D := by
        obtain ⟨_,hj⟩ := mem_filter.mp hj
        have hh := bin_geometry hx (hLev j).1 ((hLev j).2.trans hpX)
        change binUpper x (binIndex x (lev j))/x^(1/1000:ℝ)≤lev j ∧
            lev j≤binUpper x (binIndex x (lev j)) ∧ _ at hh
        rw [hj] at hh
        exact ⟨hh.1,hh.2.1⟩
      have hD₁ : 1≤D := (hLev i).1.trans (hgeo i hi).2
      have hQ : 1≤Q := Nat.le_floor (by simpa using hD₁)
      have hQD : (Q:ℝ)≤D := Nat.floor_le hD₀.le
      have hD' : D≤p*x^(1/1000:ℝ) := by
        have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hxp _)).mp (hgeo i hi).1
        exact hh.trans (mul_le_mul_of_nonneg_right (hLev i).2 (by positivity))
      have hD191 : D≤x^(191/1000:ℝ) := by
        refine (hD'.trans (mul_le_mul_of_nonneg_right hXP (by positivity))).trans_eq ?_
        rw [←Real.rpow_add hxp]
        norm_num
      have hDX : D≤x := hD191.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le
          (show (191/1000:ℝ)≤1 by norm_num))
      have hDD : D≤4*x^(41/200:ℝ) := hD191.trans
        ((Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (191/1000:ℝ)≤41/200)).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num)))
      have hPD : p≤4*x^(41/200:ℝ) := hXP.trans
        ((Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (19/100:ℝ)≤41/200)).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num)))
      have hThreshold (j : TaggedZero P) (hj : j∈U) :
          32*x^(1/25:ℝ)*p/D≤height j := by
        have h := (hZ j (mem_filter.mp hj).1).2.2.2.2.2
        unfold shortHeight at h
        exact (div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le (hLev j).1)
          (hgeo j hj).2).trans h
      have hCount (j : ℕ) (σ : ℝ) (hσ : (79/100:ℝ)≤σ) (hσ₁ : σ≤1) :
          let T := 32*x^(1/25:ℝ)*p/D*((2^j:ℕ):ℝ)
          (∑ i ∈ U.filter (fun i => T≤height i ∧ height i<2*T ∧ σ≤re i),m i) ≤
            (C*(10*L)^13)*(D^2*(2*T))^(4*(1-σ)) := by
        intro T
        let V := U.filter (fun i => T≤height i ∧ height i<2*T ∧ σ≤re i)
        have hTwo : 1≤(((2^j:ℕ)):ℝ) := Nat.cast_le.mpr (one_le_pow₀ (by norm_num))
        have hT₁ : 1≤T := by
          have hdp : D≤32*x^(1/25:ℝ)*p := by
            refine hD'.trans ?_
            have hs := Real.rpow_le_rpow_of_exponent_le hx.le (show (1/1000:ℝ)≤1/25 by norm_num)
            calc
              _ ≤ p*x^(1/25:ℝ) := mul_le_mul_of_nonneg_left hs hpp.le
              _ ≤ 32*x^(1/25:ℝ)*p := by nlinarith only [show 0≤p*x^(1/25:ℝ) by positivity]
          exact one_le_mul_of_one_le_of_one_le ((one_le_div hD₀).mpr hdp) hTwo
        change ∑ i∈V,m i ≤ _
        by_cases hV : V.Nonempty
        · obtain ⟨j,hj⟩ := hV
          have hHeight : T≤heightCut x := (mem_filter.mp hj).2.1.trans
            (hZ j (mem_filter.mp (mem_filter.mp hj).1).1).2.2.2.1
          have hLogQ : Real.log ((Q:ℝ)*(2*T)) ≤ 10*L := by
            have hTop : (Q:ℝ)*(2*T)≤(2*x)^10 := calc
              _ ≤ x*(2*heightCut x) := by gcongr <;> try exact hQD.trans hDX
              _ = (2*x)*((2*x)^8) := by rw [heightCut]; ring
              _ ≤ _ := by
                rw [←pow_succ',show (8+1:ℕ)=9 by decide]
                exact pow_le_pow_right₀ (by linarith only [hx]) (by decide)
            have hh := Real.log_le_log (by positivity) hTop
            rw [Real.log_pow] at hh
            norm_num at hh
            unfold L logScale
            linarith only [hh]
          have hgeoV (i : TaggedZero P) (hi : i∈V) :
              (i.1.1).val+1≤Q ∧ (i.1.2).IsPrimitive ∧ σ≤(i.2).re ∧ (i.2).re≤1 ∧
                |(i.2).im|≤2*T ∧ regularizedL i.1.2 i.2=0 := by
            obtain ⟨hU,hT,hTi,hσi⟩ := mem_filter.mp hi
            obtain ⟨hP',_,hR,_,hz,_⟩ := hZ i (mem_filter.mp hU).1
            exact ⟨Nat.le_floor (hgeo i hU).2,hP',hσi,hR,hTi.le,hz⟩
          have hT2 : 2≤2*T := by linarith only [hT₁]
          have hσ2 : (1/2:ℝ)≤σ := by linarith only [hσ]
          have hRaw' := raw_density_within_tag_family V hQ hT2 hσ2 hσ₁ hgeoV
            (hRaw Q hQ hσ2 hσ₁ hT2)
          refine hRaw'.trans ?_
          have hScale : (Q:ℝ)^2*(2*T)≤D^2*(2*T) := by gcongr
          have hlog₀ : 0≤Real.log ((Q:ℝ)*(2*T)) :=
            Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.cast_le.mpr hQ) (by linarith only [hT2]))
          calc
            _ ≤ C*(D^2*(2*T))^(4*(1-σ))*(10*L)^13 := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hScale (by linarith only [hσ₁])) hC.le)
                (pow_le_pow_left₀ hlog₀ hLogQ _) (pow_nonneg hlog₀ _) (by positivity)
            _ = _ := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hV,sum_empty]
          positivity
      let v (j : TaggedZero P) := p/(D*height j)*(m j*x^(2*re j-2))
      have hLess (j : TaggedZero P) (hj : j∈U) : w j≤x^(1/1000:ℝ)*v j := by
        have hLev0 := zero_lt_one.trans_le (hLev j).1
        have hy0 : 0<shortHeight x p (lev j) := by unfold shortHeight; positivity
        have hY : 0<height j := hy0.trans_le (hZ j (mem_filter.mp hj).1).2.2.2.2.2
        have hM' := mul_nonneg (hM j) (Real.rpow_nonneg hxp.le (2*re j-2))
        have ht : D≤lev j*x^(1/1000:ℝ) :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hxp _)).mp (hgeo j hj).1
        have hu : p/(lev j*height j)≤x^(1/1000:ℝ)*(p/(D*height j)) := by
          rw [←mul_div_assoc]
          apply (div_le_div_iff₀ (mul_pos hLev0 hY) (mul_pos hD₀ hY)).mpr
          nlinarith only [mul_le_mul_of_nonneg_right ht (show 0≤p*height j by positivity)]
        unfold w v
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hu hM'
      have hDy := spectral_height_dyadic_sum U re height m hLog hx.le hpp hD₀ (by positivity)
        hPD hDD (fun j hj => ⟨(hZ j (mem_filter.mp hj).1).2.1.le,(hZ j (mem_filter.mp hj).1).2.2.1⟩)
        hThreshold (fun j _ => hM j) hCount
      calc
        _ ≤ ∑ j∈U,x^(1/1000:ℝ)*v j := sum_le_sum hLess
        _ = x^(1/1000:ℝ)*(∑ j∈U,v j) := by rw [mul_sum]
        _ ≤ x^(1/1000:ℝ)*((32*Real.exp 2*(C*(10*L)^13))*(1+Real.log x)*x^(-1/25:ℝ)*geom) :=
          mul_le_mul_of_nonneg_left hDy (by positivity)
        _ ≤ x^(1/1000:ℝ)*((32*Real.exp 2*(C*(10*L)^13))*L*x^(-1/25:ℝ)*geom) := by gcongr
        _ = _ := by
          have hExp : x^(1/1000:ℝ)*x^(-1/25:ℝ)=x^(-39/1000:ℝ) := by rw [←Real.rpow_add hxp]; norm_num
          rw [←hExp]
          dsimp [K]
          ring
    · change (∑ j∈U,w j)≤_
      rw [Finset.not_nonempty_iff_eq_empty.mp hU,sum_empty]
      dsimp [K]
      positivity
  change (∑ i∈S,w i)≤_
  rw [←sum_partition S lev w hx hpX (fun i _ => hLev i)]
  calc
    _ ≤ ∑ _k ∈ range 1001,K*L^14*x^(-39/1000:ℝ) := sum_le_sum fun k _ => hS k
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]; ring

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset MeasureTheory Goldbach GoldbachTypeII GoldbachTwistedMellin GoldbachSpectralGeometry
  GoldbachConductorRegroup GoldbachCorrectionCounts GoldbachHeightTail
open scoped Classical

private theorem sharpHigh_per_character :
    ∃ K : ℝ,0<K ∧ ∀ (n X a b P r : ℕ) [NeZero r], 1≤X → X≤a → a<b →
      b+1≤2*X → b≤n → r≤P → P≤X → ∀ {W : ℝ}, 0≤W → W≤(P:ℝ) →
      ∀ χ : DirichletCharacter ℂ r,
      bandEnergy (sharpZeroTerm X a b χ (sharpHighHeight X P)) (radius n r W) ≤
        K*(logScale (X:ℝ))^2*(X:ℝ)*
          (∑ z ∈ (exceptionalZeros χ (heightCut (X:ℝ))).filter (sharpHighHeight X P χ.conductor),
            (P:ℝ)/((r:ℝ)*|z.im|)*
              ((analyticOrderNatAt (regularizedL χ) z:ℝ)*(X:ℝ)^(2*z.re-2))) := by
  obtain ⟨C,hC,hCt⟩ := uniform_exception_counts
  refine ⟨14400*C,by positivity,?_⟩
  intro n X a b P r _ hX ha hab hb hbn hrP hPX W hW hWP χ
  let x : ℝ := X
  let p : ℝ := P
  let L := logScale x
  let R := radius n r W
  let H := shortHeight x p (χ.conductor:ℝ)
  let Z := (exceptionalZeros χ (heightCut x)).filter (sharpHighHeight X P χ.conductor)
  let m (z : ℂ) : ℝ := analyticOrderNatAt (regularizedL χ) z
  let A (z : ℂ) := x^(z.re-1)
  have hx : 1≤x := Nat.cast_le.mpr hX
  have hxp := zero_lt_one.trans_le hx
  have hL : 1≤L := logScale_one hx
  have hL₀ := zero_le_one.trans hL
  have hrx : r≤X := hrP.trans hPX
  have hr₀ : 0<(r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hp : 0<p := Nat.cast_pos.mpr ((NeZero.pos r).trans_le hrP)
  have hcp : 0<(χ.conductor:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)
  have hcr : (χ.conductor:ℝ)≤r := Nat.cast_le.mpr
    (Nat.le_of_dvd (NeZero.pos r) χ.conductor_dvd_level)
  have hrP' : (r:ℝ)≤p := Nat.cast_le.mpr hrP
  have hH : 1≤H := by
    unfold H shortHeight
    have h₁ : (χ.conductor:ℝ)≤p := hcr.trans hrP'
    apply (one_le_div hcp).mpr
    calc
      _ ≤ p := h₁
      _ = 1*p := by ring
      _ ≤ (32*x^(1/25:ℝ))*p := by
        exact mul_le_mul_of_nonneg_right
          (by linarith only [Real.one_le_rpow hx (by norm_num : (0:ℝ)≤1/25)]) hp.le
  have hR : 0≤R := by unfold R radius; positivity
  have hnR : x≤(n:ℝ) := Nat.cast_le.mpr (ha.trans (hab.le.trans hbn))
  have hRx : R*x≤p/(r:ℝ) := by
    have hxR : R≤p/((r:ℝ)*x) := by
      unfold R radius
      exact (div_le_div_of_nonneg_right hWP (by positivity)).trans
        (div_le_div_of_nonneg_left hp.le (by positivity) (mul_le_mul_of_nonneg_left hnR hr₀.le))
    exact (mul_le_mul_of_nonneg_right hxR hxp.le).trans_eq (by field_simp)
  have hZ (z : ℂ) (hz : z∈Z) : (4/5:ℝ)<z.re ∧ z.re≤1 ∧ H≤|z.im| ∧ |z.im|≤heightCut x := by
    obtain ⟨hz,hH'⟩ := mem_filter.mp hz
    obtain ⟨_,ht,hzero⟩ := (mem_exceptionalZeros χ (heightCut x) z).mp hz
    exact ⟨hH'.1,le_of_not_gt (fun hh => regularizedL_ne_zero_right χ hh hzero),hH'.2,ht⟩
  have hCounts := (hCt X hX r hrx χ).1
  have hLocal (u : ℝ) : (∑ z ∈ Z.filter (fun z => u≤z.im ∧ z.im≤u+1),m z)≤C*L := by
    have hSum : (∑ z∈Z.filter (fun z => u≤z.im ∧ z.im≤u+1),m z) ≤
        ∑ z ∈ (exceptionalZeros χ (heightCut x)).filter (fun z => u≤z.im ∧ z.im≤u+1),m z := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun z hz => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
      · exact fun _ _ _ => Nat.cast_nonneg _
    have hl := hCounts u
    simp only [Complex.norm_natCast] at hl
    refine hSum.trans (hl.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
    dsimp [L,logScale]
    linarith only [Real.log_le_log hxp (by linarith only [hx] : x≤2*x)]
  have hRec : (∑ z∈Z,m z / |z.im|) ≤ 18*C*L^2 := by
    have hb0 : 1≤heightCut x := by linarith only [heightCut_ge hx,hx]
    have hrec := finite_height_reciprocal Z (fun z => |z.im|) m hb0
      (show 0≤2*(C*L) by positivity) (fun z hz => ⟨hH.trans (hZ z hz).2.2.1,(hZ z hz).2.2.2⟩)
      (fun z _ => Nat.cast_nonneg _)
      (unit_abs_height_weight Z Complex.im m (fun z _ => Nat.cast_nonneg _) hLocal)
    have hLog := (log_window_scale (q:=r) hx le_rfl (Nat.cast_le.mpr hrx)).2
    refine hrec.trans ?_
    calc
      _ ≤ (2*(C*L))*(9*L) := mul_le_mul_of_nonneg_left (by linarith only [hL,hLog]) (by positivity)
      _ = _ := by ring
  let M := (400*x^2*(18*C*L^2))*(∑ z∈Z,m z*(A z)^2/|z.im|)
  have hM : 0≤M := by
    unfold M
    positivity
  have hpt (t : ℝ) (ht : t∈Set.Icc (-R) R) : ‖sharpZeroTerm X a b χ (sharpHighHeight X P) t‖^2≤M := by
    let γ := 2*Real.pi*t
    have hγ : 4*|γ| *x≤H := by
      have ht' : |t|≤R := abs_le.mpr ht
      have h4 : 4*(2*Real.pi)≤32 := by linarith only [Real.pi_lt_four]
      rw [show |γ|=(2*Real.pi)*|t| by unfold γ; rw [abs_mul,abs_of_nonneg (by positivity)]]
      calc
        _ = (4*(2*Real.pi))*(|t| *x) := by ring
        _ ≤ 32*(p/(r:ℝ)) := mul_le_mul h4
          ((mul_le_mul_of_nonneg_right ht' hxp.le).trans hRx) (by positivity) (by norm_num)
        _ ≤ 32*(p/(χ.conductor:ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp.le hcp hcr) (by norm_num)
        _ ≤ H := by
          unfold H shortHeight
          have hPow : 1≤x^(1/25:ℝ) := Real.one_le_rpow hx (by norm_num)
          calc
            _ = 32*1*p/(χ.conductor:ℝ) := by ring
            _ ≤ _ := by gcongr
    have haR : x≤(a:ℝ) := Nat.cast_le.mpr ha
    have habR : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b from hab)
    have hbR : (b:ℝ)+1≤2*x := by
      have hh : ((b+1:ℕ):ℝ)≤((2*X:ℕ):ℝ) := Nat.cast_le.mpr hb
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_two,x] using hh
    have hP (z : ℂ) (hz : z∈Z) :
        ‖GoldbachTwistedMellin.transform a b γ z‖≤20*x*A z/|z.im| := by
      obtain ⟨hβ,hβ',ht,_⟩ := hZ z hz
      have hz0 : 0 < |z.im| := (zero_lt_one.trans_le hH).trans_le ht
      have hb := (norm_window_modes hxp haR habR hbR γ z (by linarith only [hβ]) hβ').2.2
        hz0 (hγ.trans ht)
      refine hb.trans_eq ?_
      have he : x^z.re=x*A z := by
        calc
          _ = x^((1:ℝ)+(z.re-1)) := by rw [show (1:ℝ)+(z.re-1)=z.re by ring]
          _ = _ := by rw [Real.rpow_add hxp,Real.rpow_one]
      rw [he]
      ring
    have hh := finite_nonstationary_sq Z m (fun z => |z.im|) A
      (fun z => GoldbachTwistedMellin.transform a b γ z) hxp.le
      (show 0≤18*C*L^2 by positivity)
      (fun z hz => (zero_lt_one.trans_le hH).trans_le (hZ z hz).2.2.1)
      (fun z _ => Nat.cast_nonneg _) (fun z _ => by unfold A; positivity) hP hRec
    change ‖∑ z∈Z,(analyticOrderNatAt (regularizedL χ) z:ℂ)*GoldbachTwistedMellin.transform a b γ z‖^2≤M
    simpa only [M,m,Complex.ofReal_natCast] using hh
  have hCont := continuous_sharpZeroTerm (zero_lt_one.trans_le (hX.trans ha)) hab X χ (sharpHighHeight X P)
  have hInt : bandEnergy (sharpZeroTerm X a b χ (sharpHighHeight X P)) R≤(2*R)*M := by
    unfold bandEnergy
    refine (setIntegral_mono_on (hCont.norm.pow 2).integrableOn_Icc
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc hpt).trans_eq ?_
    rw [setIntegral_const,Real.volume_real_Icc_of_le (neg_le_self hR),smul_eq_mul]
    ring
  refine hInt.trans ?_
  have hR' : R≤p/((r:ℝ)*x) := by
    apply (le_div_iff₀ (mul_pos hr₀ hxp)).mpr
    calc
      _ = (r:ℝ)*(R*x) := by ring
      _ ≤ (r:ℝ)*(p/(r:ℝ)) := mul_le_mul_of_nonneg_left hRx hr₀.le
      _ = p := by field_simp
  calc
    _ ≤ (2*(p/((r:ℝ)*x)))*M := by gcongr
    _ = _ := by
      have hAeq (z : ℂ) : (A z)^2=x^(2*z.re-2) := by
        dsimp only [A]
        rw [←Real.rpow_mul_natCast hxp.le]
        congr 1
        push_cast
        ring
      unfold M
      simp_rw [hAeq]
      change _ = (14400*C*L^2*x)*(∑ z∈Z,p/((r:ℝ)*|z.im|)*(m z*x^(2*z.re-2)))
      simp only [←mul_assoc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      have hHz : 0 < |z.im| := (zero_lt_one.trans_le hH).trans_le (hZ z hz).2.2.1
      field_simp [hHz.ne']
      <;> ring

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset MeasureTheory Goldbach GoldbachTypeII GoldbachTwistedMellin GoldbachConductorRegroup
open scoped Classical

private theorem sharpHigh_primitive :
    ∃ C : ℝ,0<C ∧ ∀ (n X a b P : ℕ) {W : ℝ},
      2≤X → 100≤Real.log (X:ℝ) → X≤a → a<b → b+1≤2*X → b≤n → 1≤P →
      (P:ℝ)≤(X:ℝ)^(19/100:ℝ) → 0≤W → W≤(P:ℝ) →
      (∑ r ∈ Icc 1 P,∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        bandEnergy (sharpProfile X a b r χ (sharpHighHeight X P)) (radius n r W)) ≤
      C*(logScale (X:ℝ))^16*(X:ℝ)^(961/1000:ℝ) := by
  obtain ⟨K,hK,hPer⟩ := sharpHigh_per_character
  obtain ⟨C,hC,hAll⟩ := sharpHigh_weighted
  refine ⟨K*C,by positivity,?_⟩
  intro n X a b P W hX hLog ha hab hb hbn hP hPr hW hWP
  let x : ℝ := X
  let L := logScale x
  have hx : 1≤x := Nat.cast_le.mpr (by omega : 1≤X)
  have hxp := zero_lt_one.trans_le hx
  have hXP : P≤X := Nat.cast_le.mp (hPr.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
      (show (19/100:ℝ)≤1 by norm_num)))
  let U (r : ℕ) := (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive)
  let f (r : ℕ) (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    if hr : r ≠ 0 then
      let _ : NeZero r := ⟨hr⟩
      (P:ℝ)/((r:ℝ)*|z.im|)*((analyticOrderNatAt (regularizedL χ) z:ℝ)*x^(2*z.re-2))
    else 0
  let g (r : ℕ) (χ : DirichletCharacter ℂ r) : ℝ :=
    if hr : r ≠ 0 then
      let _ : NeZero r := ⟨hr⟩
      ∑ z ∈ (exceptionalZeros χ (heightCut x)).filter (sharpHighHeight X P r),f r χ z
    else 0
  have hBound (r : ℕ) (hr : r∈Icc 1 P) (χ : DirichletCharacter ℂ r) (hχ : χ∈U r) :
      bandEnergy (sharpProfile X a b r χ (sharpHighHeight X P)) (radius n r W) ≤
        (K*L^2*x)*g r χ := by
    let _ : NeZero r := ⟨(zero_lt_one.trans_le (mem_Icc.mp hr).1).ne'⟩
    have hp : χ.IsPrimitive := (mem_filter.mp hχ).2
    have hp' : χ.conductor=r := hp
    simp only [sharpProfile,g,dite_eq_left (NeZero.ne r)]
    exact (hPer n X a b P r (by omega) ha hab hb hbn (mem_Icc.mp hr).2 hXP hW hWP χ).trans_eq
      (by simp only [hp',f,dite_eq_left (NeZero.ne r),L,x])
  have hReindex := sharpHeightTags_sum X P (sharpHighHeight X P) f
  have hMass : (∑ r ∈ Icc 1 P,∑ χ∈U r,g r χ) ≤ C*L^14*x^(-39/1000:ℝ) := by
    rw [←hReindex]
    simpa only [f,dite_eq_left (Nat.succ_ne_zero _),x,L] using hAll X P hX hLog hP hPr
  have hPow : x*x^(-39/1000:ℝ)=x^(961/1000:ℝ) := by
    calc
      _ = x^(1:ℝ)*x^(-39/1000:ℝ) := by rw [Real.rpow_one]
      _ = x^((1:ℝ)+(-39/1000)) := by rw [Real.rpow_add hxp]
      _ = _ := by norm_num
  change (∑ r ∈ Icc 1 P,∑ χ ∈ U r,_)≤_
  calc
    _ ≤ ∑ r ∈ Icc 1 P,∑ χ ∈ U r,(K*L^2*x)*g r χ :=
      sum_le_sum (fun r hr => sum_le_sum (fun χ hχ => hBound r hr χ hχ))
    _ = (K*L^2*x)*(∑ r ∈ Icc 1 P,∑ χ ∈ U r,g r χ) := by simp only [mul_sum]
    _ ≤ (K*L^2*x)*(C*L^14*x^(-39/1000:ℝ)) := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = (K*C)*L^16*(x*x^(-39/1000:ℝ)) := by ring
    _ = _ := by rw [hPow]

end GoldbachCoprimeNarrow



namespace GoldbachSharpWindowGram
/-- A concrete cutoff instance for baseline declarations whose source was
checked under a global cutoff variable. -/
private theorem sharpNominalCutoff_bounds (X : ℕ) (hX : 2^200≤4*X) :
    let x := (((4*X:ℕ):ℝ))
    let y := x^(41/200:ℝ)
    x^(203/1000:ℝ)≤2*(⌊y⌋₊:ℝ) ∧ x^(1/5:ℝ)≤(⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ)≤y := by
  intro x y
  have hXr : (2:ℝ)^200≤x := by
    change (2:ℝ)^200≤((4*X:ℕ):ℝ)
    exact_mod_cast hX
  have hx1 : 1≤x := (show (1:ℝ)≤(2:ℝ)^200 by norm_num).trans hXr
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤(2:ℝ)^200) hXr
    (by norm_num : (0:ℝ)≤1/200)
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at ha
  norm_num at ha
  have hm : 2*x^(1/5:ℝ)≤y := calc
    _ ≤ x^(1/200:ℝ)*x^(1/5:ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [←Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0≤y := Real.rpow_nonneg hx0.le _
  have h1 : 1≤x^(1/5:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊:ℝ)+1 := Nat.lt_floor_add_one y
  have hpow : x^(203/1000:ℝ)≤y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_,?_,Nat.floor_le hy0⟩
  · linarith only [hfloor,hm,h1]
  · linarith only [hfloor,hm,h1]

private noncomputable abbrev sharpNominalCutoff : GoldbachMajorCutoff where
  value X := ⌊((4*X:ℕ):ℝ)^(41/200:ℝ)⌋₊
  lower X hX := (sharpNominalCutoff_bounds X hX).1
  principalLower X hX := (sharpNominalCutoff_bounds X hX).2.1
  upper X hX := (sharpNominalCutoff_bounds X hX).2.2


open Set MeasureTheory Filter Complex
open scoped SchwartzMap FourierTransform ContDiff Topology ComplexInnerProductSpace

private theorem compactBand_DCT {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {K : Set ℝ} (hK : IsCompact K) {f : ℕ → ℝ → G} {F : ℝ → G}
    {M : ℝ} (hc : ∀ n, Continuous (f n)) (hb : ∀ n x, ‖f n x‖ ≤ M)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n => ∫ x in K, f n x) atTop (𝓝 (∫ x in K, F x)) :=
  tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hc n).aestronglyMeasurable)
    (integrableOn_const hK.measure_lt_top.ne)
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ ht)

private theorem schwartz_fourier_time_energy (g : 𝓢(ℝ, ℂ)) :
    (∫ ξ, ‖(𝓕 g) ξ‖^2) = ∫ x, ‖g x‖^2 :=
  SchwartzMap.integral_norm_sq_fourier g

private theorem schwartz_angular_band (g : 𝓢(ℝ, ℂ)) (R : ℝ) :
    (∫ β in Icc (-R) R, ‖(𝓕 g) (-(β/(2*Real.pi)))‖^2) ≤ 2*Real.pi*(∫ x, ‖g x‖^2) := by
  let a : ℝ := -(1/(2*Real.pi))
  let F (ξ : ℝ) : ℝ := ‖(𝓕 g) ξ‖^2
  have ha : a ≠ 0 := neg_ne_zero.mpr (one_div_pos.mpr (by positivity)).ne'
  have haInv : |a⁻¹| = 2*Real.pi := by
    simp only [a,inv_neg,inv_div,div_one,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  have hI : Integrable F := (memLp_two_iff_integrable_sq_norm
    (𝓕 g : 𝓢(ℝ,ℂ)).continuous.aestronglyMeasurable).mp ((𝓕 g : 𝓢(ℝ,ℂ)).memLp 2)
  have hE (β : ℝ) : -(β/(2*Real.pi))=a*β := by unfold a; ring
  simp_rw [hE]
  calc
    _ ≤ ∫ β, F (a*β) := setIntegral_le_integral (hI.comp_mul_left' ha) (ae_of_all _ fun _ => sq_nonneg _)
    _ = _ := by
      rw [Measure.integral_comp_mul_left F a,haInv,smul_eq_mul]
      exact congrArg (fun z => 2*Real.pi*z) (schwartz_fourier_time_energy g)

private theorem compactSchwartzApprox {f : ℝ → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : 0 < B) (hfzero : ∀ x, B < |x| → f x=0) :
    ∃ (K : Set ℝ) (G : ℕ → 𝓢(ℝ,ℂ)) (C : ℝ), IsCompact K ∧
      (∀ x, x ∉ K → f x=0) ∧ (∀ n x, x ∉ K → G n x=0) ∧
      (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x))) ∧
      (∀ n x, ‖G n x‖ ≤ C) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨B,B+1,hB,by linarith⟩
  let K : Set ℝ := Metric.closedBall 0 (B+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hφz (x : ℝ) (hx : x∉K) : φ x=0 := by
    apply φ.zero_of_le_dist
    have hh := not_le.mp (show ¬dist x 0≤B+1 from hx)
    exact hh.le
  have hfz (x : ℝ) (hx : x∉K) : f x=0 := by
    apply hfzero
    have hh := not_le.mp (show ¬dist x 0≤B+1 from hx)
    rw [Real.dist_eq,sub_zero] at hh
    linarith only [hh]
  have hfcomp : HasCompactSupport f := by
    apply hK.of_isClosed_subset isClosed_closure
    exact closure_minimal (fun x hx => not_imp_comm.mp (hfz x) hx) hK.isClosed
  let e (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hep (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he₁ (n : ℕ) : e n ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have hlim : Tendsto e atTop (𝓝 0) := by
    simpa only [e,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  choose g hgd hg using fun n =>
    (hfcomp.uniformContinuous_of_continuous hf).exists_contDiff_dist_le (hep n)
  have hφf (x : ℝ) : φ x • f x = f x := by
    by_cases hx : |x|≤B
    · have hφ : φ x=1 := φ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx)
      rw [hφ,one_smul]
    · rw [hfzero _ (not_le.mp hx),smul_zero]
  let G (n : ℕ) : 𝓢(ℝ,ℂ) :=
    (φ.hasCompactSupport.smul_right (f':=g n)).toSchwartzMap (φ.contDiff.smul (hgd n))
  have hGz (n : ℕ) (x : ℝ) (hx : x∉K) : G n x=0 := by
    change φ x • g n x=0
    rw [hφz x hx,zero_smul]
  have hGdist (n : ℕ) (x : ℝ) : dist (G n x) (f x) ≤ e n := by
    change dist (φ x • g n x) (f x) ≤ e n
    nth_rw 1 [←hφf x]
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans (by simpa [dist_eq_norm] using (hg n x).le)
  have hGc (x : ℝ) : Tendsto (fun n => G n x) atTop (𝓝 (f x)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    exact eventually_atTop.mp (Filter.Eventually.mono ((tendsto_order.1 hlim).2 ε hε)
      (fun n hn => (hGdist n x).trans_lt hn))
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let C := max A 0
  have hC : 0≤C := le_max_right _ _
  have hfn (x : ℝ) : ‖f x‖ ≤ C := by
    by_cases hx : x∈K
    · exact (hA x hx).trans (le_max_left _ _)
    · rw [hfz x hx,norm_zero]
      exact hC
  have hGn (n : ℕ) (x : ℝ) : ‖G n x‖ ≤ C+1 := by
    have h := norm_add_le (G n x-f x) (f x)
    rw [sub_add_cancel,←dist_eq_norm] at h
    exact (h.trans (add_le_add ((hGdist n x).trans (he₁ n)) (hfn x))).trans_eq (add_comm _ _)
  exact ⟨K,G,C+1,hK,hfz,hGz,hGc,hGn⟩

private theorem schwartz_sq_tendsto {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℂ} {G : ℕ → 𝓢(ℝ,ℂ)} {C : ℝ}
    (hfz : ∀ x, x ∉ K → f x=0) (hGz : ∀ n x, x ∉ K → G n x=0)
    (hGc : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x)))
    (hGn : ∀ n x, ‖G n x‖ ≤ C) :
    Tendsto (fun n => ∫ x, ‖G n x‖^2) atTop (𝓝 (∫ x, ‖f x‖^2)) := by
  have h := compactBand_DCT (G:=ℝ) hK (F:=fun x => ‖f x‖^2) (f:=fun n x => ‖G n x‖^2)
    (M:=C^2) (fun n => (G n).continuous.norm.pow 2)
    (fun n x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hGn n x) 2)
    (fun x => (hGc x).norm.pow 2)
  have hSetG (n : ℕ) : (∫ x in K, ‖G n x‖^2) = ∫ x, ‖G n x‖^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hGz n x hx])
  have hSetF : (∫ x in K, ‖f x‖^2) = ∫ x, ‖f x‖^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hfz x hx])
  simpa only [hSetG,hSetF] using h

private theorem schwartz_fourier_tendsto {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℂ} {G : ℕ → 𝓢(ℝ,ℂ)} {C : ℝ}
    (hfz : ∀ x, x ∉ K → f x=0) (hGz : ∀ n x, x ∉ K → G n x=0)
    (hGc : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x)))
    (hGn : ∀ n x, ‖G n x‖ ≤ C) (ξ : ℝ) :
    Tendsto (fun n => (𝓕 (G n)) ξ) atTop (𝓝 ((𝓕 f) ξ)) := by
  let χ : ℝ → ℂ := fun x => Complex.exp (((-2*Real.pi*inner ℝ x ξ:ℝ):ℂ)*Complex.I)
  have hχ : Continuous χ := by unfold χ; fun_prop
  have hχn (x : ℝ) : ‖χ x‖=1 := Complex.norm_exp_ofReal_mul_I _
  have h := compactBand_DCT (G:=ℂ) hK (F:=fun x => χ x*f x) (f:=fun n x => χ x*G n x)
    (M:=C) (fun n => hχ.mul (G n).continuous)
    (fun n x => by rw [norm_mul,hχn,one_mul]; exact hGn n x)
    (fun x => (hGc x).const_mul (χ x))
  have hSetG (n : ℕ) : (∫ x in K, χ x * G n x) = ∫ x, χ x * G n x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hGz n x hx])
  have hSetF : (∫ x in K, χ x*f x) = ∫ x, χ x*f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hfz x hx])
  simp only [SchwartzMap.fourier_coe,Real.fourier_eq',smul_eq_mul]
  simpa only [hSetG,hSetF,χ] using h

private theorem schwartz_fourier_uniform_bound {K : Set ℝ} (hK : IsCompact K)
    {G : ℕ → 𝓢(ℝ,ℂ)} {C : ℝ}
    (hGz : ∀ n x, x ∉ K → G n x=0) (hGn : ∀ n x, ‖G n x‖ ≤ C)
    (n : ℕ) (ξ : ℝ) : ‖(𝓕 (G n)) ξ‖ ≤ (volume.real K)*C := by
  rw [SchwartzMap.fourier_coe]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  have hZG : (∫ x in K, ‖G n x‖) = ∫ x, ‖G n x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hGz n x hx])
  rw [←hZG]
  have hOn : IntegrableOn (fun _ : ℝ => C) K volume := integrableOn_const hK.measure_lt_top.ne
  refine (setIntegral_mono_on (G n).integrable.norm.integrableOn hOn
    hK.isClosed.measurableSet (fun x _ => hGn n x)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

set_option maxHeartbeats 400000 in
private theorem schwartz_frequency_tendsto {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℂ} {G : ℕ → 𝓢(ℝ,ℂ)} {C : ℝ}
    (hfz : ∀ x, x ∉ K → f x=0) (hGz : ∀ n x, x ∉ K → G n x=0)
    (hGc : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x)))
    (hGn : ∀ n x, ‖G n x‖ ≤ C) (R : ℝ) :
    Tendsto (fun n => ∫ β in Icc (-R) R, ‖(𝓕 (G n)) (-(β/(2*Real.pi)))‖^2)
      atTop (𝓝 (∫ β in Icc (-R) R, ‖(𝓕 f) (-(β/(2*Real.pi)))‖^2)) := by
  let ξ (β : ℝ) : ℝ := -(β/(2*Real.pi))
  let u (n : ℕ) (β : ℝ) : ℝ := ‖(𝓕 (G n)) (ξ β)‖^2
  let w (β : ℝ) : ℝ := ‖(𝓕 f) (ξ β)‖^2
  have hξ : Continuous ξ := (continuous_id.div_const _).neg
  have hu (n : ℕ) : Continuous (u n) := ((𝓕 (G n) : 𝓢(ℝ,ℂ)).continuous.comp hξ).norm.pow _
  have huw (β : ℝ) : Tendsto (fun n => u n β) atTop (𝓝 (w β)) := by
    exact (schwartz_fourier_tendsto hK hfz hGz hGc hGn (ξ β)).norm.pow _
  have hcu (n : ℕ) (β : ℝ) : ‖u n β‖ ≤ ((volume.real K)*C)^2 := by
    have hN : ‖(𝓕 (G n)) (ξ β)‖ ≤ (volume.real K)*C :=
      schwartz_fourier_uniform_bound hK hGz hGn n (ξ β)
    change |‖(𝓕 (G n)) (ξ β)‖ ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hN _
  exact compactBand_DCT (G:=ℝ) (isCompact_Icc : IsCompact (Icc (-R) R)) hu hcu huw

private theorem continuous_angular_band {f : ℝ → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : 0 < B) (hfzero : ∀ x, B < |x| → f x=0) (R : ℝ) :
    (∫ β in Icc (-R) R, ‖(𝓕 f) (-(β/(2*Real.pi)))‖^2) ≤ 2*Real.pi*(∫ x, ‖f x‖^2) := by
  obtain ⟨K,G,C,hK,hfz,hGz,hGc,hGn⟩ := compactSchwartzApprox hf hB hfzero
  exact le_of_tendsto_of_tendsto' (schwartz_frequency_tendsto hK hfz hGz hGc hGn R)
    ((schwartz_sq_tendsto hK hfz hGz hGc hGn).const_mul (2*Real.pi))
    (fun n => schwartz_angular_band (G n) R)

open Finset GoldbachTwistedMellin GoldbachZeroStrip
open scoped Interval

private noncomputable def sharpGramCutoff : ContDiffBump (0:ℝ) :=
  ⟨1,2,by norm_num,by norm_num⟩

private theorem sharpGramCutoff_support : tsupport (sharpGramCutoff : ℝ → ℝ) ⊆ Set.Icc (-2:ℝ) 2 := by
  rw [sharpGramCutoff.tsupport_eq]
  intro x hx
  have h : |x|≤2 := by simpa [sharpGramCutoff,Real.dist_eq] using hx
  exact abs_le.mp h

private theorem sharpGramCutoff_eq_one {X x : ℝ} (hX : 0<X) (hx : X≤x) (h₂ : x≤2*X) :
    sharpGramCutoff (Real.log x-Real.log X)=1 := by
  have hp := hX.trans_le hx
  have h₀ := Real.log_le_log hX hx
  have h₁ := Real.log_le_log hp h₂
  rw [Real.log_mul (by norm_num) hX.ne'] at h₁
  apply sharpGramCutoff.one_of_mem_closedBall
  change dist (Real.log x-Real.log X) 0≤1
  rw [Real.dist_eq,sub_zero]
  exact abs_le.mpr ⟨by linarith only [h₀],by linarith only [h₁,Real.log_two_lt_d9]⟩

private theorem sharpTaper_bounds (a b x : ℝ) : 0≤taper a b x ∧ taper a b x≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one ((min_le_right ..).trans (min_le_left ..))⟩

private noncomputable def sharpTimeSum {ι : Type*} (S : Finset ι) (z c : ι→ℂ)
    (a b x : ℝ) : ℂ := (taper a b x:ℂ)*(∑ j∈S,c j*(x:ℂ)^((z j)-1))

private theorem sharpTime_zero {ι : Type*} (S : Finset ι) (z c : ι→ℂ) {a b x : ℝ}
    (hx : x∉Set.Ioc a (b+1)) : sharpTimeSum S z c a b x=0 := by
  unfold sharpTimeSum
  have he : taper a b x=0 := by
    by_cases ha : x≤a
    · exact taper_left ha
    · apply taper_right
      exact le_of_lt (lt_of_not_ge fun hb => hx ⟨lt_of_not_ge ha,hb⟩)
  simp [he]

private theorem sharpTime_continuous {ι : Type*} (S : Finset ι) (z c : ι→ℂ)
    {a : ℝ} (ha : 0<a) (b : ℝ) : Continuous (sharpTimeSum S z c a b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : 0<x
  · unfold sharpTimeSum
    refine ((Complex.continuous_ofReal.comp (continuous_taper a b)).continuousAt).mul ?_
    apply ContinuousOn.continuousAt (s:=Set.Ioi 0) _ (Ioi_mem_nhds hx)
    apply continuousOn_finsetSum
    intro j _ u hu
    exact (((differentiableAt_id.ofReal_cpow_const (z j-1) hu.ne').continuousAt).const_mul _).continuousWithinAt
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show x<a by linarith)] with u hu
    exact sharpTime_zero S z c (fun h => (not_lt_of_ge (le_of_lt hu)) h.1)

private theorem sharpTime_fourier {ι : Type*} (S : Finset ι) (z c : ι→ℂ)
    {a b : ℝ} (ha : 0<a) (hab : a+1≤b) (β : ℝ) :
    (𝓕 (sharpTimeSum S z c a b)) (-(β/(2*Real.pi))) =
      ∑ j∈S,c j*transform a b β (z j) := by
  rw [Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Ioc a (b+1))
    (fun x hx => by simp [sharpTime_zero S z c hx]),
    ←intervalIntegral.integral_of_le (show a≤b+1 by linarith)]
  simp_rw [transform_eq_taper_integral ha hab,←intervalIntegral.integral_const_mul]
  have hI (j : ι) : IntervalIntegrable
      (fun x => c j*((taper a b x:ℂ)*density β (z j) x)) volume a (b+1) := by
    have hh : ContinuousOn (fun x => density β (z j) x) (Set.Icc a (b+1)) := by
      intro x hx
      exact (continuousAt_density β (z j) (ha.trans_le hx.1)).continuousWithinAt
    exact ((continuousOn_const.mul ((Complex.continuous_ofReal.comp (continuous_taper a b)).continuousOn.mul hh))).intervalIntegrable_of_Icc (by linarith)
  rw [←intervalIntegral.integral_finsetSum (fun j _ => hI j)]
  apply intervalIntegral.integral_congr
  intro x hx
  have hphase : -2*Real.pi*inner ℝ x (-(β/(2*Real.pi))) = β*x := by
    change -2*Real.pi*((-(β/(2*Real.pi)))*x)=β*x
    field_simp [Real.pi_ne_zero]
  dsimp only
  rw [hphase]
  unfold sharpTimeSum
  rw [←mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold GoldbachTwistedMellin.density GoldbachTwistedMellin.phase
  ring

/-- An arbitrary exact integer trapezoid in a dyadic block has a uniform
Mellin energy bound from the unit-height zero count. -/
theorem sharpWindowMellin_energy :
    ∃ A : ℝ, 0≤A ∧ ∀ {ι : Type} (S : Finset ι) (z c : ι→ℂ)
      {X a b R B : ℝ}, 1≤X → X≤a → a+1≤b → b+1≤2*X → 0≤B →
      (∀ j∈S, 0≤(z j).re ∧ (z j).re≤1) →
      (∀ u : ℝ, ((S.filter (fun j => u≤ -(z j).im/(2*Real.pi) ∧
         -(z j).im/(2*Real.pi)≤u+1)).card:ℝ)≤B) →
      (∫ β in Set.Icc (-R) R, ‖∑ j∈S,c j*transform a b β (z j)‖^2) ≤
        A*B*(∑ j∈S,‖c j‖^2*X^(2*(z j).re-1)) := by
  let _ : GoldbachMajorCutoff := sharpNominalCutoff
  have hω : ContDiff ℝ ∞ (sharpGramCutoff : ℝ→ℝ) := sharpGramCutoff.contDiff
  obtain ⟨A,hA,hgram⟩ := compact_weighted_zero_energy hω sharpGramCutoff_support
  refine ⟨2*Real.pi*A*8,by positivity,?_⟩
  intro ι S z c X a b R B hX ha hab hb hB hz hu
  have hXp : 0<X := zero_lt_one.trans_le hX
  let G : 𝓢(ℝ,ℂ) := ∑ j∈S, c j • weightedPowerSchwartz hXp (z j) hω sharpGramCutoff_support
  let f := sharpTimeSum S z c a b
  have hfa (x : ℝ) (hx : 2*X < |x|) : f x=0 := by
    apply sharpTime_zero S z c
    intro ht
    rw [abs_of_pos ((hXp.trans_le ha).trans ht.1)] at hx
    exact (not_lt_of_ge (ht.2.trans hb)) hx
  have hfC : Continuous f := sharpTime_continuous S z c (hXp.trans_le ha) b
  have hnorm (x : ℝ) : ‖f x‖≤‖G x‖ := by
    by_cases hx : x∈Set.Ioc a (b+1)
    · have hx₁ := ha.trans hx.1.le
      have hx₂ := hx.2.trans hb
      have hxp := hXp.trans_le hx₁
      have hG : G x = ∑ j∈S,c j*(x:ℂ)^((z j)-1) := by
        simp only [G,sum_apply,smul_apply,smul_eq_mul,weightedPowerSchwartz_apply,
          weightedPower,hxp,ite_true,sharpGramCutoff_eq_one hXp hx₁ hx₂,Complex.ofReal_one,one_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxp.ne'),←Complex.ofReal_log hxp.le,mul_comm (z j-1)]
      rw [hG]
      change ‖(taper a b x:ℂ)*(∑ j∈S,c j*(x:ℂ)^((z j)-1))‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sharpTaper_bounds a b x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (sharpTaper_bounds a b x).2
    · rw [show f x=0 from sharpTime_zero S z c hx,norm_zero]
      positivity
  have hfcompact : HasCompactSupport (fun x => ‖f x‖^2) := by
    apply (isCompact_Icc : IsCompact (Set.Icc (-(2*X)) (2*X))).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hneg
    have hx₀ := hfa x (not_le.mp (fun h => hneg (abs_le.mp h)))
    exact Function.mem_support.mp hx (by simp [hx₀])
  have hIf : Integrable (fun x => ‖f x‖^2) := (hfC.norm.pow 2).integrable_of_hasCompactSupport hfcompact
  have hIG : Integrable (fun x => ‖G x‖^2) :=
    (memLp_two_iff_integrable_sq_norm G.continuous.aestronglyMeasurable).mp (G.memLp 2)
  have htime := integral_mono hIf hIG (fun x => pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2)
  have hband := continuous_angular_band hfC (by positivity : 0<2*X) hfa R
  have hcopy : ∀ β, (𝓕 f) (-(β/(2*Real.pi))) = ∑ j∈S,c j*transform a b β (z j) :=
    sharpTime_fourier S z c (hXp.trans_le ha) hab
  simp_rw [hcopy] at hband
  have hFG (ξ : ℝ) : (𝓕 G) ξ = ∑ j∈S,c j * (𝓕 (weightedPowerSchwartz hXp (z j) hω sharpGramCutoff_support)) ξ := by
    simp only [G,FourierTransform.fourier_sum,FourierTransform.fourier_smul,sum_apply,
      smul_apply,smul_eq_mul]
  calc
    _ ≤ 2*Real.pi*(∫ x, ‖f x‖^2) := hband
    _ ≤ 2*Real.pi*(∫ x, ‖G x‖^2) := mul_le_mul_of_nonneg_left htime (by positivity)
    _ = 2*Real.pi*(∫ ξ, ‖(𝓕 G) ξ‖^2) := by rw [schwartz_fourier_time_energy]
    _ ≤ 2*Real.pi*((A*(8*B))*(∑ j∈S,‖c j‖^2*X^(2*(z j).re-1))) := by
      simp_rw [hFG]
      exact mul_le_mul_of_nonneg_left (hgram S z c hX hB hz hu) (by positivity)
    _ = _ := by ring


theorem sharpSingleWindowMellin_energy :
    ∃ A : ℝ, 0≤A ∧ ∀ {X a b R : ℝ}, 1≤X → X≤a → a+1≤b → b+1≤2*X →
      ∀ z : ℂ, 0≤z.re → z.re≤1 →
      (∫ β in Set.Icc (-R) R, ‖transform a b β z‖^2) ≤ A*X^(2*z.re-1) := by
  obtain ⟨A,hA,hE⟩ := sharpWindowMellin_energy
  refine ⟨A,hA,?_⟩
  intro X a b R hX ha hab hb z hz₀ hz₁
  have hunit (u : ℝ) : (((({z} : Finset ℂ).filter
      (fun j : ℂ => u≤ -j.im/(2*Real.pi) ∧ -j.im/(2*Real.pi)≤u+1)).card):ℝ)≤1 := by
    have h := Finset.card_filter_le ({z} : Finset ℂ)
      (fun j : ℂ => u≤ -j.im/(2*Real.pi) ∧ -j.im/(2*Real.pi)≤u+1)
    rw [Finset.card_singleton] at h
    exact_mod_cast h
  have h := hE (X:=X) (a:=a) (b:=b) (R:=R) (B:=1) {z} id (fun _ => (1:ℂ))
    hX ha hab hb (by norm_num) (fun j hj => by
      have hjz := Finset.mem_singleton.mp hj
      subst j
      exact ⟨hz₀,hz₁⟩)
    (fun u => by simpa only [id_eq] using hunit u)
  simpa only [Finset.sum_singleton,id_eq,norm_one,one_pow,one_mul,mul_one] using h


end GoldbachSharpWindowGram


namespace GoldbachCoprimeNarrow

open Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin GoldbachConductorRegroup
  GoldbachFarZeroEnergy GoldbachCorrectionCounts GoldbachSpectralGeometry
  GoldbachHybridSieve GoldbachLowZeroEnergy GoldbachLowZeroGapEnergy
open scoped Classical Topology Pointwise


private theorem sharpAngular_rescale (F : ℝ → ℂ) (R : ℝ) :
    bandEnergy (fun β => F ((2*Real.pi)*β)) R ≤ bandEnergy F (2*Real.pi*R) := by
  let c := 2*Real.pi
  have hc : 0<c := mul_pos (by norm_num) Real.pi_pos
  have hinv : c⁻¹≤1 := inv_le_one_of_one_le₀
    (show 1≤c by dsimp [c]; linarith only [Real.pi_gt_three])
  have he : c • Set.Icc (-R) R = Set.Icc (-(c*R)) (c*R) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne',Set.mem_Icc,Set.mem_Icc]
    simp only [smul_eq_mul,←div_eq_inv_mul]
    rw [le_div_iff₀ hc,div_le_iff₀ hc]
    constructor <;> rintro ⟨hl,hu⟩ <;> exact ⟨by linarith only [hl],by linarith only [hu]⟩
  have hz := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
    (fun β : ℝ => ‖F β‖^2) (Set.Icc (-R) R) hc
  simp only [smul_eq_mul,Module.finrank_self,pow_one,he] at hz
  change (∫ β in Set.Icc (-R) R,‖F (c*β)‖^2) ≤ _
  rw [hz]
  exact mul_le_of_le_one_left (bandEnergy_nonneg F (c*R)) hinv

private theorem sharpZeroTerm_energy
    {q X a b : ℕ} [NeZero q] (hX : 1≤X) (ha : X≤a) (hab : a<b) (hb : b+1≤2*X)
    (χ : DirichletCharacter ℂ q) (keep : ℕ → ℂ → Prop) (R B A : ℝ)
    (hB : 0≤B)
    (hunit : ∀ u : ℝ,
      (((exceptionalZeros χ (heightCut (X:ℝ))).filter (fun z => u≤ -z.im/(2*Real.pi) ∧
        -z.im/(2*Real.pi)≤u+1)).card:ℝ)≤B)
    (hGram : ∀ (S : Finset ℂ) (z c : ℂ→ℂ)
      {X a b R B : ℝ}, 1≤X → X≤a → a+1≤b → b+1≤2*X → 0≤B →
      (∀ j∈S,0≤(z j).re ∧ (z j).re≤1) →
      (∀ u : ℝ,((S.filter (fun j => u≤ -(z j).im/(2*Real.pi) ∧
        -(z j).im/(2*Real.pi)≤u+1)).card:ℝ)≤B) →
      (∫ β in Set.Icc (-R) R,‖∑ j∈S,c j*GoldbachTwistedMellin.transform a b β (z j)‖^2) ≤
        A*B*(∑ j∈S,‖c j‖^2*X^(2*(z j).re-1))) :
    bandEnergy (sharpZeroTerm X a b χ keep) R ≤
      A*B*(∑ z ∈ (exceptionalZeros χ (heightCut (X:ℝ))).filter (keep χ.conductor),
        (analyticOrderNatAt (regularizedL χ) z:ℝ)^2*(X:ℝ)^(2*z.re-1)) := by
  let S := (exceptionalZeros χ (heightCut (X:ℝ))).filter (keep χ.conductor)
  let c (z : ℂ) := (analyticOrderNatAt (regularizedL χ) z:ℂ)
  let F (t : ℝ) := ∑ z ∈ S,c z*GoldbachTwistedMellin.transform a b t z
  have hz (z : ℂ) (hz : z∈S) : 0≤z.re ∧ z.re≤1 := by
    obtain ⟨hlo,_,hzero⟩ := (mem_exceptionalZeros χ (heightCut (X:ℝ)) z).mp (mem_filter.mp hz).1
    exact ⟨by linarith only [hlo],le_of_not_gt (fun hh => regularizedL_ne_zero_right χ hh hzero)⟩
  have hCard (u : ℝ) : ((S.filter (fun z => u≤ -z.im/(2*Real.pi) ∧
        -z.im/(2*Real.pi)≤u+1)).card:ℝ)≤B := by
    refine le_trans ?_ (hunit u)
    exact_mod_cast card_le_card (fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
  have hc := hGram (X:=(X:ℝ)) (a:=(a:ℝ)) (b:=(b:ℝ)) (R:=2*Real.pi*R) (B:=B) S id c
    (by exact_mod_cast hX) (by exact_mod_cast ha) (by exact_mod_cast (show a+1≤b from hab))
    (by exact_mod_cast hb) hB (by simpa only [id_eq] using hz) (by simpa only [id_eq] using hCard)
  change bandEnergy (fun t => F ((2*Real.pi)*t)) R ≤ _
  refine (sharpAngular_rescale F R).trans ?_
  simpa only [F,bandEnergy,c,id_eq,Complex.norm_natCast] using hc

private def sharpLowFar (X P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight (X:ℝ) (P:ℝ) (r:ℝ) ∧ z.re ≤ 1-farGap (X:ℝ)

private theorem sharpLowFar_primitive_eventually :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (P : ℕ), (P:ℝ) ≤4*(X:ℝ)^(41/200:ℝ) →
      (∑ r ∈ Icc 1 P,primitiveFiberEnergy (X:ℝ) r
        (selectedFarExceptionalZeros (X:ℝ) (fun r => shortHeight (X:ℝ) (P:ℝ) (r:ℝ)))) ≤
        C*(X:ℝ)/(1+Real.log (X:ℝ))^22 := by
  obtain ⟨C,hC,hB⟩ := selected_far_energy_all_conductors_le
  refine ⟨C,hC,?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hNat.eventually hB,eventually_ge_atTop (1:ℕ)] with X hB hX P hP
  refine le_trans ?_ (hB P hP)
  apply sum_le_sum
  intro r hr
  let _ : NeZero r := ⟨(zero_lt_one.trans_le (mem_Icc.mp hr).1).ne'⟩
  simp only [primitiveFiberEnergy,dite_eq_right (NeZero.ne r)]
  apply sum_le_sum
  intro χ _
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨hZ,hh,hβ⟩ := selectedFarExceptionalZeros_mem.mp hz
    apply selectedFarExceptionalZeros_mem.mpr
    refine ⟨hZ,hh.trans_le ?_,hβ⟩
    unfold shortHeight
    have hXr : (1:ℝ)≤X := Nat.cast_le.mpr hX
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXr (by norm_num))
        (by norm_num)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · intro z _ _
    positivity


private theorem sharpLowFar_band_eventually :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℕ in atTop, ∀ (P : ℕ), P≤X → (P:ℝ)≤4*(X:ℝ)^(41/200:ℝ) →
      ∀ {a b : ℕ}, X≤a → a<b → b+1≤2*X → ∀ R : ℕ→ℝ,
      (∑ r ∈ Icc 1 P, ∑ χ ∈ primitiveCharacters r,
        bandEnergy (sharpProfile X a b r χ (sharpLowFar X P)) (R r)) ≤
        K*(X:ℝ)/(1+Real.log (X:ℝ))^21 := by
  obtain ⟨C,hC,hFar⟩ := sharpLowFar_primitive_eventually
  obtain ⟨B,hB,hCount⟩ := uniform_exception_counts
  obtain ⟨A,hA,hGram⟩ := GoldbachSharpWindowGram.sharpWindowMellin_energy
  refine ⟨A*B*C+1,by positivity,?_⟩
  filter_upwards [hFar,eventually_ge_atTop (1:ℕ)] with X hFar hX P hPX hP a b ha hab hb R
  let U := 1+Real.log (X:ℝ)
  have hXR : (1:ℝ)≤X := Nat.cast_le.mpr hX
  have hU : 0<U := by dsimp [U]; linarith only [Real.log_nonneg hXR]
  let F := selectedFarExceptionalZeros (X:ℝ) (fun r => shortHeight (X:ℝ) (P:ℝ) (r:ℝ))
  let W (r : ℕ) := primitiveFiberEnergy (X:ℝ) r F
  have hrow (r : ℕ) (hr : r∈Icc 1 P) :
      (∑ χ ∈ primitiveCharacters r,bandEnergy (sharpProfile X a b r χ (sharpLowFar X P)) (R r)) ≤
        (A*(B*U))*W r := by
    obtain ⟨hr₁,hrP⟩ := mem_Icc.mp hr
    let _ : NeZero r := ⟨(zero_lt_one.trans_le hr₁).ne'⟩
    simp only [W,primitiveFiberEnergy,dite_eq_right (NeZero.ne r),mul_sum]
    apply sum_le_sum
    intro χ hχ
    rw [←mul_sum]
    have hcon : χ.conductor=r := (mem_filter.mp hχ).2
    have hS :
        ((exceptionalZeros χ (heightCut (X:ℝ))).filter (sharpLowFar X P χ.conductor)) = F r χ := by
      ext z
      rw [mem_filter,show z∈F r χ ↔ _ from selectedFarExceptionalZeros_mem]
      rw [hcon]
      simp only [sharpLowFar]
    have hunit := (hCount X hX r (hrP.trans hPX) χ).2.1
    have hbU : 0≤B*U := by positivity
    have hE := sharpZeroTerm_energy hX ha hab hb χ (sharpLowFar X P) (R r) (B*U) A hbU hunit hGram
    rw [hS] at hE
    unfold sharpProfile
    rw [dite_eq_left (NeZero.ne r)]
    exact hE
  calc
    _ ≤ ∑ r ∈ Icc 1 P,(A*(B*U))*W r := sum_le_sum hrow
    _ = (A*(B*U))*(∑ r ∈ Icc 1 P,W r) := (mul_sum ..).symm
    _ ≤ (A*(B*U))*(C*(X:ℝ)/U^22) :=
      mul_le_mul_of_nonneg_left (hFar P hP) (by positivity)
    _ = (A*B*C)*(X:ℝ)/U^21 := by field_simp
    _ ≤ (A*B*C+1)*(X:ℝ)/U^21 := by gcongr; linarith

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Filter MeasureTheory GoldbachSignedPairs GoldbachTwistedMellin GoldbachConductorRegroup
open scoped Classical Topology


private theorem nominalCutoff_le_of_power {X P : ℕ} (hX : 1≤X)
    (hP : (P:ℝ)≤(X:ℝ)^(19/100:ℝ)) : P≤nominalCutoff.value X := by
  apply Nat.le_floor
  have hX₁ : (1:ℝ)≤X := Nat.cast_le.mpr hX
  refine hP.trans ((Real.rpow_le_rpow_of_exponent_le hX₁
    (by norm_num : (19/100:ℝ)≤41/200)).trans ?_)
  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by norm_num)
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) X]

private theorem mem_nominal_of_cutoff {X P : ℕ} {i : GlobalMode}
    (hP : P≤nominalCutoff.value X) (hi : i∈globalModesAtCutoff X P) :
    i∈globalModesAt X := by
  rw [globalModesAt_eq_atCutoff]
  exact globalModesAtCutoff_subset hP hi

private theorem sharpNearOne_band:
    ∃ K : ℝ, 0≤K ∧ ∀ {X P a b : ℕ}, 1≤X → X≤a → a<b → b+1≤2*X →
      P≤nominalCutoff.value X →
      ∀ i ∈ globalModesAtCutoff X P, ∀ R : ℝ,
        bandEnergy (fun t => spectralCoefficient i *
          GoldbachTwistedMellin.transform a b (2*Real.pi*t) (spectralPoint i)) R ≤
        (K*Real.sqrt (X:ℝ)*modeMass X i)^2 := by
  obtain ⟨A,hA,hE⟩ := GoldbachSharpWindowGram.sharpSingleWindowMellin_energy
  refine ⟨Real.sqrt A,Real.sqrt_nonneg _,?_⟩
  intro X P a b hX ha hab hb hP i hi R
  let σ := (spectralPoint i).re
  let x : ℝ := X
  have hXp : 0<X := zero_lt_one.trans_le hX
  have hx : 0<x := Nat.cast_pos.mpr hXp
  have hi' := mem_nominal_of_cutoff hP hi
  obtain ⟨hσ,hσ₁⟩ := spectralPoint_re_bounds hi'
  let F (β : ℝ) := spectralCoefficient i * GoldbachTwistedMellin.transform a b β (spectralPoint i)
  refine (sharpAngular_rescale F R).trans ?_
  let s := 2*Real.pi*R
  have hB := hE (X:=x) (a:=(a:ℝ)) (b:=(b:ℝ)) (R:=s)
    (Nat.cast_le.mpr hX) (Nat.cast_le.mpr ha) (by exact_mod_cast (show a+1≤b from hab))
    (by change (b:ℝ)+1≤2*(X:ℝ); exact_mod_cast hb) (spectralPoint i) hσ hσ₁
  have hxpow : x^(2*σ-1) = x*(x^(σ-1))^2 := by
    calc
      _ = x^(1+(σ-1)*((2:ℕ):ℝ)) := by congr 1; push_cast; ring
      _ = _ := by rw [Real.rpow_add hx,Real.rpow_one,Real.rpow_mul_natCast hx.le]
  calc
    _ = (‖spectralCoefficient i‖^2)*(∫ β in Set.Icc (-s) s,
        ‖GoldbachTwistedMellin.transform a b β (spectralPoint i)‖^2) := by
      unfold bandEnergy F
      simp_rw [norm_mul,mul_pow]
      rw [integral_const_mul]
    _ ≤ (‖spectralCoefficient i‖^2)*(A*x^(2*σ-1)) :=
      mul_le_mul_of_nonneg_left hB (sq_nonneg _)
    _ = _ := by
      rw [norm_spectralCoefficient,modeMass_eq_spectral_power hXp hi',hxpow]
      change (modeOrder i:ℝ)^2*(A*(x*(x^(σ-1))^2)) =
        (Real.sqrt A*Real.sqrt x*((modeOrder i:ℝ)*x^(σ-1)))^2
      simp only [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hx.le]
      ring

private def sharpDyadicBlocks (n r J : ℕ) : Finset ℕ :=
  (range J).filter (fun j => min n (dyadicBound (r+j)) < min n (dyadicBound (r+j+1)))

private noncomputable def sharpDyadicModes (n r J P : ℕ) : Finset (Σ _j : ℕ, GlobalMode) :=
  (sharpDyadicBlocks n r J).sigma (fun j => globalModesAtCutoff (dyadicBound (r+j)) P)

private noncomputable def sharpDyadicProfile (n r : ℕ) (k : Σ _j : ℕ, GlobalMode) (t : ℝ) : ℂ :=
  let a := min n (dyadicBound (r+k.1))
  let b := min n (dyadicBound (r+k.1+1))
  if a < b then spectralCoefficient k.2 * GoldbachTwistedMellin.transform a b
    (2*Real.pi*t) (spectralPoint k.2) else 0

private noncomputable def sharpDyadicCost (K : ℝ) (r : ℕ) (k : Σ _j : ℕ, GlobalMode) : ℝ :=
  K*Real.sqrt (dyadicBound (r+k.1):ℝ)*modeMass (dyadicBound (r+k.1)) k.2

private theorem continuous_sharpDyadicProfile (n r : ℕ) (k : Σ _j : ℕ, GlobalMode) :
    Continuous (sharpDyadicProfile n r k) := by
  let a := min n (dyadicBound (r+k.1))
  let b := min n (dyadicBound (r+k.1+1))
  change Continuous (fun t : ℝ => if a < b then spectralCoefficient k.2 *
    GoldbachTwistedMellin.transform a b (2*Real.pi*t) (spectralPoint k.2) else 0)
  by_cases hab : a<b
  · have hGeo := dyadic_positive_geometry n (r+k.1) hab
    have ha : 0<a := by dsimp [a]; omega
    have habR : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b from hab)
    simp only [ite_eq_left hab]
    exact ((continuous_sharpTransform (Nat.cast_pos.mpr ha) habR (spectralPoint k.2)).comp
      (by fun_prop : Continuous (fun t : ℝ => 2*Real.pi*t))).const_mul _
  · simp only [ite_eq_right hab]
    exact continuous_const

private theorem sharpDyadicProfile_of_mem {n r J : ℕ} (k : Σ _j : ℕ, GlobalMode)
    (hk : k.1 ∈ sharpDyadicBlocks n r J) :
    sharpDyadicProfile n r k = fun t => spectralCoefficient k.2 *
      GoldbachTwistedMellin.transform ((min n (dyadicBound (r+k.1)):ℕ):ℝ)
        ((min n (dyadicBound (r+k.1+1)):ℕ):ℝ) (2*Real.pi*t) (spectralPoint k.2) := by
  have hab := (mem_filter.mp hk).2
  funext t
  unfold sharpDyadicProfile
  dsimp only
  rw [ite_eq_left hab]

set_option maxHeartbeats 800000 in
private theorem sharpDyadic_modes_bounds :
    ∃ K C : ℝ, 0≤K ∧ 0<C ∧ ∃ X₀ : ℕ, ∀ {n r J P : ℕ}, 0<n →
      r+J≤Nat.log 2 n+1 →
      (∀ j∈ sharpDyadicBlocks n r J,
        X₀≤dyadicBound (r+j) ∧ (P:ℝ)≤(dyadicBound (r+j):ℝ)^(19/100:ℝ)) →
      (∀ k ∈ sharpDyadicModes n r J P,
        0<globalLevel k.2 ∧ 0≤ sharpDyadicCost K r k ∧ ∀ R : ℝ,
        bandEnergy (sharpDyadicProfile n r k) R ≤ (sharpDyadicCost K r k)^2) ∧
      (∑ k ∈ sharpDyadicModes n r J P,sharpDyadicCost K r k) ≤ C*Real.sqrt (n:ℝ) := by
  obtain ⟨K,hK,hOne⟩ := sharpNearOne_band
  obtain ⟨M,hM,hMass⟩ := eventually_nominal_mode_mass_and_tail
  obtain ⟨X₀,hMass⟩ := eventually_atTop.mp hMass
  refine ⟨K,6*K*M+1,hK,by positivity,X₀,?_⟩
  intro n r J P hn hJ hSc
  have hBlock (j : ℕ) (hj : j∈ sharpDyadicBlocks n r J) :
      1≤dyadicBound (r+j) ∧ P≤nominalCutoff.value (dyadicBound (r+j)) ∧
      dyadicBound (r+j)≤ min n (dyadicBound (r+j)) ∧
      min n (dyadicBound (r+j+1))+1≤2*dyadicBound (r+j) := by
    have hGeo := dyadic_positive_geometry n (r+j) (mem_filter.mp hj).2
    have hX : 1≤dyadicBound (r+j) := by omega
    exact ⟨hX,nominalCutoff_le_of_power hX (hSc j hj).2,hGeo.2.1.ge,hGeo.2.2.1⟩
  constructor
  · intro k hk
    obtain ⟨hj,hi⟩ := mem_sigma.mp hk
    obtain ⟨hX,hP,ha,hb⟩ := hBlock k.1 hj
    have hab := (mem_filter.mp hj).2
    refine ⟨globalLevel_pos (mem_nominal_of_cutoff hP hi),?_,?_⟩
    · unfold sharpDyadicCost
      exact mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (modeMass_nonneg _ _)
    · intro R
      rw [sharpDyadicProfile_of_mem k hj]
      exact hOne (X:=dyadicBound (r+k.1)) (P:=P) (a:=min n (dyadicBound (r+k.1)))
        (b:=min n (dyadicBound (r+k.1+1))) hX ha hab hb hP k.2 hi R
  · have hsum (j : ℕ) (hj : j∈ sharpDyadicBlocks n r J) :
        (∑ i ∈ globalModesAtCutoff (dyadicBound (r+j)) P,sharpDyadicCost K r ⟨j,i⟩) ≤
        K*M*Real.sqrt (dyadicBound (r+j):ℝ) := by
      have hMass' := (hMass _ (hSc j hj).1 P (hBlock j hj).2.1).1
      simp only [sharpDyadicCost,←mul_sum]
      exact (mul_le_mul_of_nonneg_left hMass' (mul_nonneg hK (Real.sqrt_nonneg _))).trans_eq (by ring)
    unfold sharpDyadicModes
    rw [sum_sigma]
    calc
      _ ≤ ∑ j ∈ sharpDyadicBlocks n r J,K*M*Real.sqrt (dyadicBound (r+j):ℝ) := sum_le_sum hsum
      _ ≤ ∑ j ∈ range J,K*M*Real.sqrt (dyadicBound (r+j):ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => by positivity)
      _ = (K*M)*(∑ j ∈ range J,Real.sqrt (dyadicBound (r+j):ℝ)) := (mul_sum ..).symm
      _ ≤ (K*M)*(6*Real.sqrt (n:ℝ)) := mul_le_mul_of_nonneg_left (dyadic_sqrt_sum n hn hJ) (by positivity)
      _ ≤ _ := by
        have hh := Real.sqrt_nonneg (n:ℝ)
        nlinarith only [hh]

private noncomputable def sharpDyadicStart (n : ℕ) : ℕ :=
  Nat.log 2 ⌊(n:ℝ)^(49/50:ℝ)⌋₊

private noncomputable def sharpDyadicLength (n : ℕ) : ℕ :=
  Nat.log 2 n+1-sharpDyadicStart n

private theorem sharpDyadic_modes_eventually :
    ∃ K C : ℝ, 0≤K ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
      let r := sharpDyadicStart n
      let J := sharpDyadicLength n
      let S := sharpDyadicModes n r J (coprimeMiddle n)
      (∀ k ∈ S,0<globalLevel k.2 ∧ 0≤ sharpDyadicCost K r k ∧ ∀ R : ℝ,
        bandEnergy (sharpDyadicProfile n r k) R ≤ (sharpDyadicCost K r k)^2) ∧
      (∑ k ∈ S,sharpDyadicCost K r k) ≤ C*Real.sqrt (n:ℝ) := by
  obtain ⟨K,C,hK,hC,X₀,hKC⟩ := sharpDyadic_modes_bounds
  refine ⟨K,C,hK,hC,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<49/50)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually_ge_atTop (2*(X₀:ℝ)),
    sharp_wide_and_cutoff_eventually] with n hn hN hW
  dsimp only
  change 2*(X₀:ℝ) ≤ (n:ℝ)^(49/50:ℝ) at hN
  have hN' : (X₀:ℝ) ≤ (n:ℝ)^(49/50:ℝ)/2 := by linarith only [hN]
  have hD := dyadicDiscard_bounds n hn
  have hstart : sharpDyadicStart n≤Nat.log 2 n := hD.2.2
  have hLen : sharpDyadicStart n+sharpDyadicLength n ≤ Nat.log 2 n+1 := by
    unfold sharpDyadicLength
    omega
  apply hKC (by omega) hLen
  intro j _
  have hX : dyadicDiscard n≤dyadicBound (sharpDyadicStart n+j) :=
    dyadicBound_mono (Nat.le_add_right _ _)
  exact ⟨Nat.cast_le.mp ((hN'.trans hD.1).trans (Nat.cast_le.mpr hX)),hW.2.2 _ hX⟩

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Goldbach GoldbachTwistedMellin GoldbachConductorRegroup GoldbachConductorZeros
  GoldbachSignedPairs GoldbachWeightedMajorResidual GoldbachSpectralGeometry GoldbachLowZeroGapEnergy
open scoped Classical


private def sharpKeepNear (X P r : ℕ) (z : ℂ) : Prop :=
  |z.im|<shortHeight (X:ℝ) (P:ℝ) (r:ℝ) ∧ 1-farGap (X:ℝ)<z.re

private noncomputable def sharpNearModeProfile (a b : ℕ) (i : GlobalMode) (t : ℝ) : ℂ :=
  spectralCoefficient i * GoldbachTwistedMellin.transform a b (2*Real.pi*t) (spectralPoint i)

private theorem sharpNear_modes_reindex {q X P a b : ℕ} [NeZero q] (hqP : q≤P)
    (c : ℕ) (t : ℝ) :
    (∑ i ∈ globalModesAtCutoff X P,liftedRationalWeight q c i*sharpNearModeProfile a b i t) =
      additiveWeight (c:ZMod q) 1*GoldbachTwistedMellin.transform a b (2*Real.pi*t) 1 -
        sharpCorrection X a b (sharpKeepNear X P) q c t := by
  let F (r : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
    ∑ z ∈ shortZerosAtCutoff X P r ψ,
      liftedRationalWeight q c (some ⟨r,ψ,z⟩)*sharpNearModeProfile a b (some ⟨r,ψ,z⟩) t
  have hGlobal :
      (∑ i ∈ globalModesAtCutoff X P,liftedRationalWeight q c i*sharpNearModeProfile a b i t) =
      additiveWeight (c:ZMod q) 1*GoldbachTwistedMellin.transform a b (2*Real.pi*t) 1 +
        ∑ r ∈ Icc 1 P,∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive),F r ψ := by
    rw [globalModesAtCutoff,sum_insertNone,sum_sigma]
    congr 1
    · simp only [liftedRationalWeight,dite_eq_left (NeZero.ne q),globalLevel,one_dvd,ite_true,globalLift,
        rationalWeight_eq_additiveWeight,modeCharacter,sharpNearModeProfile,spectralCoefficient,
        ite_true,spectralPoint,one_mul]
    · apply sum_congr rfl
      intro r _
      have hi : Function.Injective (fun p : Σ _ : DirichletCharacter ℂ r, ℂ => (p.1,p.2)) := by
        rintro ⟨ψ,z⟩ ⟨χ,w⟩ h
        exact Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)
      rw [sum_image hi.injOn, sum_sigma]
  have hSub : q.divisors ⊆ Icc 1 P := by
    intro r hr
    have hd := (Nat.mem_divisors.mp hr).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (NeZero.pos q),
      (Nat.le_of_dvd (NeZero.pos q) hd).trans hqP⟩
  have hDiv :
      (∑ r ∈ Icc 1 P,∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive),F r ψ) =
        ∑ χ : DirichletCharacter ℂ q,F χ.conductor χ.primitiveCharacter := by
    rw [sum_by_conductor q F]
    symm
    apply sum_subset hSub
    intro r _ hr
    have hd : ¬r∣q := fun hd => hr (Nat.mem_divisors.mpr ⟨hd,NeZero.ne q⟩)
    apply sum_eq_zero
    intro ψ _
    unfold F
    apply sum_eq_zero
    intro z _
    have hweight : liftedRationalWeight q c (some ⟨r,ψ,z⟩)=0 := by
      unfold liftedRationalWeight
      rw [dite_eq_left (NeZero.ne q)]
      exact ite_eq_right hd
    rw [hweight,zero_mul]
  rw [hGlobal,hDiv,sub_eq_add_neg]
  congr 1
  rw [sharpCorrection,dite_eq_left (NeZero.ne q), ←sum_neg_distrib]
  apply sum_congr rfl
  intro χ _
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc : χ.primitiveCharacter.conductor = χ.conductor := χ.primitiveCharacter_isPrimitive
  have hZ : shortZerosAtCutoff X P χ.conductor χ.primitiveCharacter =
      (exceptionalZeros χ (heightCut (X:ℝ))).filter (sharpKeepNear X P χ.conductor) := by
    have hh := filtered_exceptionalZeros_eq_primitive χ (sharpKeepNear X P) (heightCut (X:ℝ))
    rw [hc] at hh
    rw [hh]
    ext z
    simp only [shortZerosAtCutoff,dite_eq_left (NeZero.ne χ.conductor),mem_filter,sharpKeepNear]
  unfold F sharpZeroTerm
  rw [hZ,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro z hz
  have hz₀ := ((mem_exceptionalZeros χ (heightCut (X:ℝ)) z).mp (mem_filter.mp hz).1).1
  have hz₁ : 0 < z.re := (show (0:ℝ)<1/2 by norm_num).trans hz₀
  have hh := regularized_primitive_order χ hz₁
  simp only [liftedRationalWeight,dite_eq_left (NeZero.ne q),globalLevel,ite_eq_left χ.conductor_dvd_level,globalLift,
    dite_eq_left χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter,
    rationalWeight_eq_additiveWeight,modeCharacter,sharpNearModeProfile,spectralPoint,spectralCoefficient,
    reduceCtorEq,ite_false,modeOrder,dite_eq_left (NeZero.ne χ.conductor)]
  rw [←hh]
  ring

private theorem sharpFullBlock_eq_near_sub_rest {q X P a b : ℕ} [NeZero q] (hqP : q≤P)
    (c : ℕ) (t : ℝ) :
    sharpFullBlock X a b q c t =
      (∑ i ∈ globalModesAtCutoff X P,liftedRationalWeight q c i*sharpNearModeProfile a b i t) -
        sharpCorrection X a b (fun r z => ¬sharpKeepNear X P r z) q c t := by
  let β := 2*Real.pi*t
  have hSplit (χ : DirichletCharacter ℂ q) :
      fixedZeroTerm χ a b (X:ℝ) β =
        sharpZeroTerm X a b χ (sharpKeepNear X P) t +
          sharpZeroTerm X a b χ (fun r z => ¬sharpKeepNear X P r z) t := by
    symm
    unfold sharpZeroTerm fixedZeroTerm
    simpa only [β] using sum_filter_add_sum_filter_not (exceptionalZeros χ (heightCut (X:ℝ)))
      (sharpKeepNear X P χ.conductor) (fun z => (analyticOrderNatAt (regularizedL χ) z:ℂ)*transform a b β z)
  have hPole :
      (∑ χ : DirichletCharacter ℂ q,additiveWeight (c:ZMod q) χ*(principalFlag χ*transform a b β 1)) =
        additiveWeight (c:ZMod q) 1*transform a b β 1 := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
    · simp [principalFlag]
    · intro χ _ hχ
      simp [principalFlag,hχ]
    · intro hh
      exact (hh (mem_univ _)).elim
  rw [sharpNear_modes_reindex hqP c t]
  simp only [sharpFullBlock,dite_eq_left (NeZero.ne q),sharpFullCharacter,sharpCorrection]
  simp_rw [show 2*Real.pi*t=β from rfl,hSplit,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,hPole]
  ring

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset GoldbachSignedPairs
open scoped Classical


private theorem sharpDyadic_fullBlockSum_eq {n r J P q : ℕ} [NeZero q] (hqP : q≤P)
    (c : ℕ) (t : ℝ) :
    (∑ j ∈ sharpDyadicBlocks n r J,
      sharpFullBlock (dyadicBound (r+j)) (min n (dyadicBound (r+j)))
        (min n (dyadicBound (r+j+1))) q c t) =
      (∑ k ∈ sharpDyadicModes n r J P,liftedRationalWeight q c k.2*sharpDyadicProfile n r k t) -
        ∑ j ∈ sharpDyadicBlocks n r J,
          sharpCorrection (dyadicBound (r+j)) (min n (dyadicBound (r+j)))
            (min n (dyadicBound (r+j+1)))
            (fun d z => ¬sharpKeepNear (dyadicBound (r+j)) P d z) q c t := by
  rw [sharpDyadicModes,sum_sigma,←sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [sharpFullBlock_eq_near_sub_rest hqP c t]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sharpDyadicProfile_of_mem ⟨j,i⟩ hj]
  rfl

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Filter GoldbachSignedPairs GoldbachConductorRegroup
open scoped Classical Topology


private noncomputable def sharpDyadicModel (n q c : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ sharpDyadicModes n (sharpDyadicStart n) (sharpDyadicLength n) (coprimeMiddle n),
    liftedRationalWeight q c k.2*sharpDyadicProfile n (sharpDyadicStart n) k t

private theorem sharpDyadicModel_norm_eventually :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ‖coprimeBandSigned n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n)
          (sharpDyadicModel n)‖ ≤
        C*(n:ℝ)*(coprimeLower n:ℝ)^(-1/8:ℝ) := by
  obtain ⟨K,D,hK,hD,hMass⟩ := sharpDyadic_modes_eventually
  have hS : 0≤reciprocalSeries := by
    unfold reciprocalSeries
    exact tsum_nonneg (fun _ => by positivity)
  refine ⟨72^2*reciprocalSeries*D^2+1,by positivity,?_⟩
  filter_upwards [hMass,coprimeNarrow_scales_eventually] with n hMass hSc
  let A := coprimeLower n
  let P := coprimeMiddle n
  let W := coprimeNarrowHeight n
  let r := sharpDyadicStart n
  let S := sharpDyadicModes n r (sharpDyadicLength n) P
  let d := sharpDyadicCost K r
  have hMass' : (∑ k ∈ S,d k)≤D*Real.sqrt (n:ℝ) := hMass.2
  have hW : 0≤W := hSc.2.2.2.1
  have hA : 0<A := zero_lt_one.trans_le hSc.1
  have hNd : 0≤∑ k ∈ S,d k := sum_nonneg (fun k hk => (hMass.1 k hk).2.1)
  have hSq := pow_le_pow_left₀ hNd hMass' 2
  have hN : (Real.sqrt (n:ℝ))^2=n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hT : 0≤(A:ℝ)^(-1/8:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change ‖coprimeBandSigned n A P W (sharpDyadicModel n)‖≤ _
  calc
    _ ≤ (72^2*reciprocalSeries*(A:ℝ)^(-1/8:ℝ))*(∑ k ∈ S,d k)^2 :=
      sharpBand_model_norm n A P W S Sigma.snd (sharpDyadicProfile n r) d hA hW
        (fun k hk => (hMass.1 k hk).1) (continuous_sharpDyadicProfile n r)
        (fun k hk => (hMass.1 k hk).2.1) (fun k hk R _ => (hMass.1 k hk).2.2 R)
    _ ≤ (72^2*reciprocalSeries*(A:ℝ)^(-1/8:ℝ))*(D*Real.sqrt (n:ℝ))^2 :=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = (72^2*reciprocalSeries*D^2)*(n:ℝ)*(A:ℝ)^(-1/8:ℝ) := by
      rw [mul_pow,hN]
      ring
    _ ≤ _ := by
      change _ ≤ (72^2*reciprocalSeries*D^2+1)*(n:ℝ)*(A:ℝ)^(-1/8:ℝ)
      gcongr
      linarith

private theorem sharpDyadicModel_signed_eventually :
    ∀ δ : ℝ,0<δ → ∀ᶠ n : ℕ in atTop, Even n →
      -(δ*(n:ℝ)) ≤
        (coprimeBandSigned n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n)
          (sharpDyadicModel n)).re :=
  coprimeBandSigned_model_eventually sharpDyadicModel sharpDyadicModel_norm_eventually

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset MeasureTheory
open scoped Interval

private theorem finite_norm_sq_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i∈S,f i‖^2 ≤ (S.card:ℝ)*(∑ i∈S,‖f i‖^2) := by
  have hs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans hs

private theorem coprimeBandEnergy_sum_le {ι : Type*} (S : Finset ι) {n A B : ℕ} {W : ℝ}
    (hW : 0≤W) (F : ι → ℕ → ℕ → ℝ → ℂ) (hF : ∀ i∈S,∀ q a,Continuous (F i q a)) :
    coprimeBandEnergy n A B W (fun q a t => ∑ i∈S,F i q a t) ≤
      (S.card:ℝ)*(∑ i∈S,coprimeBandEnergy n A B W (F i)) := by
  let Q := (Ioc A B).filter (fun q => q.Coprime n)
  let r (q : ℕ) := radius n q W
  let U (i : ι) (q a : ℕ) := ∫ t in -(r q)..r q,‖F i q a t‖^2
  have hf (q a : ℕ) :
      (∫ t in -(r q)..r q,‖∑ i∈S,F i q a t‖^2) ≤ (S.card:ℝ)*(∑ i∈S,U i q a) := by
    have hR : 0≤r q := by unfold r radius; positivity
    have hr := neg_le_self hR
    have hc : Continuous (fun t : ℝ => ∑ i∈S,F i q a t) :=
      continuous_finsetSum S (fun i hi => hF i hi q a)
    have hs : Continuous (fun t : ℝ => (S.card:ℝ)*(∑ i∈S,‖F i q a t‖^2)) :=
      (continuous_finsetSum S (fun i hi => (hF i hi q a).norm.pow 2)).const_mul _
    calc
      _ ≤ ∫ t in -(r q)..r q,(S.card:ℝ)*(∑ i∈S,‖F i q a t‖^2) :=
        intervalIntegral.integral_mono_on hr (hc.norm.pow 2 |>.intervalIntegrable ..)
          (hs.intervalIntegrable ..) (fun t _ => finite_norm_sq_sum_le S (fun i => F i q a t))
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        have hh := intervalIntegral.integral_finsetSum (μ:=volume) (s:=S)
          (f:=fun i (t : ℝ) => ‖F i q a t‖^2) (a:=-(r q)) (b:=r q)
          (fun i hi => ((hF i hi q a).norm.pow 2).intervalIntegrable ..)
        rw [hh]
  let N := GoldbachBDH.num
  change (∑ q∈Q,∑ a∈N q,∫ t in -(r q)..r q,‖∑ i∈S,F i q a t‖^2) ≤
    (S.card:ℝ)*(∑ i∈S,∑ q∈Q,∑ a∈N q,U i q a)
  calc
    _ ≤ ∑ q∈Q,∑ a∈N q,(S.card:ℝ)*(∑ i∈S,U i q a) := sum_le_sum (fun q _ => sum_le_sum (fun a _ => hf q a))
    _ = ∑ q∈Q,∑ i∈S,∑ a∈N q,(S.card:ℝ)*U i q a := by
      simp only [mul_sum]
      exact sum_congr rfl (fun q _ => Finset.sum_comm)
    _ = _ := by
      simp only [mul_sum]
      exact Finset.sum_comm

private theorem coprimeBandEnergy_three_le {n A B : ℕ} {W : ℝ} (hW : 0≤W)
    (F G H : ℕ → ℕ → ℝ → ℂ) (hF : ∀ q a,Continuous (F q a))
    (hG : ∀ q a,Continuous (G q a)) (hH : ∀ q a,Continuous (H q a)) :
    coprimeBandEnergy n A B W (fun q a t => F q a t+G q a t+H q a t) ≤
      3*(coprimeBandEnergy n A B W F+coprimeBandEnergy n A B W G+coprimeBandEnergy n A B W H) := by
  let U : Fin 3 → ℕ → ℕ → ℝ → ℂ := ![F,G,H]
  have hU (i : Fin 3) (_ : i∈(univ:Finset (Fin 3))) (q a : ℕ) : Continuous (U i q a) := by
    fin_cases i
    exacts [hF q a,hG q a,hH q a]
  have hh := coprimeBandEnergy_sum_le (univ:Finset (Fin 3)) (n:=n) (A:=A) (B:=B) hW U hU
  have h0 : U 0=F := rfl
  have h1 : U 1=G := rfl
  have h2 : U 2=H := rfl
  simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat,Fin.sum_univ_three,h0,h1,h2] using hh

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Filter MeasureTheory GoldbachConductorRegroup GoldbachTwistedMellin
  GoldbachSpectralGeometry GoldbachLowZeroGapEnergy
open scoped Classical Topology

private def sharpLowReRest (X P r : ℕ) (z : ℂ) : Prop :=
  z.re≤(4/5:ℝ) ∧ ¬sharpKeepNear X P r z ∧ ¬sharpLowFar X P r z

private theorem sharpCorrection_partition (X P a b q c : ℕ) (t : ℝ) :
    sharpCorrection X a b (fun r z => ¬sharpKeepNear X P r z) q c t =
      sharpCorrection X a b (sharpLowReRest X P) q c t+
      sharpCorrection X a b (sharpLowFar X P) q c t+
      sharpCorrection X a b (sharpHighHeight X P) q c t := by
  by_cases hq : q = 0
  · simp [sharpCorrection,hq]
  · let _ : NeZero q := ⟨hq⟩
    simp only [sharpCorrection,dite_eq_left hq,←sum_add_distrib,←mul_add]
    apply sum_congr rfl
    intro χ _
    congr 1
    simp only [sharpZeroTerm,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    let H := shortHeight (X:ℝ) (P:ℝ) (χ.conductor:ℝ)
    let L := 1-farGap (X:ℝ)
    by_cases hh : |z.im|<H
    · by_cases hr : L<z.re
      · simp [sharpKeepNear,sharpLowReRest,sharpLowFar,sharpHighHeight,H,L,hh,hr,not_le_of_gt hh]
      · have hp := le_of_not_gt hr
        simp [sharpKeepNear,sharpLowReRest,sharpLowFar,sharpHighHeight,H,L,hh,hr,hp,not_le_of_gt hh]
    · have hx := le_of_not_gt hh
      by_cases hr : z.re≤(4/5:ℝ)
      · simp [sharpKeepNear,sharpLowReRest,sharpLowFar,sharpHighHeight,H,L,hh,hx,hr,not_lt_of_ge hr]
      · have hp := lt_of_not_ge hr
        simp [sharpKeepNear,sharpLowReRest,sharpLowFar,sharpHighHeight,H,L,hh,hx,hr,hp]

private theorem regroup_log_multiplier {P X : ℕ} (hP : 1≤P) (hPX : P≤X) :
    4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P ≤ 12*(1+Real.log (X:ℝ))^2 := by
  let x : ℝ := X
  let U := 1+Real.log x
  have hx : 1≤x := Nat.cast_le.mpr (hP.trans hPX)
  have hxp := zero_lt_one.trans_le hx
  have hU : 1≤U := by dsimp [U]; linarith only [Real.log_nonneg hx]
  have hp : 0<(P:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hP)
  have hpp : (P:ℝ)≤x := Nat.cast_le.mpr hPX
  have hL : Real.log ((P+2:ℕ):ℝ)≤3*U := by
    have h := Real.log_le_log (by positivity : 0<((P+2:ℕ):ℝ))
      (show ((P+2:ℕ):ℝ)≤3*x by push_cast; linarith only [hpp,hx])
    rw [Real.log_mul (by norm_num) hxp.ne'] at h
    have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
    dsimp [U]
    linarith only [h,h3,Real.log_nonneg hx]
  have hLog₀ : 0≤Real.log ((P+2:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤P+2))
  have hRec : reciprocalSum P≤U :=
    (reciprocalSum_le P).trans (add_le_add_right (Real.log_le_log hp hpp) _)
  have hRec₀ : 0≤reciprocalSum P := sum_nonneg (fun _ _ => by positivity)
  calc
    _ ≤ 4*(3*U)*U := by gcongr
    _ = _ := by unfold U x; ring

private theorem sharpCorrection_log_error :
    ∃ C : ℝ,0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (n A P a b : ℕ) {W : ℝ},
      1≤A → 1≤P → (P:ℝ)≤(X:ℝ)^(19/100:ℝ) → X≤a → a<b →
      b+1≤2*X → b≤n → 0<W → W≤(P:ℝ) →
      coprimeBandEnergy n A P W (sharpCorrection X a b (fun r z => ¬sharpKeepNear X P r z)) ≤
        C*(X:ℝ)/(1+Real.log (X:ℝ))^12 := by
  obtain ⟨A0,hA0,hLow⟩ := sharpLowRe_primitive
  obtain ⟨B0,hB0,hFar⟩ := sharpLowFar_band_eventually
  obtain ⟨C0,hC0,hHigh⟩ := sharpHigh_primitive
  obtain ⟨D,hD,hD'⟩ := log_power_le_small_power 19 (δ:=1/50) (by norm_num)
  obtain ⟨E,hE,hE'⟩ := log_power_le_small_power 30 (δ:=39/1000) (by norm_num)
  let K := 12*2^5*A0*D+12*B0+12*2^16*C0*E
  refine ⟨3*K,by dsimp [K]; positivity,?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (2:ℕ), (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 100,
    hFar] with X hX hXlog hFar n A P a b W hA hP hPscale ha hab hb hbn hW hWP
  let x : ℝ := X
  let U := 1+Real.log x
  let L := logScale x
  have hx : 1≤x := Nat.cast_le.mpr (by omega : 1≤X)
  have hxp := zero_lt_one.trans_le hx
  have hU : 1≤U := by dsimp [U]; linarith only [Real.log_nonneg hx]
  have hUp := zero_lt_one.trans_le hU
  have hL : L≤2*U := by
    unfold L U logScale
    rw [Real.log_mul (by norm_num) hxp.ne']
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith only [h2,Real.log_nonneg hx]
  have hLP : 0≤L := zero_le_one.trans (logScale_one hx)
  have hP' : P≤X := Nat.cast_le.mp (hPscale.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
      (show (19/100:ℝ)≤1 by norm_num)))
  have hP'' : (P:ℝ)≤4*x^(41/200:ℝ) := hPscale.trans
    ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (19/100:ℝ)≤41/200)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  let low := sharpCorrection X a b (sharpLowReRest X P)
  let far := sharpCorrection X a b (sharpLowFar X P)
  let high := sharpCorrection X a b (sharpHighHeight X P)
  let M := 4*Real.log ((P+2:ℕ):ℝ)*reciprocalSum P
  have hM : 0≤M := by
    have hL : 0≤Real.log ((P+2:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤P+2))
    have hR : 0≤reciprocalSum P := sum_nonneg (fun _ _ => by positivity)
    dsimp [M]; positivity
  have hM' : M≤12*U^2 := regroup_log_multiplier hP hP'
  have hn : 0<n := by omega
  have ha₀ : 0<a := by omega
  have hEpr := sharpCorrection_primitives (X:=X) hn hA hP hW ha₀ hab
  have lo := hLow n X a b P (by omega) ha hab hb hbn hP hPscale hW.le hWP (sharpLowReRest X P)
    (fun _ _ h => h.1)
  have hi := hHigh n X a b P hX hXlog ha hab hb hbn hP hPscale hW.le hWP
  have fa := hFar P hP' hP'' ha hab hb (fun r => radius n r W)
  have convertPow (k : ℕ) {α d A : ℝ} (hA : 0≤A) (h : U^(k+12)≤A*x^d) (he : α+d=1) :
      U^k*x^α ≤ A*x/U^12 := by
    apply (le_div_iff₀ (pow_pos hUp _)).mpr
    calc
      _ = (U^(k+12))*x^α := by rw [pow_add]; ring
      _ ≤ (A*x^d)*x^α := mul_le_mul_of_nonneg_right h (by positivity)
      _ = A*x := by rw [mul_assoc,mul_comm (x^d),←Real.rpow_add hxp,he,Real.rpow_one]
  have bLow : coprimeBandEnergy n A P W low ≤ (12*2^5*A0*D)*x/U^12 := by
    refine ((hEpr _).trans (mul_le_mul_of_nonneg_left lo hM)).trans ?_
    change M*(A0*L^5*x^(49/50:ℝ)) ≤ _
    calc
      _ ≤ (12*U^2)*(A0*(2*U)^5*x^(49/50:ℝ)) := by gcongr
      _ = (12*2^5*A0)*(U^7*x^(49/50:ℝ)) := by ring
      _ ≤ (12*2^5*A0)*(D*x/U^12) := mul_le_mul_of_nonneg_left
        (convertPow 7 hD.le (hD' x hx) (by norm_num)) (by positivity)
      _ = _ := by ring
  have bHigh : coprimeBandEnergy n A P W high ≤ (12*2^16*C0*E)*x/U^12 := by
    refine ((hEpr _).trans (mul_le_mul_of_nonneg_left hi hM)).trans ?_
    change M*(C0*L^16*x^(961/1000:ℝ)) ≤ _
    calc
      _ ≤ (12*U^2)*(C0*(2*U)^16*x^(961/1000:ℝ)) := by gcongr
      _ = (12*2^16*C0)*(U^18*x^(961/1000:ℝ)) := by ring
      _ ≤ (12*2^16*C0)*(E*x/U^12) := mul_le_mul_of_nonneg_left
        (convertPow 18 hE.le (hE' x hx) (by norm_num)) (by positivity)
      _ = _ := by ring
  have bFar : coprimeBandEnergy n A P W far ≤ (12*B0)*x/U^12 := by
    refine ((hEpr _).trans (mul_le_mul_of_nonneg_left fa hM)).trans ?_
    change M*(B0*x/U^21) ≤ _
    calc
      _ ≤ (12*U^2)*(B0*x/U^21) := mul_le_mul_of_nonneg_right hM' (by positivity)
      _ = (12*B0)*x/U^19 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hU (by decide))
  have hp : sharpCorrection X a b (fun r z => ¬sharpKeepNear X P r z) =
      fun q c t => low q c t+far q c t+high q c t := by
    funext q c t
    exact sharpCorrection_partition X P a b q c t
  rw [hp]
  refine (coprimeBandEnergy_three_le hW.le low far high
    (continuous_sharpCorrection ha₀ hab X _) (continuous_sharpCorrection ha₀ hab X _)
    (continuous_sharpCorrection ha₀ hab X _)).trans ?_
  calc
    _ ≤ 3*((12*2^5*A0*D)*x/U^12+(12*B0)*x/U^12+(12*2^16*C0*E)*x/U^12) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add bLow bFar) bHigh) (by norm_num)
    _ = _ := by unfold K U x; ring

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Filter GoldbachMajorArc GoldbachBDH GoldbachTwistedMellin GoldbachSpectralGeometry
open scoped Classical Topology

private theorem continuous_sharpFullBlock {a b : ℕ} (ha : 0<a) (hab : a<b)
    (X q c : ℕ) : Continuous (sharpFullBlock X a b q c) := by
  by_cases hq : q=0
  · subst q
    change Continuous (fun _ : ℝ => (0:ℂ))
    exact continuous_const
  · let _ : NeZero q := ⟨hq⟩
    have he :
        sharpFullBlock X a b q c = fun t : ℝ => ∑ χ : DirichletCharacter ℂ q,
          additiveWeight (c:ZMod q) χ*sharpFullCharacter X a b χ t := by
      funext t
      simp only [sharpFullBlock,dite_eq_left hq]
    rw [he]
    apply continuous_finsetSum
    intro χ _
    apply Continuous.const_mul
    have he' :
        sharpFullCharacter X a b χ = fun t : ℝ =>
          Goldbach.principalFlag χ * GoldbachTwistedMellin.transform a b (2*Real.pi*t) 1 -
          sharpZeroTerm X a b χ (fun _ _ => True) t := by
      funext t
      simp only [sharpFullCharacter,sharpZeroTerm,fixedZeroTerm,filter_true]
    rw [he']
    have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
    have hbR : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b from hab)
    exact (((continuous_sharpTransform haR hbR 1).comp
      (by fun_prop : Continuous (fun t : ℝ => 2*Real.pi*t))).const_mul _).sub
      (continuous_sharpZeroTerm ha hab X χ _)

private theorem continuous_sharpPrimeBlock (a b q c : ℕ) : Continuous (sharpPrimeBlock a b q c) := by
  unfold sharpPrimeBlock GoldbachMajorArc.phase
  fun_prop

private noncomputable def sharpDyadicExplicit (n q c : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ sharpDyadicBlocks n (sharpDyadicStart n) (sharpDyadicLength n),
    let X := dyadicBound (sharpDyadicStart n+j)
    let a := min n X
    let b := min n (dyadicBound (sharpDyadicStart n+j+1))
    sharpPrimeBlock a b q c t-sharpFullBlock X a b q c t

private theorem continuous_sharpDyadicExplicit (n q c : ℕ) : Continuous (sharpDyadicExplicit n q c) := by
  apply continuous_finsetSum
  intro j hj
  obtain ⟨_,hab⟩ := mem_filter.mp hj
  have hG := dyadic_positive_geometry n _ hab
  have ha : 0 < min n (dyadicBound (sharpDyadicStart n+j)) := by rw [hG.2.1]; omega
  exact (continuous_sharpPrimeBlock ..).sub (continuous_sharpFullBlock ha hab ..)

private theorem sharpDyadic_card {n : ℕ} (hn : 2≤n) :
    ((sharpDyadicBlocks n (sharpDyadicStart n) (sharpDyadicLength n)).card:ℝ)≤
      5*(1+Real.log (n:ℝ)) := by
  let r := sharpDyadicStart n
  let J := sharpDyadicLength n
  have hB : (sharpDyadicBlocks n r J).card≤J := by
    simpa only [sharpDyadicBlocks,card_range] using
      (Finset.card_filter_le (s:=range J)
        (p:=fun j => min n (dyadicBound (r+j)) < min n (dyadicBound (r+j+1))))
  have hM : J≤Nat.log 2 (n+2)+1 := by
    exact (Nat.sub_le ..).trans (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
  have hX : ((sharpDyadicBlocks n r J).card:ℝ) ≤ (Nat.log 2 (n+2):ℝ)+1 := by exact_mod_cast hB.trans hM
  have he := coprime_binaryLog_le n hn
  have hp : (1:ℝ)≤n := Nat.cast_le.mpr (by omega : 1≤n)
  linarith only [hX,he,Real.log_nonneg hp]

private theorem sharpDyadicExplicit_energy :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop,
      coprimeBandEnergy n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n)
        (sharpDyadicExplicit n) ≤ C*(n:ℝ)/(1+Real.log (n:ℝ))^3 := by
  obtain ⟨A,hA,hError⟩ := sharpBlock_explicit_error
  obtain ⟨D,hD,hLog⟩ := log_power_le_small_power 1 (δ:=1/100) (by norm_num)
  let E := 5*A*D
  have hE : 0<E := by unfold E; positivity
  refine ⟨32*E^2,by positivity,?_⟩
  apply coprimeBandEnvelope_eventually hE.le sharpDyadicExplicit continuous_sharpDyadicExplicit
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hPow := ((tendsto_rpow_atTop (show (0:ℝ)<33/40 by norm_num)).comp hNat).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop (2:ℕ),sharp_wide_and_cutoff_eventually,hPow] with n hn hSc hPow q hq c _ t ht
  let x : ℝ := n
  let P := coprimeMiddle n
  let W := coprimeNarrowHeight n
  let R := radius n q W
  have hx : 1≤x := Nat.cast_le.mpr (by omega : 1≤n)
  have hxp := zero_lt_one.trans_le hx
  obtain ⟨hqlo,hqP⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  have hq₀ : 0<q := by omega
  let _ : NeZero q := ⟨hq₀.ne'⟩
  have hq1 : (1:ℝ)≤q := Nat.cast_le.mpr (by omega : 1≤q)
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq₀
  have hPn : P≤n := by
    have hF : (P:ℝ)≤x^(11/60:ℝ) := Nat.floor_le (by positivity)
    have hPow : x^(11/60:ℝ)≤x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (show (11/60:ℝ)≤1 by norm_num)
    exact Nat.cast_le.mp (hF.trans hPow)
  have hW : 0≤W := by unfold W coprimeNarrowHeight; positivity
  have hR : R*x≤W := by
    unfold R radius
    change W/((q:ℝ)*x)*x≤W
    calc
      _ = W/(q:ℝ) := by field_simp
      _ ≤ _ := div_le_self hW hq1
  have hγ : |2*Real.pi*t| *x≤8*x^(7/40:ℝ) := by
    have ht' : |t|≤R := abs_le.mpr ht
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    calc
      _ = (2*Real.pi)*(|t| *x) := by ring
      _ ≤ 8*W := mul_le_mul (by linarith only [Real.pi_lt_four])
        ((mul_le_mul_of_nonneg_right ht' hxp.le).trans hR) (mul_nonneg (abs_nonneg t) hxp.le) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSc.2.1 (by norm_num)
  have hB : |2*Real.pi*t|≤1 := by
    have hX : 8*x^(7/40:ℝ)≤x := calc
      _ ≤ x^(33/40:ℝ)*x^(7/40:ℝ) :=
        mul_le_mul_of_nonneg_right hPow (by positivity)
      _ = _ := by rw [←Real.rpow_add hxp]; norm_num
    exact (mul_le_mul_iff_left₀ hxp).mp (by
      simpa only [mul_comm,one_mul,mul_one] using hγ.trans hX)
  let S := sharpDyadicBlocks n (sharpDyadicStart n) (sharpDyadicLength n)
  have hPoint (j : ℕ) (hj : j∈S) :
      let X := dyadicBound (sharpDyadicStart n+j)
      let a := min n X
      let b := min n (dyadicBound (sharpDyadicStart n+j+1))
      ‖sharpPrimeBlock a b q c t-sharpFullBlock X a b q c t‖ ≤ A*(q:ℝ)*x^(61/100:ℝ) := by
    intro X a b
    obtain ⟨_,hab⟩ := mem_filter.mp hj
    obtain ⟨hX,ha,hb,hXn⟩ := dyadic_positive_geometry n (sharpDyadicStart n+j) hab
    have hxnn : (X:ℝ)≤x := Nat.cast_le.mpr hXn.le
    have hAmp := (mul_le_mul_of_nonneg_left hxnn (abs_nonneg (2*Real.pi*t))).trans hγ
    exact hError n X a b q c (by omega) (by omega) hab hb (min_le_left _ _) (hqP.trans hPn) t hB hAmp
  dsimp only [sharpDyadicExplicit]
  refine (norm_sum_le ..).trans ((sum_le_sum hPoint).trans ?_)
  have hPC : 0≤A*(q:ℝ)*x^(61/100:ℝ) := by positivity
  calc
    _ = (S.card:ℝ)*(A*(q:ℝ)*x^(61/100:ℝ)) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (5*(1+Real.log x))*(A*(q:ℝ)*x^(61/100:ℝ)) :=
      mul_le_mul_of_nonneg_right (sharpDyadic_card hn) hPC
    _ ≤ (5*(D*x^(1/100:ℝ)))*(A*(q:ℝ)*x^(61/100:ℝ)) := by
      have hL : 1+Real.log x≤D*x^(1/100:ℝ) := by simpa only [pow_one] using hLog x hx
      gcongr
    _ = _ := by
      have hX : x^(1/100:ℝ)*x^(61/100:ℝ)=x^(31/50:ℝ) := by rw [←Real.rpow_add hxp]; norm_num
      rw [←hX]
      unfold E
      ring

end GoldbachCoprimeNarrow


namespace GoldbachCoprimeNarrow

open Finset Filter GoldbachMajorArc GoldbachTwistedMellin GoldbachSpectralGeometry GoldbachSignedPairs
open scoped Classical Topology

private noncomputable def sharpDyadicTail (n q c : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ sharpDyadicBlocks n (sharpDyadicStart n) (sharpDyadicLength n),
    let X := dyadicBound (sharpDyadicStart n+j)
    let a := min n X
    let b := min n (dyadicBound (sharpDyadicStart n+j+1))
    (-sharpCorrection X a b (fun r z => ¬sharpKeepNear X (coprimeMiddle n) r z) q c t)

private theorem continuous_sharpDyadicTail (n q c : ℕ) : Continuous (sharpDyadicTail n q c) := by
  apply continuous_finsetSum
  intro j hj
  obtain ⟨_,hab⟩ := mem_filter.mp hj
  have hG := dyadic_positive_geometry n _ hab
  have ha : 0 < min n (dyadicBound (sharpDyadicStart n+j)) := by rw [hG.2.1]; omega
  exact (continuous_sharpCorrection ha hab _ _ q c).neg

private theorem coprimeBandEnergy_neg {n A B : ℕ} {W : ℝ} (F : ℕ → ℕ → ℝ → ℂ) :
    coprimeBandEnergy n A B W (fun q a t => -F q a t)=coprimeBandEnergy n A B W F := by
  simp only [coprimeBandEnergy,norm_neg]

private theorem sharpDyadicTail_energy :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop,
      coprimeBandEnergy n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n)
        (sharpDyadicTail n) ≤ C*(n:ℝ)/(1+Real.log (n:ℝ))^3 := by
  obtain ⟨C,hC,hCorrection⟩ := sharpCorrection_log_error
  obtain ⟨X0,hX0⟩ := eventually_atTop.mp hCorrection
  let K := C*2^12
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨25*K,by positivity,?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLarge := ((tendsto_rpow_atTop (show (0:ℝ)<49/50 by norm_num)).comp hNat).eventually_ge_atTop
    (2*(X0:ℝ))
  have hLarge' := ((tendsto_rpow_atTop (show (0:ℝ)<12/25 by norm_num)).comp hNat).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (2:ℕ),coprimeNarrow_scales_eventually,
    sharp_wide_and_cutoff_eventually,hLarge,hLarge'] with n hn hSc hW hLarge hLarge'
  let x : ℝ := n
  let L : ℝ := 1+Real.log x
  let W := coprimeNarrowHeight n
  let P := coprimeMiddle n
  let A := coprimeLower n
  let r := sharpDyadicStart n
  let J := sharpDyadicLength n
  let S := sharpDyadicBlocks n r J
  let F (j q c : ℕ) (t : ℝ) : ℂ :=
    let X := dyadicBound (r+j)
    let a := min n X
    let b := min n (dyadicBound (r+j+1))
    (-sharpCorrection X a b (fun d z => ¬sharpKeepNear X P d z) q c t)
  have hx : 1≤x := Nat.cast_le.mpr (by omega : 1≤n)
  have hxp := zero_lt_one.trans_le hx
  have hL : 1≤L := by dsimp [L]; linarith only [Real.log_nonneg hx]
  have hLp := zero_lt_one.trans_le hL
  have hA : 1≤A := hSc.1
  have hWP : W≤(P:ℝ) := hW.1
  have hP : 1≤P := Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0:ℝ)≤11/60))
  have hW₀ : 0<W := by
    unfold W coprimeNarrowHeight
    have ha : 0<(coprimeLower n:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hA)
    positivity
  have hFC (j : ℕ) (hj : j∈S) (q c : ℕ) : Continuous (F j q c) := by
    obtain ⟨_,hab⟩ := mem_filter.mp hj
    have hg := dyadic_positive_geometry n _ hab
    have ha : 0 < min n (dyadicBound (r+j)) := by rw [hg.2.1]; omega
    exact (continuous_sharpCorrection ha hab ..).neg
  have hPer (j : ℕ) (hj : j∈S) :
      coprimeBandEnergy n A P W (F j) ≤ K*x/L^12 := by
    let X := dyadicBound (r+j)
    let a := min n X
    let b := min n (dyadicBound (r+j+1))
    let U := 1+Real.log (X:ℝ)
    obtain ⟨_,hab⟩ := mem_filter.mp hj
    obtain ⟨hX,ha,hb,hXn⟩ := dyadic_positive_geometry n (r+j) hab
    have hXX : dyadicDiscard n≤X := by
      change dyadicBound (sharpDyadicStart n)≤dyadicBound (sharpDyadicStart n+j)
      exact dyadicBound_mono (Nat.le_add_right ..)
    have hPower : x^(49/50:ℝ)/2≤X := (dyadicDiscard_bounds n hn).1.trans (Nat.cast_le.mpr hXX)
    have hXmin : X0≤X := by
      have hh : 2*(X0:ℝ)≤x^(49/50:ℝ) := hLarge
      have hh' : (X0:ℝ)≤(X:ℝ) := by linarith only [hh,hPower]
      exact Nat.cast_le.mp hh'
    have hXsqrt : x^(1/2:ℝ)≤X := by
      have hh : x^(1/2:ℝ)*x^(12/25:ℝ)=x^(49/50:ℝ) := by rw [←Real.rpow_add hxp]; norm_num
      have haux := mul_le_mul_of_nonneg_left (show (2:ℝ)≤x^(12/25:ℝ) from hLarge') (by positivity : 0≤x^(1/2:ℝ))
      rw [hh] at haux
      linarith only [haux,hPower]
    have hU : L/2≤U := by
      have hlogX := Real.log_le_log (Real.rpow_pos_of_pos hxp _) hXsqrt
      rw [Real.log_rpow hxp] at hlogX
      dsimp [L,U]
      linarith only [hlogX]
    have hUL : 0<U := (half_pos hLp).trans_le hU
    have hXreal : (X:ℝ)≤x := Nat.cast_le.mpr hXn.le
    have hE := hX0 X hXmin n A P a b hA hP (hW.2.2 X hXX) (show X≤a from ha.ge) hab hb
      (min_le_left _ _) hW₀ hWP
    change coprimeBandEnergy n A P W
      (fun q c t => -sharpCorrection X a b (fun d z => ¬sharpKeepNear X P d z) q c t) ≤ _
    rw [coprimeBandEnergy_neg]
    refine hE.trans ?_
    change C*(X:ℝ)/U^12≤K*x/L^12
    calc
      _ ≤ C*x/U^12 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hXreal hC.le) (by positivity)
      _ ≤ C*x/(L/2)^12 := div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos hLp) _)
        (pow_le_pow_left₀ (half_pos hLp).le hU _)
      _ = _ := by unfold K; rw [div_pow]; field_simp
  change coprimeBandEnergy n A P W (fun q c t => ∑ j∈S,F j q c t) ≤ _
  refine (coprimeBandEnergy_sum_le S hW₀.le F hFC).trans ?_
  have hE₀ : 0≤K*x/L^12 := by positivity
  have hCard : (S.card:ℝ)≤5*L := sharpDyadic_card hn
  have hS₀ : 0≤(S.card:ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (S.card:ℝ)*(∑ _j∈S,K*x/L^12) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hPer) hS₀
    _ = (S.card:ℝ)^2*(K*x/L^12) := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ (5*L)^2*(K*x/L^12) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS₀ hCard _) hE₀
    _ = (25*K)*x/L^10 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hL (by decide))

end GoldbachCoprimeNarrow

namespace GoldbachCoprimeNarrow

open Finset Filter GoldbachMajorArc GoldbachBDH GoldbachTwistedMellin GoldbachSpectralGeometry
open scoped Classical Topology

private theorem primeBlockDyadic_eq {n : ℕ} (hn : 2≤n) (q c : ℕ) (t : ℝ) :
    shiftedPrimeSum n q c t = shiftedPrimeSum (min n (dyadicDiscard n)) q c t +
      ∑ j ∈ sharpDyadicBlocks n (sharpDyadicStart n) (sharpDyadicLength n),
        sharpPrimeBlock (min n (dyadicBound (sharpDyadicStart n+j)))
          (min n (dyadicBound (sharpDyadicStart n+j+1))) q c t := by
  let r := sharpDyadicStart n
  let J := sharpDyadicLength n
  let d := min n (dyadicDiscard n)
  let f (k : ℕ) := (primeWeight k:ℂ)*GoldbachMajorArc.phase ((k:ℝ)*(t+(c:ℝ)/q))
  have hD : d≤n := min_le_left _ _
  have hB : r≤Nat.log 2 n+1 := ((dyadicDiscard_bounds n hn).2.2).trans (Nat.le_add_right ..)
  have hSplit : range (n+1) = range (d+1) ∪ Ioc d n := by
    ext k
    simp only [mem_range,mem_union,mem_Ioc]
    omega
  have hDisjoint : Disjoint (range (d+1)) (Ioc d n) := Finset.disjoint_left.mpr (by
    intro k hk hk'
    have h := mem_range.mp hk
    have h' := (mem_Ioc.mp hk').1
    omega)
  have hTail := dyadic_all_after f n r hB
  change (∑ k∈Ioc d n,f k) =
    ∑ j ∈ range J, sharpPrimeBlock (min n (dyadicBound (r+j))) (min n (dyadicBound (r+j+1))) q c t at hTail
  change (∑ k∈range (n+1),f k) = (∑ k∈range (d+1),f k)+_
  rw [hSplit,Finset.sum_union hDisjoint,hTail]
  congr 1
  rw [sharpDyadicBlocks,Finset.sum_filter]
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · rfl
  · have h' : ¬ min n (dyadicBound (r+j)) < min n (dyadicBound (r+j+1)) := h
    rw [sharpPrimeBlock,Finset.Ioc_eq_empty h',sum_empty]

private theorem sharpDyadic_error_eq {n q : ℕ} [NeZero q] (hn : 2≤n) (hq : q≤coprimeMiddle n)
    (c : ℕ) (t : ℝ) :
    shiftedPrimeSum n q c t-sharpDyadicModel n q c t =
      shiftedPrimeSum (min n (dyadicDiscard n)) q c t+
        sharpDyadicExplicit n q c t+sharpDyadicTail n q c t := by
  have hF := sharpDyadic_fullBlockSum_eq (n:=n) (r:=sharpDyadicStart n)
    (J:=sharpDyadicLength n) hq c t
  change _ = sharpDyadicModel n q c t - _ at hF
  rw [primeBlockDyadic_eq hn q c t]
  unfold sharpDyadicExplicit sharpDyadicTail
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,hF]
  ring

private theorem sharpDyadicModel_energy_eventually :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,
      coprimeBandEnergy n (coprimeLower n) (coprimeMiddle n) (coprimeNarrowHeight n)
        (fun q c t => shiftedPrimeSum n q c t-sharpDyadicModel n q c t) ≤
        C*(n:ℝ)/(1+Real.log (n:ℝ))^3 := by
  obtain ⟨C,hC,hExplicit⟩ := sharpDyadicExplicit_energy
  obtain ⟨D,hD,hTail⟩ := sharpDyadicTail_energy
  let K := 3*(48+C+D)
  have hK : 0≤K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),coprimeNarrow_scales_eventually,
    coprimeBandDiscard_eventually,hExplicit,hTail] with n hn hSc hDiscard hExplicit hTail
  let A := coprimeLower n
  let P := coprimeMiddle n
  let W := coprimeNarrowHeight n
  let f := shiftedPrimeSum (min n (dyadicDiscard n))
  let g := sharpDyadicExplicit n
  let h := sharpDyadicTail n
  have hW : 0≤W := hSc.2.2.2.1
  have he : coprimeBandEnergy n A P W
      (fun q c t => shiftedPrimeSum n q c t-sharpDyadicModel n q c t) =
      coprimeBandEnergy n A P W (fun q c t => f q c t+g q c t+h q c t) := by
    unfold coprimeBandEnergy
    apply sum_congr rfl
    intro q hq
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    let _ : NeZero q := ⟨(show 0<q from by omega).ne'⟩
    apply sum_congr rfl
    intro c _
    simp only [sharpDyadic_error_eq hn hhi,f,g,h]
  change coprimeBandEnergy n A P W _ ≤ _
  rw [he]
  refine (coprimeBandEnergy_three_le hW f g h
    (continuous_shiftedPrimeSum _) (continuous_sharpDyadicExplicit _) (continuous_sharpDyadicTail _)).trans ?_
  change _ ≤ K*(n:ℝ)/(1+Real.log (n:ℝ))^3
  calc
    _ ≤ 3*(48*(n:ℝ)/(1+Real.log (n:ℝ))^3+
        C*(n:ℝ)/(1+Real.log (n:ℝ))^3+D*(n:ℝ)/(1+Real.log (n:ℝ))^3) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hDiscard hExplicit) hTail) (by norm_num)
    _ = _ := by unfold K; ring

private theorem continuous_sharpDyadicModel (n q c : ℕ) :
    Continuous (sharpDyadicModel n q c) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_sharpDyadicProfile n (sharpDyadicStart n) i).const_mul _

private theorem frozenCoprimeFloor_proof : FrozenCoprimeFloor :=
  frozenCoprimeFloor_of_smallBand
    (coprimeBandApproximation_eventually sharpDyadicModel continuous_sharpDyadicModel
      sharpDyadicModel_energy_eventually sharpDyadicModel_signed_eventually)

end GoldbachCoprimeNarrow

theorem Conjectures.Cuts.Task75f332eda0045dffac13ab45 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ → ℝ → Set ℝ := fun (x5 x6 : ℕ) (x7 : ℝ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x6 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ x7 / ((↑x9 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 x6 (x4 x6) (↑(x4 x6) : ℝ); have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => x3 x7 x1 x8 ^ (2 : ℕ) * x2 (-(↑x7 : ℝ) * x8); have x8 : ℕ → ℕ := fun (x8 : ℕ) => ⌊(↑x8 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x9 : ℕ → ℕ := fun (x9 : ℕ) => (256 : ℕ) * x8 x9 * x4 x9; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => x5 x10 (x8 x10) (↑(x9 x10) : ℝ); have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x5 x11 (x4 x11) (↑(x9 x11) : ℝ); have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => x11 x12 \ x6 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => (x10 x13 \ x6 x13) \ x12 x13; have x14 : ℕ → Set ℝ := fun (x14 : ℕ) => x5 x14 (x8 x14) ((↑(x4 x14) : ℝ) * (↑x14 : ℝ) ^ (1 / 6 : ℝ)); have x15 : ℕ → Set ℝ → ℝ := fun (x15 : ℕ) (x16 : Set ℝ) => (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), x16.indicator (x7 x15) x17).re; have x16 : (ℕ → Set ℝ) → Prop := fun (x16 : ℕ → Set ℝ) => ∀ (x17 : ℝ), (0 : ℝ) < x17 → ∃ (x19 : ℕ), ∀ (x20 : ℕ), x19 ≤ x20 → Even x20 → -(x17 * (↑x20 : ℝ)) ≤ x15 x20 (x16 x20); have x17 : ℕ → Set ℝ := fun (x17 : ℕ) => {x18 : ℝ | ∃ (x19 : ℕ) (x20 : ℕ), ((1 : ℕ) ≤ x19 ∧ x19 ≤ x8 x17 ∧ x20 ≤ x19 ∧ x20.Coprime x19) ∧ x19.Coprime x17 ∧ |x18 - (↑x20 : ℝ) / (↑x19 : ℝ)| ≤ (↑(x4 x17) : ℝ) * (↑x17 : ℝ) ^ (1 / 6 : ℝ) / ((↑x19 : ℝ) * (↑x17 : ℝ))}; x16 fun (x18 : ℕ) => x13 x18 ∩ x14 x18 ∩ x17 x18) := by
  exact GoldbachCoprimeNarrow.frozenCoprimeFloor_proof
