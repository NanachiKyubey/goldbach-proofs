import GBLinnikMainModel
import GBLinnikDyadicFinalCharge
import GBLinnikMinorDyadicMerge
import GBLinnikSmallPadMoments

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikDyadicShift
open GBLinnikOuterActual GBLinnikOddCirclePeriod GBLinnikDyadicFinalCharge
open GBLinnikDyadicPaddedCaps GBLinnikTransfer GBLinnikDyadicParameters
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikMajorAnalyticCompactOddFrozen
open GBLinnikMajorAnalyticCompletedZeros GBLinnikCircle GBLinnikFrozenAssembly
open GBLinnikSlabs GBLinnikPaperInterface LinnikMajorIndex GBLinnikMajorAnalyticCompactGeometryPull

def bad (K M : ℕ) (x : ℝ) : Prop :=
  ∃ k<K, extremeCylinder M (Int.fract ((2:ℝ)^k*x))

theorem bad_period (K M : ℕ) : Function.Periodic (bad K M) 1 := by
  intro x
  unfold bad
  apply propext
  have he (k : ℕ) : Int.fract ((2:ℝ)^k*(x+1)) = Int.fract ((2:ℝ)^k*x) := by
    have h : (2:ℝ)^k*(x+1) = (2:ℝ)^k*x+(((2:ℤ)^k:ℤ):ℝ) := by push_cast; ring
    rw [h,Int.fract_add_intCast]
  simp only [he]

theorem bad_meas (K M : ℕ) : MeasurableSet {x | bad K M x} := by
  have he : {x | bad K M x} = ⋃ k∈Finset.range K,
      {x : ℝ | extremeCylinder M (Int.fract ((2:ℝ)^k*x))} := by
    ext x
    simp [bad]
  rw [he]
  refine MeasurableSet.biUnion (Finset.range K).countable_toSet (fun k _ => ?_)
  have hm : Measurable (fun x : ℝ => ⌊(2:ℝ)^M * Int.fract ((2:ℝ)^k*x)⌋) :=
    (measurable_const.mul (measurable_fract.comp (measurable_const.mul measurable_id))).floor
  exact (hm (measurableSet_singleton 0)).union
    (hm (measurableSet_singleton ((2:ℤ)^M-1)))

def omitted (K M q : ℕ) (L : ℝ) : Set ℝ :=
  (Ioc (-L) (1-L) \ major q L) ∩ {x | bad K M x}

theorem omitted_meas (K M q : ℕ) (L : ℝ) : MeasurableSet (omitted K M q L) :=
  (measurableSet_Ioc.diff (measurable_major _ _)).inter (bad_meas _ _)

theorem omitted_subset (K M q : ℕ) (L : ℝ) : omitted K M q L ⊆ Ioc (-L) (1-L) \ major q L :=
  inter_subset_left

def transported (E : Set ℝ) (L : ℝ) : Set ℝ :=
  (E ∩ Ioi 0) ∪ ((fun t : ℝ => t-1) ⁻¹' (E ∩ Iic 0))

theorem transport {g : ℝ→ℝ} (hg : Continuous g) (hgp : Function.Periodic g 1)
    {E : Set ℝ} (hE : MeasurableSet E) {L : ℝ} (hL : 0≤L) (hL' : L≤1)
    (hsub : E⊆Ioc (-L) (1-L)) :
    MeasurableSet (transported E L) ∧ transported E L⊆Icc (0:ℝ) 1 ∧
    ∀ x∈transported E L, x∈E ∨ x-1∈E := by
  refine ⟨(hE.inter measurableSet_Ioi).union
    ((GBLinnikSmallPadMoments.translation_emb 1).measurable (hE.inter measurableSet_Iic)), ?_, ?_⟩
  · rintro x (hx | hx)
    · have hh := hsub hx.1
      exact ⟨hx.2.le, by linarith [hh.2]⟩
    · have hh := hsub hx.1
      have hz : x-1 ≤ 0 := hx.2
      have hl : -L < x-1 := hh.1
      exact ⟨by linarith, by linarith⟩
  · rintro x (hx | hx)
    · exact Or.inl hx.1
    · exact Or.inr hx.1

theorem transport_integral {g : ℝ→ℝ} (hg : Continuous g) (hgp : Function.Periodic g 1)
    {E : Set ℝ} (hE : MeasurableSet E) {L : ℝ} (hL : 0≤L) (hL' : L≤1)
    (hsub : E⊆Ioc (-L) (1-L)) :
    (∫ x in transported E L,g x) = ∫ x in E,g x := by
  obtain ⟨hm,hs,_⟩ := transport hg hgp hE hL hL' hsub
  let A := E ∩ Ioi 0
  let B := E ∩ Iic 0
  let C := (fun t : ℝ => t-1) ⁻¹' B
  have hA : MeasurableSet A := hE.inter measurableSet_Ioi
  have hB : MeasurableSet B := hE.inter measurableSet_Iic
  have hC : MeasurableSet C := (GBLinnikSmallPadMoments.translation_emb 1).measurable hB
  have hdAB : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (not_le_of_gt (show 0<x from hx.2)) (show x≤0 from hy.2)
  have hdAC : Disjoint A C := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hx' := (hsub hx.1).2
    have hy' := (hsub hy.1).1
    change -L < x-1 at hy'
    exact (not_lt_of_ge hx') (by linarith)
  have hU : A∪B=E := by
    ext x
    by_cases h : 0<x <;> simp [A,B,h,le_of_not_gt]
  have hiE : IntegrableOn g E := hg.integrableOn_Icc.mono_set (hsub.trans Ioc_subset_Icc_self)
  have hiT : IntegrableOn g (transported E L) := hg.integrableOn_Icc.mono_set hs
  have he : (∫ x in C,g x) = ∫ x in B,g x := by
    have eq := (GBLinnikSmallPadMoments.translation 1).setIntegral_preimage_emb
      (GBLinnikSmallPadMoments.translation_emb 1) g B
    have hper (x : ℝ) : g (x-1) = g x := by
      symm
      convert hgp (x-1) using 2 <;> ring
    simpa only [Function.comp_def,hper] using eq
  change (∫ x in A∪C,g x) = _
  rw [setIntegral_union hdAC hC (hiT.mono_set subset_union_left) (hiT.mono_set subset_union_right),
    he,←setIntegral_union hdAB hB (hiE.mono_set inter_subset_left) (hiE.mono_set inter_subset_left),hU]

theorem charge_transport {a : Cap} (ha : a∈rows) {N d : ℕ} (hN : GBLinnikSlabs.baseN<N)
    (hN4 : 4≤N) (hd : d≤10) (hlo : a.lo≤N) (hhi : N≤a.hi) (hGRH : rightNonvanishing)
    {L : ℝ} {Q : ℕ} (hL : 0≤L) (hL' : L≤1)
    (haway : ∀ᵐ x ∂volume, x ∈ transported (omitted (count a.L) (bits a.L) Q L) L →
      (a.delta:ℝ)/N < |x| ∧ (a.delta:ℝ)/N < |x-1/2| ∧ (a.delta:ℝ)/N < |x-1|) :
    -((a.result:ℝ)+1/10000)*((3/4:ℝ)*N) ≤ J N d (omitted (count a.L) (bits a.L) Q L) := by
  let D := omitted (count a.L) (bits a.L) Q L
  let g : ℝ→ℝ := fun x => ‖oddPrime N x‖^2
  have hP : Continuous (oddPrime N) := by
    rw [show oddPrime N = primeSpectrum N oddPrimeLog from funext (oddPrime_spectrum N)]
    exact primeSpectrum_cont _ _
  have hPP : Function.Periodic (oddPrime N) 1 := by
    rw [show oddPrime N = primeSpectrum N oddPrimeLog from funext (oddPrime_spectrum N)]
    exact general_spectrum_period _ _ _
  have hgp : Function.Periodic g 1 := by intro x; dsimp [g]; rw [hPP x]
  have hD := omitted_meas (count a.L) (bits a.L) Q L
  have hDsub := (omitted_subset (count a.L) (bits a.L) Q L).trans sdiff_subset
  obtain ⟨hm,hs,hrep⟩ := transport (hP.norm.pow 2) hgp hD hL hL' hDsub
  have hbad : ∀ x∈transported D L, bad (count a.L) (bits a.L) x := by
    intro x hx
    rcases hrep x hx with ht | ht
    · exact ht.2
    · have hp := bad_period (count a.L) (bits a.L) (x-1)
      rw [show x-1+1=x by ring] at hp
      rw [hp]
      exact ht.2
  let Good : Set ℝ := {x | (a.delta:ℝ)/N < |x| ∧ (a.delta:ℝ)/N < |x-1/2| ∧
    (a.delta:ℝ)/N < |x-1|}
  let T := transported D L
  have hmG : MeasurableSet Good := by
    have hc : Continuous (fun _ : ℝ => (a.delta:ℝ)/N) := continuous_const
    have c0 : Continuous (fun x : ℝ => |x|) := continuous_id.abs
    have c1 : Continuous (fun x : ℝ => |x-1/2|) := (continuous_id.sub continuous_const).abs
    have c2 : Continuous (fun x : ℝ => |x-1|) := (continuous_id.sub continuous_const).abs
    exact (isOpen_lt hc c0).measurableSet.inter
      ((isOpen_lt hc c1).measurableSet.inter (isOpen_lt hc c2).measurableSet)
  have hEq : T ∩ Good =ᵐ[volume] T := by
    filter_upwards [haway] with x hx
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h,hx h⟩
  have hc := charge ha hN4 hlo hhi hGRH (hm.inter hmG) (inter_subset_left.trans hs)
    (fun x hx => hbad x hx.1) (fun _ hx => hx.2)
  change (∫ x in T ∩ Good,g x)/((3/4:ℝ)*N) ≤ _ at hc
  rw [setIntegral_congr_set hEq] at hc
  change (∫ x in transported D L,g x)/((3/4:ℝ)*N) ≤ _ at hc
  rw [transport_integral (g:=g) (by exact hP.norm.pow 2) hgp (E:=D) hD hL hL' hDsub,
    div_le_iff₀ (by positivity : 0<(3/4:ℝ)*N)] at hc
  have hg : IntegrableOn g D :=
    (hP.norm.pow 2).integrableOn_Icc.mono_set (hDsub.trans Ioc_subset_Icc_self)
  have hf : IntegrableOn (fun x => (f N d x).re) D :=
    ((f_continuous N d).integrableOn_Icc.mono_set (hDsub.trans Ioc_subset_Icc_self)).re
  have hh : (∫ x in D, -g x) ≤ J N d D := by
    apply setIntegral_mono_on hg.neg hf hD
    intro x hx
    have hp : ‖weight N d x‖≤1 := by
      simpa [weight,GBLinnikCombined.phase] using GBLinnikMainModel.phase_norm_le_one N d hN hd x
    have hf0 : ‖f N d x‖≤g x := by
      unfold f g
      rw [norm_mul,Complex.norm_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hp
    have h := (neg_le_abs (f N d x).re).trans (Complex.abs_re_le_norm (f N d x))
    change -g x ≤ (f N d x).re
    linarith
  rw [integral_neg] at hh
  linarith

theorem away_weak {Q K M : ℕ} (hQ : 1≤Q) {L : ℝ} (hL : 0≤L) (hL' : L≤1/4)
    {x : ℝ} (hx : x ∈ transported (omitted K M Q L) L) :
    L≤|x| ∧ L≤|x-1/2| ∧ L≤|x-1| := by
  obtain ⟨h0,h1,hz,hh⟩ := zero_and_half_in_indices hQ
  have ha : Ioc (-L) L ⊆ major Q L := by
    have hh0 : (center ((1,0),false):ℝ)=0 := by exact_mod_cast hz
    intro t ht
    refine mem_iUnion.mpr ⟨((1,0),false),mem_iUnion.mpr ⟨h0,?_⟩⟩
    simpa [arc,hh0] using ht
  have hb : Ioc ((1/2:ℝ)-L) (1/2+L) ⊆ major Q L := by
    have hh1 : (center ((1,0),true):ℝ)=1/2 := by rw [hh]; norm_num
    intro t ht
    refine mem_iUnion.mpr ⟨((1,0),true),mem_iUnion.mpr ⟨h1,?_⟩⟩
    simpa [arc,hh1] using ht
  rcases hx with hx | hx
  · have hs := hx.1.1.1
    have ht := hx.1.1.2
    have hx0 : 0<x := hx.2
    have hx1 : x≤1-L := hs.2
    have hxL : L<x := not_le.mp fun hc => ht (ha ⟨by linarith,hc⟩)
    refine ⟨le_trans hxL.le (le_abs_self _),?_,?_⟩
    · by_contra! hc
      obtain ⟨hl,hu⟩ := abs_lt.mp hc
      exact ht (hb ⟨by linarith,by linarith⟩)
    · have hh := neg_le_abs (x-1)
      linarith
  · have hz : x-1≤0 := hx.2
    have hp := hx.1.1.1
    have hnx := hx.1.1.2
    exact False.elim (hnx (ha ⟨hp.1, hz.trans hL⟩))

theorem ae_away_strict (L : ℝ) :
    ∀ᵐ x : ℝ ∂volume, x ≠ L ∧ x ≠ -L ∧ x ≠ 1/2+L ∧ x ≠ 1/2-L ∧
      x ≠ 1+L ∧ x ≠ 1-L := by
  have hn (t : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ t := by
    rw [ae_iff]
    simp
  filter_upwards [hn L, hn (-L), hn (1/2+L), hn (1/2-L), hn (1+L), hn (1-L)]
  exact fun _ a b c d e f => ⟨a,b,c,d,e,f⟩


theorem omitted_charge {a : Cap} (ha : a∈rows) {N d : ℕ} (hN : GBLinnikSlabs.baseN<N)
    (hN4 : 4≤N) (hd : d≤10) (hlo : a.lo≤N) (hhi : N≤a.hi) (hGRH : rightNonvanishing)
    {L : ℝ} {Q : ℕ} (hQ : 1≤Q) (hL : 0≤L) (hL' : L≤1/4) (hδ : (a.delta:ℝ)/N≤L) :
    -((a.result:ℝ)+1/10000)*((3/4:ℝ)*N) ≤ J N d (omitted (count a.L) (bits a.L) Q L) := by
  apply charge_transport ha hN hN4 hd hlo hhi hGRH hL (by linarith)
  filter_upwards [ae_away_strict L] with x hx hxT
  have hw := away_weak hQ hL hL' hxT
  have hn (r : ℝ) (hl : L≤|x-r|) (hp : x≠r+L) (hm : x≠r-L) : L < |x-r| := by
    refine lt_of_le_of_ne hl fun he => ?_
    by_cases hh : 0≤x-r
    · rw [abs_of_nonneg hh] at he
      exact hp (by linarith)
    · rw [abs_of_nonpos (le_of_not_ge hh)] at he
      exact hm (by linarith)
  refine ⟨hδ.trans_lt ?_,hδ.trans_lt (hn _ hw.2.1 hx.2.2.1 hx.2.2.2.1),
    hδ.trans_lt (hn _ hw.2.2 hx.2.2.2.2.1 hx.2.2.2.2.2)⟩
  simpa only [sub_zero] using hn 0 (by simpa using hw.1) (by simpa using hx.1) (by simpa using hx.2.1)
#print axioms omitted_charge
end GBLinnikDyadicShift
