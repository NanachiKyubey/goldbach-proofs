import GBLinnikMajorAnalyticCompactEndpointCaps
import GBLinnikMajorAnalyticCompactGeneralCharge

namespace GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactRowScale
open GBLinnikMajorAnalyticCompactGeneralCharge
open GBLinnikMajorAnalyticCompactFirstCharge (log_bound_pow_two)
open GBLinnikMajorAnalyticCompactAggregate
open GBLinnikMajorAnalyticCompactNormalization
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticCompactWeightedTail (betaUnit)

private lemma logRatPower {x : ℝ} {k : ℕ} (hx : 0<x) (hu : x≤(2:ℝ)^k) :
    Real.log x≤(logCeil k:ℝ) := by rw [cast_logCeil]; exact log_bound_pow_two hx k hu

/-- Bounds on every elementary endpoint quantity, with distinct upper endpoint
for the arc radius and lower endpoint for the spectral-model tail. -/
theorem endpoint_data {r : Row} {c : Caps} (hr : good r) (hc : cert r c)
    {N : ℕ} (hN : r.lo≤N) (hHi : N≤r.hi) {L Y : ℝ}
    (hL : 0≤L) (hLu : L≤(r.delta:ℝ)/(N:ℝ)) (hYlo : (r.Y:ℝ)≤Y) (hY : Y≤(N:ℝ)) :
    let U := (r.capU:ℝ)
    let J := jGlobal N r.Q L U Y
    0≤(jg r c:ℝ) ∧ J≤(jg r c:ℝ) ∧
      modelCap r.Q≤(wq c:ℝ) ∧ √(modelCap r.Q)≤(c.sw:ℝ) ∧
      ∀ δ : ℝ, (c.deltaLo:ℝ)≤δ → betaUnit δ≤(betaCap c:ℝ) := by
  intro U J
  obtain ⟨hQlog,hQUlog,_,hNilog,hsu,hu,hrt,hrt4,hsl,hsl2,hsn,hsn2,hps,hps2,hBase,hBase2,hd,_,hsw,hsw2⟩ := hc
  have ⟨hn20,hQ,_,_,hU,hQU0,_,_,_⟩ := good_scales r hr hN
  have hQU := hQU0.trans hYlo
  letI : NeZero r.Q := ⟨hQ.ne'⟩
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hNr1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hlo : (r.lo:ℝ)≤N := by exact_mod_cast hN
  have hhi : (N:ℝ)≤r.hi := by exact_mod_cast hHi
  have hUp : 0<U := by change (0:ℝ)<(r.capU:ℝ); linarith
  have hQr : 0<(r.Q:ℝ) := by exact_mod_cast hQ
  have hy0 : 0<Y := (mul_pos hQr hUp).trans_le hQU
  have hlogN := logRatPower hNr
    (hhi.trans (show (r.hi:ℝ)≤(2:ℝ)^c.nlog by exact_mod_cast hNilog))
  have hlogY := (Real.log_le_log hy0 hY).trans hlogN
  have hqu := logRatPower (mul_pos hQr hUp)
    (show (r.Q:ℝ)*U≤(2:ℝ)^c.qulog by unfold U; exact_mod_cast hQUlog)
  have hqlog := logRatPower hQr (show (r.Q:ℝ)≤(2:ℝ)^c.qlog by exact_mod_cast hQlog)
  have hSu : √U≤(c.su:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by exact_mod_cast hsu,by unfold U; exact_mod_cast hu⟩
  have hRt : (paramN N)^(-(1/4:ℝ))≤(c.rt:ℝ) := by
    have hp : 0<paramN N := by unfold paramN; positivity
    apply (pow_le_pow_iff_left₀ (by positivity) (by exact_mod_cast hrt) (by decide : (4:ℕ)≠0)).mp
    have he : ((paramN N)^(-(1/4:ℝ)))^4=(paramN N)⁻¹ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num [Real.rpow_neg_one]
    rw [he]
    unfold paramN
    rw [inv_div]
    exact (div_le_div_of_nonneg_right hhi (by norm_num : (0:ℝ)≤6/5)).trans (by
      have h := (Rat.cast_le (K:=ℝ)).mpr hrt4
      push_cast at h; norm_num at h ⊢; exact h)
  have hSl : √(2*L)≤(c.sl:ℝ) := Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hsl,by
    refine (mul_le_mul_of_nonneg_left hLu (by norm_num)).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hNr).2
    exact (show 2*(r.delta:ℝ)≤(c.sl:ℝ)^2*(r.lo:ℝ) by exact_mod_cast hsl2).trans
      (mul_le_mul_of_nonneg_left hlo (sq_nonneg _))⟩
  have hSn : √(N:ℝ)≤(c.sn:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by exact_mod_cast hsn,hhi.trans (by exact_mod_cast hsn2)⟩
  have hPP : √(pp N)≤(c.ps:ℝ) := Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hps,by
    unfold pp
    have he := mul_le_mul (mul_le_mul_of_nonneg_left hlogN (by norm_num : (0:ℝ)≤1.4262)) hSn
      (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) ((Real.log_nonneg hNr1).trans hlogN))
    exact he.trans (by
      have h := (Rat.cast_le (K:=ℝ)).mpr hps2
      push_cast at h; norm_num at h ⊢; exact h)⟩
  have hBase0 : 0<(c.base:ℝ) := by exact_mod_cast hBase
  have hBs : (c.base:ℝ)≤√((3/4:ℝ)*N) :=
    (Real.le_sqrt hBase0.le (by positivity)).2
      ((show (c.base:ℝ)^2≤(3/4:ℝ)*(r.lo:ℝ) by
        have h := (Rat.cast_le (K:=ℝ)).mpr hBase2
        push_cast at h; norm_num at h ⊢; exact h).trans
        (mul_le_mul_of_nonneg_left hlo (by norm_num)))
  have hB : localBound N r.Q L U Y≤(budgetLoc c c.qulog:ℝ) := by
    have ht := local_cap hL hU hQU hqu hlogY hSu hRt hSl
    unfold budgetLoc
    push_cast
    norm_num
    convert ht using 1 <;> ring
  have hB0 := localBound_nonneg (N:=N) hL hU hQU
  have hJ0 : 0≤J := by unfold J jGlobal amplitude; positivity
  have hJ : J≤(jg r c:ℝ) := by
    have hS : √(2:ℝ)≤1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have hAmp := mul_le_mul
      (mul_le_mul_of_nonneg_right hS (show (0:ℝ)≤(((r.Q+1)/2:ℕ):ℝ) by positivity))
      hB hB0 (by positivity)
    have hPs0 : (0:ℝ)≤c.ps := by exact_mod_cast hps
    unfold J jGlobal amplitude jg
    push_cast
    convert (div_le_div_of_nonneg_right (add_le_add hAmp hPP) (by positivity)).trans
      (div_le_div_of_nonneg_left
        (add_nonneg (mul_nonneg (by positivity) (hB0.trans hB)) hPs0) hBase0 hBs) using 1 <;> ring
  have hW : modelCap r.Q≤(wq c:ℝ) := by
    unfold modelCap wq
    push_cast
    norm_num
    linarith only [hqlog]
  have hSw : √(modelCap r.Q)≤(c.sw:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hsw,hW.trans (by exact_mod_cast hsw2)⟩
  refine ⟨hJ0.trans hJ,hJ,hW,hSw,?_⟩
  intro δ hδ
  have he := beta_cap (show (1:ℝ)<(c.deltaLo:ℝ) by exact_mod_cast hd) hδ
  unfold betaCap
  push_cast
  norm_num
  convert he using 1 <;> ring


private lemma beta_nonneg (d : ℝ) (hd : 0≤d) : 0≤betaUnit d := by unfold betaUnit; positivity

theorem endpoint_all_cost {r : Row} {c : Caps} (hr : good r) (hc : cert r c)
    {N : ℕ} (hN : r.lo≤N) (hHi : N≤r.hi) {L Y δ : ℝ}
    (hL : 0≤L) (hLu : L≤(r.delta:ℝ)/(N:ℝ)) (hYlo : (r.Y:ℝ)≤Y) (hY : Y≤(N:ℝ))
    (hδ : (c.deltaLo:ℝ)≤δ) :
    cost (modelCap r.Q) (jGlobal N r.Q L (r.capU:ℝ) Y) δ≤(allCost r c:ℝ) := by
  obtain ⟨hJ0,hJ,hW,hSW,hT⟩ := endpoint_data hr hc hN hHi hL hLu hYlo hY
  have h1 : 1<(c.deltaLo:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hh,_,_,_⟩ := hc
    exact_mod_cast hh
  have hT0 := beta_nonneg δ (by linarith)
  have hM0 : 0≤modelCap r.Q := by
    obtain ⟨_,_,hq,_,_⟩ := hr
    unfold modelCap
    have hq' : (1:ℝ)≤r.Q := by exact_mod_cast hq
    have := Real.log_nonneg hq'
    positivity
  have hS0 := (Real.sqrt_nonneg _).trans hSW
  have hJR : 0≤jGlobal N r.Q L (r.capU:ℝ) Y := by
    have ⟨_,hq,_,_,hU,hQU0,_,_,_⟩ := good_scales r hr hN
    have hQU := hQU0.trans hYlo
    letI : NeZero r.Q := ⟨hq.ne'⟩
    have hB := localBound_nonneg hL hU hQU (N:=N)
    unfold jGlobal amplitude
    positivity
  unfold cost allCost
  push_cast
  norm_num
  exact add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hSW (by norm_num)) hJ hJR (by positivity))
    (pow_le_pow_left₀ hJR hJ 2)) (mul_le_mul hW (hT δ hδ) hT0 (hM0.trans hW))

theorem endpoint_one_data {r : Row} {c : Caps} (hr : good r) (hc : cert r c)
    {N : ℕ} (hN : r.lo≤N) (hHi : N≤r.hi) {L Y : ℝ}
    (hL : 0≤L) (hLu : L≤(r.delta:ℝ)/(N:ℝ)) (hYlo : (r.Y:ℝ)≤Y) (hY : Y≤(N:ℝ)) :
    let U := (r.capU:ℝ)
    let J := jLocal N 1 L U Y (4*L)
    0≤(jl c:ℝ) ∧ J≤(jl c:ℝ) := by
  intro U J
  obtain ⟨hQlog,hQUlog,hUlog,hNilog,hsu,hu,hrt,hrt4,hsl,hsl2,hsn,hsn2,hps,hps2,hBase,hBase2,hd,_,hsw,hsw2⟩ := hc
  have ⟨hn20,hQ,_,_,hU,hQU0,_,_,_⟩ := good_scales r hr hN
  have hQU := hQU0.trans hYlo
  letI : NeZero r.Q := ⟨hQ.ne'⟩
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hNr1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hlo : (r.lo:ℝ)≤N := by exact_mod_cast hN
  have hhi : (N:ℝ)≤r.hi := by exact_mod_cast hHi
  have hUp : 0<U := by change (0:ℝ)<(r.capU:ℝ); linarith
  have hQr : 0<(r.Q:ℝ) := by exact_mod_cast hQ
  have hy0 : 0<Y := (mul_pos hQr hUp).trans_le hQU
  have hlogN := logRatPower hNr
    (hhi.trans (show (r.hi:ℝ)≤(2:ℝ)^c.nlog by exact_mod_cast hNilog))
  have hlogY := (Real.log_le_log hy0 hY).trans hlogN
  have hqu := logRatPower (mul_pos hQr hUp)
    (show (r.Q:ℝ)*U≤(2:ℝ)^c.qulog by unfold U; exact_mod_cast hQUlog)
  have hqlog := logRatPower hQr (show (r.Q:ℝ)≤(2:ℝ)^c.qlog by exact_mod_cast hQlog)
  have hSu : √U≤(c.su:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by exact_mod_cast hsu,by unfold U; exact_mod_cast hu⟩
  have hRt : (paramN N)^(-(1/4:ℝ))≤(c.rt:ℝ) := by
    have hp : 0<paramN N := by unfold paramN; positivity
    apply (pow_le_pow_iff_left₀ (by positivity) (by exact_mod_cast hrt) (by decide : (4:ℕ)≠0)).mp
    have he : ((paramN N)^(-(1/4:ℝ)))^4=(paramN N)⁻¹ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num [Real.rpow_neg_one]
    rw [he]
    unfold paramN
    rw [inv_div]
    exact (div_le_div_of_nonneg_right hhi (by norm_num)).trans (by
      have h := (Rat.cast_le (K:=ℝ)).mpr hrt4
      push_cast at h; norm_num at h ⊢; exact h)
  have hSl : √(2*L)≤(c.sl:ℝ) := Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hsl,by
    refine (mul_le_mul_of_nonneg_left hLu (by norm_num)).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hNr).2
    exact (show 2*(r.delta:ℝ)≤(c.sl:ℝ)^2*(r.lo:ℝ) by exact_mod_cast hsl2).trans
      (mul_le_mul_of_nonneg_left hlo (sq_nonneg _))⟩
  have hSn : √(N:ℝ)≤(c.sn:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by exact_mod_cast hsn,hhi.trans (by exact_mod_cast hsn2)⟩
  have hPP : √(pp N)≤(c.ps:ℝ) := Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hps,by
    unfold pp
    have he := mul_le_mul (mul_le_mul_of_nonneg_left hlogN (by norm_num : (0:ℝ)≤1.4262)) hSn
      (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) ((Real.log_nonneg hNr1).trans hlogN))
    exact he.trans (by
      have h := (Rat.cast_le (K:=ℝ)).mpr hps2
      push_cast at h; norm_num at h ⊢; exact h)⟩
  have hBase0 : 0<(c.base:ℝ) := by exact_mod_cast hBase
  have hBs : (c.base:ℝ)≤√((3/4:ℝ)*N) :=
    (Real.le_sqrt hBase0.le (by positivity)).2
      ((show (c.base:ℝ)^2≤(3/4:ℝ)*(r.lo:ℝ) by
        have h := (Rat.cast_le (K:=ℝ)).mpr hBase2
        push_cast at h; norm_num at h ⊢; exact h).trans
        (mul_le_mul_of_nonneg_left hlo (by norm_num)))
  have hU1 : (1:ℝ)*U≤Y := by
    have hQ1 : (1:ℝ)≤r.Q := by exact_mod_cast hQ
    exact (mul_le_mul_of_nonneg_right hQ1 hUp.le).trans hQU
  letI : NeZero 1 := ⟨by decide⟩
  have hlogU := logRatPower hUp (show U≤(2:ℝ)^c.ulog by unfold U; exact_mod_cast hUlog)
  have hB : localBound N 1 L U Y≤(budgetLoc c c.ulog:ℝ) := by
    have hLog : Real.log ((1:ℕ):ℝ)*0+Real.log (((1:ℕ):ℝ)*U)≤(logCeil c.ulog:ℝ) := by
      simpa using hlogU
    have ht := local_cap (Q:=1) hL hU (by simpa only [Nat.cast_one] using hU1)
      (by simpa using hLog) hlogY hSu hRt hSl
    unfold budgetLoc
    push_cast
    norm_num
    convert ht using 1 <;> ring
  have hB0 := localBound_nonneg (N:=N) (Q:=1) hL hU (by simpa only [Nat.cast_one] using hU1)
  have hS : √(2:ℝ)≤1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hVol : √(4*L)≤1.415*(c.sl:ℝ) := by
    rw [show 4*L=2*(2*L) by ring,Real.sqrt_mul (by norm_num)]
    exact mul_le_mul hS hSl (Real.sqrt_nonneg _) (by norm_num)
  have hLog0 := Real.log_nonneg hNr1
  have hLogC := hLog0.trans hlogN
  have hPP0 : 0≤3*Real.log (N:ℝ)*√(N:ℝ) := by positivity
  have hPPC : 3*Real.log (N:ℝ)*√(N:ℝ)≤3*(logCeil c.nlog:ℝ)*(c.sn:ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlogN (by norm_num)) hSn
     (Real.sqrt_nonneg _) (by positivity)
  have hV : √(4*L)*(3*Real.log (N:ℝ)*√(N:ℝ))≤
       1.415*(c.sl:ℝ)*(3*(logCeil c.nlog:ℝ)*(c.sn:ℝ)) :=
    mul_le_mul hVol hPPC hPP0 (by exact mul_nonneg (by norm_num) (by exact_mod_cast hsl))
  have hA := mul_le_mul hS hB hB0 (by norm_num)
  have hJ0 : 0≤J := by unfold J jLocal amplitude; positivity
  have hJ : J≤(jl c:ℝ) := by
    have hBu := hB0.trans hB
    have hSl0 : (0:ℝ)≤c.sl := by exact_mod_cast hsl
    have hSn0 : (0:ℝ)≤c.sn := by exact_mod_cast hsn
    unfold J jLocal amplitude jl
    simp only [show ((1+1)/2:ℕ)=1 by decide,Nat.cast_one,mul_one]
    push_cast
    convert (div_le_div_of_nonneg_right (add_le_add hA hV) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hBase0 hBs) using 1 <;> ring
  exact ⟨hJ0.trans hJ,hJ⟩

theorem endpoint_one_cost {r : Row} {c : Caps} (hr : good r) (hc : cert r c)
    {N : ℕ} (hN : r.lo≤N) (hHi : N≤r.hi) {L Y δ : ℝ}
    (hL : 0≤L) (hLu : L≤(r.delta:ℝ)/(N:ℝ)) (hYlo : (r.Y:ℝ)≤Y) (hY : Y≤(N:ℝ))
    (hδ : (c.deltaLo:ℝ)≤δ) :
    cost 1 (jLocal N 1 L (r.capU:ℝ) Y (4*L)) δ≤(oneCost c:ℝ) := by
  obtain ⟨hJ0,hJ⟩ := endpoint_one_data hr hc hN hHi hL hLu hYlo hY
  obtain ⟨_,_,_,_,hT⟩ := endpoint_data hr hc hN hHi hL hLu hYlo hY
  have hJ' : 0≤jLocal N 1 L (r.capU:ℝ) Y (4*L) := by
    have ⟨hn,hq,_,_,hU,hQU0,_,_,_⟩ := good_scales r hr hN
    have hQU := hQU0.trans hYlo
    have hQ1 : (1:ℝ)≤r.Q := by exact_mod_cast hq
    have hU1 : (1:ℝ)*(r.capU:ℝ)≤Y := by
      exact (mul_le_mul_of_nonneg_right hQ1 (by linarith)).trans hQU
    letI : NeZero 1 := ⟨by decide⟩
    have hB := localBound_nonneg (Q:=1) (N:=N) hL hU (by simpa only [Nat.cast_one] using hU1)
    have hNr : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hLog := Real.log_nonneg hNr
    unfold jLocal amplitude
    positivity
  unfold cost oneCost
  push_cast
  norm_num
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hJ (by norm_num))
    (pow_le_pow_left₀ hJ' hJ 2)) (hT δ hδ)

end GBLinnikMajorAnalyticCompactEndpointCaps
