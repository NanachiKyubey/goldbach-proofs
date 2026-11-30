import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundKernelGroup
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileCursor
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators
noncomputable section

structure ProfilePerQRValid (N fQ fR yf yfR : ℕ) (isLin : Bool) (bQ yQ : RatQ) (M : ℝ)
    (perQR : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ q r, 0 ≤ perQR q r
  primeSupport : ∀ {q r : ℕ}, 0 < q → 0 < r → M < (q : ℝ)*r*r → perQR q r = 0
  support : ∀ j, ∀ q ∈ swBinPrimes fQ j, ∀ r ∈ profileRDomain N yQ.val q j yf,
    M < (q : ℝ)*r*r → perQR q r = 0
  diag : ∀ j, 2 ≤ j → yf < j → ∀ q ∈ swBinPrimes fQ j, ∀ r ∈ swBinPrimes fQ j, q < r →
    (M < (q : ℝ)*r*r → perQR q r = 0) ∧ ((q : ℝ)*r*r ≤ M →
      let t := Real.log (M/((q : ℝ)*r))
      let ql : RatQ := ⟨(j-1 : ℤ),fQ⟩
      perQR q r ≤ keptEnv isLin bQ.val t - if isLin then
        Real.exp (-(2*(t-ql.val)))*normPrimePowerReal 1 ql.val else
        (1/Real.exp t)*∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp ql.val))).filter Nat.Prime,
          quadMajorant 4 bQ.val ((p : ℝ)/Real.exp t)/bQ.val)
  off : ∀ j, 2 ≤ j → ∀ q ∈ swBinPrimes fQ j, ∀ m ∈ Finset.Icc (profileK0 fQ fR yf yfR j) (profileKMax bQ fQ fR j),
    ∀ r ∈ swBinPrimes fR m, (M < (q : ℝ)*r*r → perQR q r = 0) ∧ ((q : ℝ)*r*r ≤ M →
      let t := Real.log (M/((q : ℝ)*r))
      let rLo := ((m-1 : ℕ) : ℝ)/fR
      perQR q r ≤ keptEnv isLin bQ.val t - if isLin then
        Real.exp (-(2*(t-rLo)))*normPrimePowerReal 1 rLo else
        (1-harmonicSum 4/bQ.val)*(Real.exp (-(2*(t-rLo)))*normPrimePowerReal 1 rLo -
          Real.exp (-(3*(t-rLo)))*normPrimePowerReal 2 rLo))

theorem ProfilePerQRValid.of_bounds {N fQ fR yf yfR : ℕ} {isLin : Bool} {bQ yQ : RatQ} {M : ℝ}
    {perQR : ℕ → ℕ → ℝ} (hf : 0 < fQ) (hr : 0 < fR)
    (hyQ : (yf : ℝ)/fQ = yQ.val) (hyR : (yfR : ℝ)/fR = yQ.val) (hy8 : 8 ≤ yQ.val)
    (hnn : ∀ q r, 0 ≤ perQR q r)
    (hs : ∀ {q r : ℕ}, 0 < q → 0 < r → M < (q : ℝ)*r*r → perQR q r = 0)
    (hbnd : ∀ {q r : ℕ} {rLo : ℝ}, 0 < q → 0 < r → 8 ≤ rLo → Real.exp rLo < (r : ℝ) →
      (q : ℝ)*r*r ≤ M → let t := Real.log (M/((q : ℝ)*r))
      (perQR q r ≤ keptEnv isLin bQ.val t - if isLin then
        Real.exp (-(2*(t-rLo)))*normPrimePowerReal 1 rLo else
        (1-harmonicSum 4/bQ.val)*(Real.exp (-(2*(t-rLo)))*normPrimePowerReal 1 rLo -
          Real.exp (-(3*(t-rLo)))*normPrimePowerReal 2 rLo)) ∧
      (perQR q r ≤ keptEnv isLin bQ.val t - if isLin then
        Real.exp (-(2*(t-rLo)))*normPrimePowerReal 1 rLo else
        (1/Real.exp t)*∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp rLo))).filter Nat.Prime,
          quadMajorant 4 bQ.val ((p : ℝ)/Real.exp t)/bQ.val)) :
    ProfilePerQRValid N fQ fR yf yfR isLin bQ yQ M perQR := by
  refine ⟨hnn, hs, ?_, ?_, ?_⟩
  · intro j q hq r hr'
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hrp : r.Prime := by
      unfold profileRDomain at hr'
      split at hr'
      · exact (Finset.mem_filter.mp hr').2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr').1).2
    exact hs hqp.pos hrp.pos
  · intro j hj hyj q hq r hr' _
    have hqp := (profileBin_iff hf hj).1 hq
    have hrp := (profileBin_iff hf hj).1 hr'
    refine ⟨hs hqp.1.pos hrp.1.pos, fun hm => ?_⟩
    have hL : 8 ≤ ((j-1 : ℕ) : ℝ)/fQ :=
      (hy8.trans_eq hyQ.symm).trans (div_le_div_of_nonneg_right (by exact_mod_cast (show yf ≤ j-1 by omega)) (Nat.cast_nonneg _))
    have hv : (⟨(j-1 : ℤ),fQ⟩ : RatQ).val = ((j-1 : ℕ) : ℝ)/fQ := by
      unfold RatQ.val; dsimp only; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    dsimp only
    rw [hv]
    exact (hbnd hqp.1.pos hrp.1.pos hL ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hrp.1.pos)).1 hrp.2.2.1) hm).2
  · intro j hj q hq m hm r hr'
    have hyrpos : 1 ≤ yfR := by
      by_contra! hz
      have hz0 : yfR = 0 := by omega
      rw [hz0,Nat.cast_zero,zero_div] at hyR
      linarith only [hyR,hy8]
    have hstart : yfR+1 ≤ profileK0 fQ fR yf yfR j := by unfold profileK0; split <;> simp
    have hym := hstart.trans (Finset.mem_Icc.mp hm).1
    have hm2 : 2 ≤ m := by omega
    have hqp := (profileBin_iff hf hj).1 hq
    have hrp := (profileBin_iff hr hm2).1 hr'
    refine ⟨hs hqp.1.pos hrp.1.pos, fun hprod => ?_⟩
    have hL : 8 ≤ ((m-1 : ℕ) : ℝ)/fR :=
      (hy8.trans_eq hyR.symm).trans (div_le_div_of_nonneg_right (by exact_mod_cast (show yfR ≤ m-1 by omega)) (Nat.cast_nonneg _))
    exact (hbnd hqp.1.pos hrp.1.pos hL ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hrp.1.pos)).1 hrp.2.2.1) hprod).1

theorem quadProfilePerQR_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {N fQ fR yf yfR : ℕ} {bQ yQ : RatQ} (hN : 2 ≤ N) (hf : 0 < fQ) (hr : 0 < fR)
    (hyQ : (yf : ℝ)/fQ = yQ.val) (hyR : (yfR : ℝ)/fR = yQ.val) (hy8 : 8 ≤ yQ.val)
    (hH : harmonicSum 4 ≤ Real.log (N : ℝ)) (hLb : Real.log (N : ℝ) ≤ bQ.val) :
    ProfilePerQRValid N fQ fR yf yfR false bQ yQ (N : ℝ)
      (quadProfilePerQR N bQ.val (profileSharpPrimes N yQ.val)) := by
  have hb : 0 ≤ bQ.val := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))).trans hLb
  apply ProfilePerQRValid.of_bounds hf hr hyQ hyR hy8 (quadProfilePerQR_nonneg hN hH hb _)
    (fun hq hr' => quadProfilePerQR_support hq hr')
  intro q r rLo hq hr' h8 hl hm
  exact quadProfilePerQR_bounds hGRH (fun _ h => (Finset.mem_filter.mp h).2) (by omega : 0 < N) hq hr' hLb (hH.trans hLb) h8 hl hm


end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
