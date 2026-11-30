import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundKernelGroup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

/-- The diagonal contribution used by the evaluator for a single outer bin. -/
def profileDiagValue (isLin : Bool) (fsiQ j yf mQHi expAtUmin18 : ℕ)
    (Ai : QuadCoeff4Nat) (aQ bQ : RatQ) : ℕ :=
      if j > yf && 3 * (j - 1) * bQ.den < bQ.num.toNat * fsiQ then
        let ql : RatQ := ⟨(j - 1 : ℤ), fsiQ⟩
        let qh : RatQ := ⟨(j : ℤ), fsiQ⟩
        let aSub := aQ.sub (qh.mul (RatQ.ofNat 2))
        let uLoD := if RatQ.le ql aSub then aSub else ql
        let uHiD := bQ.sub (ql.mul (RatQ.ofNat 2))
        let keptD := keptBoundNat18 Ai isLin expAtUmin18 uLoD.to18Lo.toNat
        let remD :=
          if isLin then
            let diff := uHiD.sub ql
            if diff.isNonneg then mulLoN (primeMomentFloor18 ql).toNat (expNegLo18 (2 * diff.num.toNat) diff.den).toNat
            else 0
          else (betaPrefixLower18 ql uLoD uHiD bQ 4).toNat
        let diffD := keptD - remD
        let qDiagBound := if j ≤ 19 * fsiQ then mQHi else (harmonicsHi18 ql qh).toNat
        ceilDivN (qDiagBound * diffD) (2 * S18N)
      else 0

theorem profileDiagValue_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {isLin : Bool} {fsiQ j yf mQHi expAtUmin18 : ℕ} {Ai : QuadCoeff4Nat}
    {aQ bQ uMin : RatQ}
    (hfsiQ : 0 < fsiQ) (hq128 : fsiQ ∣ 128)
    (haW : aQ.WF) (hbW : bQ.WF) (hb1 : 1 ≤ bQ.val)
    (hbH4 : isLin = false → harmonicSum 4 ≤ bQ.val) (hb10k : bQ.val ≤ 10001)
    (_huW : uMin.WF) (hu8 : 8 ≤ uMin.val)
    (hyf : (yf:ℝ)/(fsiQ:ℝ) = uMin.val) (hj2 : 2 ≤ j)
    (hmQHi : binSurrMass fsiQ j ≤ (mQHi : ℝ) / (S18N : ℝ))
    (hkeptBd : ∀ {u : ℝ} {uLo18 : ℕ}, uMin.val ≤ u → 0 < uLo18 → (uLo18 : ℝ) / (S18N : ℝ) ≤ u →
      keptEnv isLin bQ.val u ≤ (keptBoundNat18 Ai isLin expAtUmin18 uLo18 : ℝ) / (S18N : ℝ))
    {M : ℝ} (hM_pos : 0 < M) (haM : aQ.val ≤ Real.log M) (hMb : Real.log M ≤ bQ.val)
    {perQR : ℕ → ℕ → ℝ} (hper_nn : ∀ q r, 0 ≤ perQR q r)
    (hper_le : yf < j → ∀ q ∈ swBinPrimes fsiQ j, ∀ r ∈ swBinPrimes fsiQ j, q < r →
      (M < (q : ℝ) * (r : ℝ) * (r : ℝ) → perQR q r = 0) ∧
      ((q : ℝ) * (r : ℝ) * (r : ℝ) ≤ M →
        let t := Real.log (M / ((q : ℝ) * (r : ℝ)))
        let ql : RatQ := ⟨(j - 1 : ℤ), fsiQ⟩
        perQR q r ≤ keptEnv isLin bQ.val t -
          if isLin then Real.exp (-(2 * (t - ql.val))) * normPrimePowerReal 1 ql.val
          else (1 / Real.exp t) *
            ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp ql.val))).filter Nat.Prime,
              quadMajorant 4 bQ.val ((p : ℝ) / Real.exp t) / bQ.val)) :
    (if j ≤ yf then 0 else ∑ q ∈ swBinPrimes fsiQ j, ∑ r ∈ (swBinPrimes fsiQ j).filter (fun r => q < r),
      (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r) ≤
      binPrimeMass fsiQ j * ((profileDiagValue isLin fsiQ j yf mQHi expAtUmin18 Ai aQ bQ : ℝ)/(S18N:ℝ)) := by
  by_cases h : yf < j
  · rw [ite_eq_right (Nat.not_le_of_gt h)]
    have hy : uMin.val ≤ ((j-1 : ℕ):ℝ)/(fsiQ:ℝ) := by
      rw [← hyf]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
    have hd := diagS_sound hGRH hfsiQ hq128 haW hbW hb1 hbH4 hb10k _huW hu8 hy hj2
      hmQHi hkeptBd hM_pos haM hMb hper_nn (hper_le h)
    simpa only [profileDiagValue,h,decide_true,Bool.true_and,decide_eq_true_eq] using hd
  · simp only [profileDiagValue,show j ≤ yf by omega,↓reduceIte,h,decide_false,Bool.false_and,
      Bool.false_eq_true,Nat.cast_zero,zero_div,mul_zero,le_refl]

theorem profileBin_normalized_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {isLin : Bool} {fsiQ fsiR N j yf yfR kmax offS mQHi expAtUmin18 : ℕ} {Ai : QuadCoeff4Nat}
    {aQ bQ uMin : RatQ}
    (hfsiQ : 0 < fsiQ) (hq128 : fsiQ ∣ 128)
    (haW : aQ.WF) (hbW : bQ.WF) (hb1 : 1 ≤ bQ.val)
    (hbH4 : isLin = false → harmonicSum 4 ≤ bQ.val) (hb10k : bQ.val ≤ 10001)
    (huW : uMin.WF) (hu8 : 8 ≤ uMin.val)
    (hyf : (yf:ℝ)/(fsiQ:ℝ) = uMin.val) (hj2 : 2 ≤ j)
    (hmQHi : binSurrMass fsiQ j ≤ (mQHi : ℝ) / (S18N : ℝ))
    (hkeptBd : ∀ {u : ℝ} {uLo18 : ℕ}, uMin.val ≤ u → 0 < uLo18 → (uLo18 : ℝ) / (S18N : ℝ) ≤ u →
      keptEnv isLin bQ.val u ≤ (keptBoundNat18 Ai isLin expAtUmin18 uLo18 : ℝ) / (S18N : ℝ))
    {M : ℝ} (hM_pos : 0 < M) (haM : aQ.val ≤ Real.log M) (hMb : Real.log M ≤ bQ.val)
    {perQR : ℕ → ℕ → ℝ} (hper_nn : ∀ q r, 0 ≤ perQR q r)
    (hper_le : yf < j → ∀ q ∈ swBinPrimes fsiQ j, ∀ r ∈ swBinPrimes fsiQ j, q < r →
      (M < (q : ℝ) * (r : ℝ) * (r : ℝ) → perQR q r = 0) ∧
      ((q : ℝ) * (r : ℝ) * (r : ℝ) ≤ M →
        let t := Real.log (M / ((q : ℝ) * (r : ℝ)))
        let ql : RatQ := ⟨(j - 1 : ℤ), fsiQ⟩
        perQR q r ≤ keptEnv isLin bQ.val t -
          if isLin then Real.exp (-(2 * (t - ql.val))) * normPrimePowerReal 1 ql.val
          else (1 / Real.exp t) *
            ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp ql.val))).filter Nat.Prime,
              quadMajorant 4 bQ.val ((p : ℝ) / Real.exp t) / bQ.val))
    (hfsiR : 0 < fsiR) (hyfR : (yfR:ℝ)/(fsiR:ℝ) = uMin.val)
    (hmax : bQ.val - ((j-1:ℕ):ℝ)/(fsiQ:ℝ) ≤ 2*((kmax:ℝ)/(fsiR:ℝ)))
    (hsupport : ∀ q ∈ swBinPrimes fsiQ j, ∀ r ∈ profileRDomain N uMin.val q j yf,
        M < (q:ℝ)*r*r → perQR q r = 0)
    (hoff : ∑ q ∈ swBinPrimes fsiQ j, ∑ m ∈ Finset.Icc (profileRStart fsiQ fsiR j yf yfR) kmax,
        ∑ r ∈ swBinPrimes fsiR m, (1:ℝ)/((q:ℝ)*r)*perQR q r ≤
        binPrimeMass fsiQ j * ((offS:ℝ)/(S18N:ℝ))) :
    let coeff : ℕ := if isLin then 2 else 6
    let norm18 := ((RatQ.ofNat coeff).mul bQ).to18Hi.toNat
    let diag := profileDiagValue isLin fsiQ j yf mQHi expAtUmin18 Ai aQ bQ
    ((coeff:ℝ)*bQ.val) * (∑ q ∈ swBinPrimes fsiQ j, ∑ r ∈ profileRDomain N uMin.val q j yf,
        (1:ℝ)/((q:ℝ)*r)*perQR q r) ≤
      binPrimeMass fsiQ j * ((mulHiN norm18 (diag+offS):ℝ)/(S18N:ℝ)) := by
  intro coeff norm18 diag
  have hd := profileDiagValue_sound hGRH hfsiQ hq128 haW hbW hb1 hbH4 hb10k huW hu8 hyf hj2
    hmQHi hkeptBd hM_pos haM hMb hper_nn hper_le
  have hyfr : 1 ≤ yfR := by
    by_contra! hz
    have h0 : yfR = 0 := by omega
    rw [h0,Nat.cast_zero,zero_div] at hyfR
    linarith only [hu8,hyfR]
  let w := fun q r : ℕ => (1:ℝ)/((q:ℝ)*r)*perQR q r
  have h := profileBin_mass_le_diag_add_off (N:=N) (yf:=yf) hfsiQ hfsiR hj2 hyfr hyfR hu8 hMb hmax w
    (fun q r => mul_nonneg (by positivity) (hper_nn q r))
    (fun q hq r hr hm => by simp only [w,hsupport q hq r hr hm,mul_zero])
  have hsum := h.trans (add_le_add hd hoff)
  have hS := S18N_real_pos
  have hcoeff : 0 ≤ (coeff:ℝ)*bQ.val := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hb1])
  have hnorm : (coeff:ℝ)*bQ.val ≤ (norm18:ℝ)/S18N := by
    let t := (RatQ.ofNat coeff).mul bQ
    have hT := RatQ.le_to18Hi (RatQ.mul_wf (RatQ.ofNat coeff) bQ)
    rw [RatQ.mul_val (RatQ.ofNat_wf _) hbW,RatQ.ofNat_val] at hT
    change _ ≤ (t.to18Hi:ℝ)/(SW18:ℝ) at hT
    have hnn : 0 ≤ t.to18Hi := by
      have hr := (le_div_iff₀ SW18_real_pos).mp (hcoeff.trans hT)
      rw [zero_mul] at hr
      exact_mod_cast hr
    rw [S18N_real_eq]
    change _ ≤ (t.to18Hi.toNat:ℝ)/(SW18:ℝ)
    rwa [show (t.to18Hi.toNat:ℝ) = (t.to18Hi:ℝ) by exact_mod_cast Int.toNat_of_nonneg hnn]
  have hmass : 0 ≤ binPrimeMass fsiQ j := Finset.sum_nonneg fun _ _ => by positivity
  have hval := mulHiN_sound hcoeff (div_nonneg (Nat.cast_nonneg (diag+offS)) hS.le) hnorm le_rfl
  apply (mul_le_mul_of_nonneg_left hsum hcoeff).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hval hmass)
  change ((coeff:ℝ)*bQ.val) * (binPrimeMass fsiQ j * ((diag:ℝ)/S18N) +
      binPrimeMass fsiQ j * ((offS:ℝ)/S18N)) ≤ _
  apply le_of_eq
  push_cast
  ring

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
