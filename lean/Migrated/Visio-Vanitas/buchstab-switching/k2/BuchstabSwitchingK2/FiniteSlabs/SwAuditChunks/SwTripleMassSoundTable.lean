import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundTableA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `buildRTable` Loops (`SwTripleMassSoundTable`, Sections 4.6–4.7)

Re-exports `SwTripleMassSoundTableA` (Sections 0–4.5) and `SwTripleMassSoundMoments`,
and proves the linear/quad loop invariants (`buildRTableLinLoop_spec`,
`buildRTableQuadLoop_spec`, including `.quad` analytic envelopes) and top-level `buildRTable_spec`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

noncomputable section

private lemma mulHiN_comm (a b : ℕ) : mulHiN a b = mulHiN b a := by
  unfold mulHiN; rw [Nat.mul_comm]

private lemma mulLoN_comm (a b : ℕ) : mulLoN a b = mulLoN b a := by
  unfold mulLoN; rw [Nat.mul_comm]

/-! ### 4.6 Linear Loop Invariant (`buildRTableLinLoop_spec`) -/

private def flNatOf (fsiR rNum eHalf e2N : ℕ) : ℕ :=
  let invRLo := (fsiR * S18N) / rNum
  let invR2Lo := mulLoN invRLo invRLo
  let invR3Lo := mulLoN invR2Lo invRLo
  let errL := mulHiN (ceilDivN (rNum * S18N) (15 * fsiR)) eHalf + 8000000 * e2N
  (invRLo / 2 + invR2Lo / 4 + invR3Lo / 4) - errL

private lemma stepRRowLin_mono_block_bdy
    {fsiR bIdx eH1 e2N1 eH2 e2N2 : ℕ}
    (hfsi : 0 < fsiR) (hfsi128 : fsiR ≤ 128) (hb10 : 10 ≤ bIdx) (hb5k : bIdx ≤ 5000)
    (heH1_lo : Real.exp (-(((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) ≤ (eH1 : ℝ) / (S18N : ℝ))
    (he2N1_lo : Real.exp (-(2 * (((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) ≤ (e2N1 : ℝ) / (S18N : ℝ))
    (heH2 : (eH2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13)
    (he2N2 : (e2N2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * (((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ)))) + 1 / (10 : ℝ) ^ 14)
    (v : ℝ) :
    Real.exp (-(2 * (v - 2 * (((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ))))) *
        ((flNatOf fsiR (2 * bIdx * fsiR - 1) eH1 e2N1 : ℝ) / (S18N : ℝ)) ≤
      Real.exp (-(2 * (v - 2 * (((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ))))) *
        ((flNatOf fsiR (2 * bIdx * fsiR) eH2 e2N2 : ℝ) / (S18N : ℝ)) := by
  have hbdy := rem_lin_block_boundary_mono hfsi hfsi128 hb10 hb5k heH1_lo he2N1_lo heH2 he2N2
  dsimp only at hbdy
  have hfsiR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsi
  have hexp : Real.exp (-(2 * (v - 2 * (((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ))))) * Real.exp (4 * (1 / (fsiR : ℝ))) =
      Real.exp (-(2 * (v - 2 * (((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ))))) := by
    rw [← Real.exp_add]; congr 1
    rw [Nat.cast_sub (show 1 ≤ 2 * bIdx * fsiR by nlinarith)]; push_cast
    field_simp [hfsiR.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left hbdy (Real.exp_pos (-(2 * (v - 2 * (((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)))))).le
  rw [← mul_assoc, hexp] at hmul
  exact hmul

private lemma stepRRowQuad_mono_block_bdy
    {fsiR bIdx eH1 eM8_1 eH2 eM8_2 : ℕ}
    (hfsi : 0 < fsiR) (hfsi128 : fsiR ≤ 128) (hb10 : 10 ≤ bIdx) (hb5k : bIdx ≤ 5000)
    (heH1_lo : Real.exp (-(((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) ≤ (eH1 : ℝ) / (S18N : ℝ))
    (heH1_hi : (eH1 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13)
    (heM1_lo : Real.exp (-((((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) ≤ (eM8_1 : ℝ) / (S18N : ℝ))
    (heM1_hi : (eM8_1 : ℝ) / (S18N : ℝ) ≤ Real.exp (-((((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) + 1 / (10 : ℝ) ^ 12)
    (heH2_hi : (eH2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13)
    (heM2_hi : (eM8_2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-((((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) + 1 / (10 : ℝ) ^ 12)
    {v : ℝ} (hv : 2 * (((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ)) ≤ v) :
    let rN1 := 2 * bIdx * fsiR - 1
    let rN2 := 2 * bIdx * fsiR
    let q1 := quadRemEffPair (normPrimePowerNat18 rN1 fsiR 1 eH1 (mulHiN eM8_1 eM8_1)).1
                             (normPrimePowerNat18 rN1 fsiR 2 eH1 (mulHiN (mulHiN eM8_1 eM8_1) eM8_1)).2
    let q2 := quadRemEffPair (normPrimePowerNat18 rN2 fsiR 1 eH2 (mulHiN eM8_2 eM8_2)).1
                             (normPrimePowerNat18 rN2 fsiR 2 eH2 (mulHiN (mulHiN eM8_2 eM8_2) eM8_2)).2
    Real.exp (-(2 * (v - 2 * ((rN1 : ℝ) / (fsiR : ℝ))))) * ((q1.1 : ℝ) / (S18N : ℝ)) -
      Real.exp (-(3 * (v - 2 * ((rN1 : ℝ) / (fsiR : ℝ))))) * ((q1.2 : ℝ) / (S18N : ℝ)) ≤
    Real.exp (-(2 * (v - 2 * ((rN2 : ℝ) / (fsiR : ℝ))))) * ((q2.1 : ℝ) / (S18N : ℝ)) -
      Real.exp (-(3 * (v - 2 * ((rN2 : ℝ) / (fsiR : ℝ))))) * ((q2.2 : ℝ) / (S18N : ℝ)) := by
  intro rN1 rN2 q1 q2
  have hfsiR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsi
  have hr1_19 : (19 : ℝ) ≤ (rN1 : ℝ) / (fsiR : ℝ) := by
    rw [le_div_iff₀ hfsiR]; exact_mod_cast (show 19 * fsiR ≤ 2 * bIdx * fsiR - 1 by have : 20 * fsiR ≤ 2 * bIdx * fsiR := (by nlinarith); lia)
  have hr2_19 : (19 : ℝ) ≤ (rN2 : ℝ) / (fsiR : ℝ) := by
    rw [le_div_iff₀ hfsiR]; exact_mod_cast (show 19 * fsiR ≤ 2 * bIdx * fsiR by nlinarith)
  have hm1_hi := em8_pow2_pow3_tight hr1_19 heM1_hi
  have hm2_hi := em8_pow2_pow3_tight hr2_19 heM2_hi
  have heM21_lo : Real.exp (-(2 * ((rN1 : ℝ) / (fsiR : ℝ) - 8))) ≤ (mulHiN eM8_1 eM8_1 : ℝ) / (S18N : ℝ) := by
    have h := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le heM1_lo heM1_lo
    rwa [← Real.exp_add, show -((rN1 : ℝ) / (fsiR : ℝ) - 8) + -((rN1 : ℝ) / (fsiR : ℝ) - 8) =
        -(2 * ((rN1 : ℝ) / (fsiR : ℝ) - 8)) by ring] at h
  have heM31_lo : Real.exp (-(3 * ((rN1 : ℝ) / (fsiR : ℝ) - 8))) ≤ (mulHiN (mulHiN eM8_1 eM8_1) eM8_1 : ℝ) / (S18N : ℝ) := by
    have h := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le heM21_lo heM1_lo
    rwa [← Real.exp_add, show -(2 * ((rN1 : ℝ) / (fsiR : ℝ) - 8)) + -((rN1 : ℝ) / (fsiR : ℝ) - 8) =
        -(3 * ((rN1 : ℝ) / (fsiR : ℝ) - 8)) by ring] at h
  obtain ⟨h32_1, h32_2, ht0, ht1⟩ := rem_quad_block_boundary_mono hfsi hfsi128 hb10 hb5k
    heH1_hi hm1_hi.1 hm1_hi.2 heH2_hi hm2_hi.1 hm2_hi.2 heH1_lo heM21_lo heM31_lo
  have hq1_eq : q1 = ((normPrimePowerNat18 rN1 fsiR 1 eH1 (mulHiN eM8_1 eM8_1)).1,
      (normPrimePowerNat18 rN1 fsiR 2 eH1 (mulHiN (mulHiN eM8_1 eM8_1) eM8_1)).2) := by
    dsimp only [q1, rN1, quadRemEffPair]; simp only [h32_1, ↓reduceIte]
  have hq2_eq : q2 = ((normPrimePowerNat18 rN2 fsiR 1 eH2 (mulHiN eM8_2 eM8_2)).1,
      (normPrimePowerNat18 rN2 fsiR 2 eH2 (mulHiN (mulHiN eM8_2 eM8_2) eM8_2)).2) := by
    dsimp only [q2, rN2, quadRemEffPair]; simp only [h32_2, ↓reduceIte]
  rw [hq1_eq, hq2_eq]; dsimp only
  set h : ℝ := 1 / (fsiR : ℝ)
  set t : ℝ := Real.exp (-(v - 2 * ((rN2 : ℝ) / (fsiR : ℝ))))
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_le1 : t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hconv : ((normPrimePowerNat18 rN1 fsiR 1 eH1 (mulHiN eM8_1 eM8_1)).1 : ℝ) / (S18N : ℝ) -
      t * (Real.exp (-(2 * h)) * (((normPrimePowerNat18 rN1 fsiR 2 eH1 (mulHiN (mulHiN eM8_1 eM8_1) eM8_1)).2 : ℝ) / (S18N : ℝ))) ≤
      Real.exp (4 * h) * (((normPrimePowerNat18 rN2 fsiR 1 eH2 (mulHiN eM8_2 eM8_2)).1 : ℝ) / (S18N : ℝ) -
        t * (((normPrimePowerNat18 rN2 fsiR 2 eH2 (mulHiN (mulHiN eM8_2 eM8_2) eM8_2)).2 : ℝ) / (S18N : ℝ))) := by
    have h0' := mul_le_mul_of_nonneg_left ht0 (show 0 ≤ 1 - t by linarith)
    have h1' := mul_le_mul_of_nonneg_left ht1 ht_pos.le
    nlinarith only [h0', h1']
  have hfac : 0 ≤ t ^ 2 * Real.exp (-(4 * h)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hconv hfac
  have hr_diff : (rN2 : ℝ) / (fsiR : ℝ) - (rN1 : ℝ) / (fsiR : ℝ) = h := by
    dsimp [rN1, rN2, h]; rw [Nat.cast_sub (show 1 ≤ 2 * bIdx * fsiR by nlinarith)]
    push_cast; field_simp [hfsiR.ne']; ring
  have he2_1 : t ^ 2 * Real.exp (-(4 * h)) = Real.exp (-(2 * (v - 2 * ((rN1 : ℝ) / (fsiR : ℝ))))) := by
    dsimp [t]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hr_diff]
  have he3_1 : t ^ 2 * Real.exp (-(4 * h)) * (t * Real.exp (-(2 * h))) =
      Real.exp (-(3 * (v - 2 * ((rN1 : ℝ) / (fsiR : ℝ))))) := by
    dsimp [t]; rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hr_diff]
  have he2_2 : t ^ 2 * Real.exp (-(4 * h)) * Real.exp (4 * h) =
      Real.exp (-(2 * (v - 2 * ((rN2 : ℝ) / (fsiR : ℝ))))) := by
    dsimp [t]; rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he3_2 : t ^ 2 * Real.exp (-(4 * h)) * Real.exp (4 * h) * t =
      Real.exp (-(3 * (v - 2 * ((rN2 : ℝ) / (fsiR : ℝ))))) := by
    dsimp [t]; rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hLHS : t ^ 2 * Real.exp (-(4 * h)) *
      (((normPrimePowerNat18 rN1 fsiR 1 eH1 (mulHiN eM8_1 eM8_1)).1 : ℝ) / (S18N : ℝ) -
        t * (Real.exp (-(2 * h)) * (((normPrimePowerNat18 rN1 fsiR 2 eH1 (mulHiN (mulHiN eM8_1 eM8_1) eM8_1)).2 : ℝ) / (S18N : ℝ)))) =
      Real.exp (-(2 * (v - 2 * ((rN1 : ℝ) / (fsiR : ℝ))))) *
        (((normPrimePowerNat18 rN1 fsiR 1 eH1 (mulHiN eM8_1 eM8_1)).1 : ℝ) / (S18N : ℝ)) -
      Real.exp (-(3 * (v - 2 * ((rN1 : ℝ) / (fsiR : ℝ))))) *
        (((normPrimePowerNat18 rN1 fsiR 2 eH1 (mulHiN (mulHiN eM8_1 eM8_1) eM8_1)).2 : ℝ) / (S18N : ℝ)) := by
    rw [mul_sub, ← mul_assoc t, ← mul_assoc (t ^ 2 * Real.exp (-(4 * h))), he3_1, he2_1]
  have hRHS : t ^ 2 * Real.exp (-(4 * h)) *
      (Real.exp (4 * h) * (((normPrimePowerNat18 rN2 fsiR 1 eH2 (mulHiN eM8_2 eM8_2)).1 : ℝ) / (S18N : ℝ) -
        t * (((normPrimePowerNat18 rN2 fsiR 2 eH2 (mulHiN (mulHiN eM8_2 eM8_2) eM8_2)).2 : ℝ) / (S18N : ℝ)))) =
      Real.exp (-(2 * (v - 2 * ((rN2 : ℝ) / (fsiR : ℝ))))) *
        (((normPrimePowerNat18 rN2 fsiR 1 eH2 (mulHiN eM8_2 eM8_2)).1 : ℝ) / (S18N : ℝ)) -
      Real.exp (-(3 * (v - 2 * ((rN2 : ℝ) / (fsiR : ℝ))))) *
        (((normPrimePowerNat18 rN2 fsiR 2 eH2 (mulHiN (mulHiN eM8_2 eM8_2) eM8_2)).2 : ℝ) / (S18N : ℝ)) := by
    rw [← mul_assoc, mul_sub, he2_2, ← mul_assoc, mul_comm (Real.exp _), ← he2_2, he3_2]
  linarith only [hmul, hLHS, hRHS]

private lemma stepRRowLin_k_ok (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi snHalfHi snHalfLo sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi : ℕ) (monoOk : Bool) :
    (stepRRowLin inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi monoOk).1.k = k := by
  dsimp only [stepRRowLin]

private lemma stepRRowLin_mono_false (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi snHalfHi snHalfLo sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi : ℕ) :
    (stepRRowLin inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi false).2.2.2.2.2.2.2 = false := by
  dsimp only [stepRRowLin]
  simp only [Bool.false_and, ite_self]

private lemma stepRRowLin_fields (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi snHalfHi snHalfLo sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi : ℕ)
    (row : RRow) (n4L n4H nHN nHK n2N g1H : ℕ) (mOk : Bool)
    (hsr : stepRRowLin inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi true =
      (row, n4L, n4H, nHN, nHK, n2N, g1H, mOk)) :
    let (mLo, mHi) := gridBinMassBoundsN inv128 fsiR k
    let dk := k - kStart
    let t1H := ceilDivN (dk * S18N) tDen; let t1L := (dk * S18N) / tDen
    let t2H := mulHiN t1H t1H; let t2L := mulLoN t1L t1L
    let t3H := mulHiN t2H t1H; let t3L := mulLoN t2L t1L
    let t4H := mulHiN t3H t1H; let t4L := mulLoN t3L t1L
    let t5H := mulHiN t4H t1H; let t5L := mulLoN t4L t1L
    let t6H := mulHiN t5H t1H; let t6L := mulLoN t5L t1L
    let bIdx := (k - 1) / blkSize
    let isNewBlk := (k == kStart) || (bIdx != prevBlk)
    let cur4Lo := if isNewBlk then (if k == kStart then e4Lo else S18N) else e4Lo
    let cur4Hi := if isNewBlk then (if k == kStart then e4Hi else S18N) else e4Hi
    let rNum := k - 1
    let invRLo := (fsiR * S18N) / rNum; let invRHi := ceilDivN (fsiR * S18N) rNum
    let invR2Lo := mulLoN invRLo invRLo; let invR2Hi := mulHiN invRHi invRHi
    let invR3Lo := mulLoN invR2Lo invRLo; let invR3Hi := mulHiN invR2Hi invRHi
    let errL := mulHiN (ceilDivN (rNum * S18N) (15 * fsiR)) eHalfN + 8000000 * e2N
    let kl := ceilDivN invRHi 2 + ceilDivN invR2Hi 4 + ceilDivN (13 * invR3Hi) 40 + errL
    let fl := (invRLo / 2 + invR2Lo / 4 + invR3Lo / 4) - errL
    let g1Lo := mulLoN cur4Lo fl; let g1Hi := mulHiN cur4Hi fl
    row = ⟨k, prev.pk0 + mulHiN mHi kl, 0, 0, 0, 0,
      ⟨prev.pmH.p0 + mHi, prev.pmH.p1 + mulHiN mHi t1H, prev.pmH.p2 + mulHiN mHi t2H,
       prev.pmH.p3 + mulHiN mHi t3H, prev.pmH.p4 + mulHiN mHi t4H, prev.pmH.p5 + mulHiN mHi t5H,
       prev.pmH.p6 + mulHiN mHi t6H⟩,
      ⟨prev.pmL.p0 + mLo, prev.pmL.p1 + mulLoN mLo t1L, prev.pmL.p2 + mulLoN mLo t2L,
       prev.pmL.p3 + mulLoN mLo t3L, prev.pmL.p4 + mulLoN mLo t4L, prev.pmL.p5 + mulLoN mLo t5L,
       prev.pmL.p6 + mulLoN mLo t6L⟩,
      (if isNewBlk then 0 else prev.pr1B) + mulLoN mLo g1Lo, 0, fl, 0, eHalfKLo⟩ ∧
    n4L = mulLoN cur4Lo s4Lo ∧ n4H = mulHiN cur4Hi s4Hi ∧
    nHN = mulHiN eHalfN snHalfHi ∧ nHK = mulLoN eHalfKLo snHalfLo ∧ n2N = mulHiN e2N sn2Hi ∧
    g1H = g1Hi ∧
    (mOk = true → isNewBlk = false → 19 * fsiR < k → prevG1Hi ≤ g1Lo) := by
  dsimp only [stepRRowLin] at hsr
  cases hsr
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro hmOk hnb h19
  have hcond : (!((k == kStart) || ((k - 1) / blkSize != prevBlk)) && decide (k > 19 * fsiR)) = true := by
    simp only [hnb, Bool.not_false, Bool.true_and, gt_iff_lt, h19, decide_true]
  simp only [hcond, ↓reduceIte, Bool.true_and, decide_eq_true_eq] at hmOk
  exact hmOk

-- Generalized `stepRRowQuad` abstracting `normPrimePowerNat18` as a parameter `npp` while
-- matching `SwTripleMassCore.stepRRowQuad`'s compiled matchers structurally so the kernel never
-- unfolds `whnf (x + S18N)` ($10^{18}$ unary `Nat.add` steps) on symbolic `b1I`.
set_option linter.auxLemma false in
private def stepRRowQuadGen
    (npp : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
    (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (prevG1Hi prevG2Hi prevG2Lo : ℕ) (monoOk : Bool) :
    RRow × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × Bool) :=
  stepRRowLin.match_3 (fun _ => _) (gridBinMassBoundsN inv128 fsiR k) fun mLo mHi =>
  let dk := k - kStart
  let t1H := ceilDivN (dk * S18N) tDen
  let t1L := (dk * S18N) / tDen
  let t2H := mulHiN t1H t1H; let t2L := mulLoN t1L t1L
  let t3H := mulHiN t2H t1H; let t3L := mulLoN t2L t1L
  let t4H := mulHiN t3H t1H; let t4L := mulLoN t3L t1L
  let t5H := mulHiN t4H t1H; let t5L := mulLoN t4L t1L
  let t6H := mulHiN t5H t1H; let t6L := mulLoN t5L t1L
  stepRRowLin.match_1 (fun _ => _) prev.pmH fun h0 h1 h2 h3 h4 h5 h6 =>
  stepRRowLin.match_1 (fun _ => _) prev.pmL fun l0 l1 l2 l3 l4 l5 l6 =>
  let pmH' : Pm7 := ⟨h0 + mHi, h1 + mulHiN mHi t1H, h2 + mulHiN mHi t2H, h3 + mulHiN mHi t3H,
    h4 + mulHiN mHi t4H, h5 + mulHiN mHi t5H, h6 + mulHiN mHi t6H⟩
  let pmL' : Pm7 := ⟨l0 + mLo, l1 + mulLoN mLo t1L, l2 + mulLoN mLo t2L, l3 + mulLoN mLo t3L,
    l4 + mulLoN mLo t4L, l5 + mulLoN mLo t5L, l6 + mulLoN mLo t6L⟩
  let bIdx := (k - 1) / blkSize
  let isNewBlk := (k == kStart) || (bIdx != prevBlk)
  let cur4Lo := if isNewBlk then (if k == kStart then e4Lo else S18N) else e4Lo
  let cur4Hi := if isNewBlk then (if k == kStart then e4Hi else S18N) else e4Hi
  let cur6Lo := if isNewBlk then (if k == kStart then e6Lo else S18N) else e6Lo
  let cur6Hi := if isNewBlk then (if k == kStart then e6Hi else S18N) else e6Hi
  let cur2NegHi := if isNewBlk then (if k == kStart then e2NegHi else S18N) else e2NegHi
  let rNum := k - 1
  let em2 := mulHiN eM8 eM8
  let em3 := mulHiN em2 eM8
  let em4 := mulHiN em3 eM8
  let em5 := mulHiN em4 eM8
  let em6 := mulHiN em5 eM8
  let em7 := mulHiN em6 eM8
  let p1 := npp rNum fsiR 1 eHalfN em2
  let p2 := npp rNum fsiR 2 eHalfN em3
  let p3 := npp rNum fsiR 3 eHalfN em4
  let p4 := npp rNum fsiR 4 eHalfN em5
  let p5 := npp rNum fsiR 5 eHalfN em6
  let p6 := npp rNum fsiR 6 eHalfN em7
  let b0 := p1.2 - p2.1
  let b1I : ℤ :=
    ((p3.2 : ℤ) - (p2.1 : ℤ)) +
    ceilDivS ((p4.2 : ℤ) - (p3.1 : ℤ)) 2 +
    ceilDivS ((p5.2 : ℤ) - (p4.1 : ℤ)) 3 +
    ceilDivS ((p6.2 : ℤ) - (p5.1 : ℤ)) 4
  stepRRowLin.match_3 (fun _ => _)
    (absInt.match_1 (fun _ => ℕ × ℕ) b1I
      (fun v => (prev.pk1Pos + mulHiN mHi v, prev.pk1Neg))
      (fun v => (prev.pk1Pos, prev.pk1Neg + mulLoN mLo (v + 1))))
    fun pk1P' pk1N' =>
  stepRRowLin.match_3 (fun _ => _)
    (if 3 * p2.2 ≤ 2 * p1.1 then (p1.1, p2.2)
     else if 19 * p2.2 ≤ 15 * p1.1 && 0 < p2.2 then
       let d := 3 * p2.2 - 2 * p1.1
       let dip := ceilDivN (d * d * (3 * p2.2 + p1.1)) (27 * p2.2 * p2.2)
       (p1.1 - ceilDivN (9 * dip) 4, p2.2)
     else if p2.2 ≤ p1.1 then (3 * (p1.1 - p2.2), 2 * (p1.1 - p2.2))
     else (0, 0))
    fun p1Eff p2Eff =>
  let g1Lo := mulLoN cur4Lo p1Eff
  let g1Hi := mulHiN cur4Hi p1Eff
  let g2Lo := mulLoN cur6Lo p2Eff
  let g2Hi := mulHiN cur6Hi p2Eff
  let mOk :=
    if !isNewBlk && k > 19 * fsiR then
      monoOk && decide (prevG1Hi ≤ g1Lo) && decide (prevG2Hi ≤ g2Lo) &&
        decide (mulHiN cur2NegHi (g2Hi - prevG2Lo) ≤ g1Lo - prevG1Hi)
    else monoOk
  let basePr1 := if isNewBlk then 0 else prev.pr1B
  let basePr2 := if isNewBlk then 0 else prev.pr2B
  let rhLo18 := (k * S18N) / fsiR
  let row : RRow := ⟨k, prev.pk0 + mulHiN mHi b0, pk1P', pk1N',
    prev.pe0 + mulHiN mHi ehHi, prev.pe1 + mulLoN mLo (mulLoN rhLo18 ehLo),
    pmH', pmL', basePr1 + mulLoN mLo g1Lo, basePr2 + mulHiN mHi g2Hi,
    p1Eff, p2Eff, eHalfKLo⟩
  (row,
   (mulLoN cur4Lo s4Lo, mulHiN cur4Hi s4Hi, mulLoN cur6Lo s6Lo, mulHiN cur6Hi s6Hi,
    mulHiN cur2NegHi sn2Hi, mulLoN ehLo shLo, mulHiN ehHi shHi,
    mulHiN eHalfN snHalfHi, mulLoN eHalfKLo snHalfLo, mulHiN eM8 sn1Hi),
   (g1Hi, g2Hi, g2Lo, mOk))

private theorem stepRRowQuad_eq_gen
    (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (prevG1Hi prevG2Hi prevG2Lo : ℕ) (monoOk : Bool) :
    stepRRowQuad inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      prevG1Hi prevG2Hi prevG2Lo monoOk =
    stepRRowQuadGen normPrimePowerNat18 inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      prevG1Hi prevG2Hi prevG2Lo monoOk := rfl

private lemma stepRRowQuadGen_k_ok
    (npp : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
    (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (prevG1Hi prevG2Hi prevG2Lo : ℕ) (monoOk : Bool) :
    (stepRRowQuadGen npp inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      prevG1Hi prevG2Hi prevG2Lo monoOk).1.k = k := by
  unfold stepRRowQuadGen; rfl

private lemma stepRRowQuad_k_ok
    (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (prevG1Hi prevG2Hi prevG2Lo : ℕ) (monoOk : Bool) :
    (stepRRowQuad inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      prevG1Hi prevG2Hi prevG2Lo monoOk).1.k = k := by
  rw [stepRRowQuad_eq_gen]
  exact stepRRowQuadGen_k_ok normPrimePowerNat18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma stepRRowQuadGen_mono_false
    (npp : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
    (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (prevG1Hi prevG2Hi prevG2Lo : ℕ) :
    (stepRRowQuadGen npp inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      prevG1Hi prevG2Hi prevG2Lo false).2.2.2.2.2 = false := by
  unfold stepRRowQuadGen
  dsimp only
  simp only [Bool.false_and, ite_self]

private lemma stepRRowQuad_mono_false
    (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (prevG1Hi prevG2Hi prevG2Lo : ℕ) :
    (stepRRowQuad inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      prevG1Hi prevG2Hi prevG2Lo false).2.2.2.2.2 = false := by
  rw [stepRRowQuad_eq_gen]
  exact stepRRowQuadGen_mono_false normPrimePowerNat18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma stepRRowQuadGen_fields
    (npp : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
    (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (prevG1Hi prevG2Hi prevG2Lo : ℕ)
    (row : RRow)
    (n4L n4H n6L n6H n2NH nehL nehH nHN nHK nM8 g1H g2H g2L : ℕ) (mOk : Bool)
    (hsr : stepRRowQuadGen npp inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      prevG1Hi prevG2Hi prevG2Lo true =
      (row, (n4L, n4H, n6L, n6H, n2NH, nehL, nehH, nHN, nHK, nM8), (g1H, g2H, g2L, mOk))) :
    let (mLo, mHi) := gridBinMassBoundsN inv128 fsiR k
    let dk := k - kStart
    let t1H := ceilDivN (dk * S18N) tDen; let t1L := (dk * S18N) / tDen
    let t2H := mulHiN t1H t1H; let t2L := mulLoN t1L t1L
    let t3H := mulHiN t2H t1H; let t3L := mulLoN t2L t1L
    let t4H := mulHiN t3H t1H; let t4L := mulLoN t3L t1L
    let t5H := mulHiN t4H t1H; let t5L := mulLoN t4L t1L
    let t6H := mulHiN t5H t1H; let t6L := mulLoN t5L t1L
    let bIdx := (k - 1) / blkSize
    let isNewBlk := (k == kStart) || (bIdx != prevBlk)
    let cur4Lo := if isNewBlk then (if k == kStart then e4Lo else S18N) else e4Lo
    let cur4Hi := if isNewBlk then (if k == kStart then e4Hi else S18N) else e4Hi
    let cur6Lo := if isNewBlk then (if k == kStart then e6Lo else S18N) else e6Lo
    let cur6Hi := if isNewBlk then (if k == kStart then e6Hi else S18N) else e6Hi
    let cur2NegHi := if isNewBlk then (if k == kStart then e2NegHi else S18N) else e2NegHi
    let rNum := k - 1
    let em2 := mulHiN eM8 eM8
    let em3 := mulHiN em2 eM8
    let em4 := mulHiN em3 eM8
    let em5 := mulHiN em4 eM8
    let em6 := mulHiN em5 eM8
    let em7 := mulHiN em6 eM8
    let p1 := npp rNum fsiR 1 eHalfN em2
    let p2 := npp rNum fsiR 2 eHalfN em3
    let p3 := npp rNum fsiR 3 eHalfN em4
    let p4 := npp rNum fsiR 4 eHalfN em5
    let p5 := npp rNum fsiR 5 eHalfN em6
    let p6 := npp rNum fsiR 6 eHalfN em7
    let b0 := p1.2 - p2.1
    let b1I : ℤ :=
      ((p3.2 : ℤ) - (p2.1 : ℤ)) +
      ceilDivS ((p4.2 : ℤ) - (p3.1 : ℤ)) 2 +
      ceilDivS ((p5.2 : ℤ) - (p4.1 : ℤ)) 3 +
      ceilDivS ((p6.2 : ℤ) - (p5.1 : ℤ)) 4
    let pk1Pair :=
      match b1I with
      | .ofNat v => (prev.pk1Pos + mulHiN mHi v, prev.pk1Neg)
      | .negSucc v => (prev.pk1Pos, prev.pk1Neg + mulLoN mLo (v + 1))
    let qEff := quadRemEffPair p1.1 p2.2
    let g1Lo := mulLoN cur4Lo qEff.1; let g1Hi := mulHiN cur4Hi qEff.1
    let g2Lo := mulLoN cur6Lo qEff.2; let g2Hi := mulHiN cur6Hi qEff.2
    let rhLo18 := (k * S18N) / fsiR
    row = ⟨k, prev.pk0 + mulHiN mHi b0, pk1Pair.1, pk1Pair.2,
      prev.pe0 + mulHiN mHi ehHi, prev.pe1 + mulLoN mLo (mulLoN rhLo18 ehLo),
      ⟨prev.pmH.p0 + mHi, prev.pmH.p1 + mulHiN mHi t1H, prev.pmH.p2 + mulHiN mHi t2H,
       prev.pmH.p3 + mulHiN mHi t3H, prev.pmH.p4 + mulHiN mHi t4H, prev.pmH.p5 + mulHiN mHi t5H,
       prev.pmH.p6 + mulHiN mHi t6H⟩,
      ⟨prev.pmL.p0 + mLo, prev.pmL.p1 + mulLoN mLo t1L, prev.pmL.p2 + mulLoN mLo t2L,
       prev.pmL.p3 + mulLoN mLo t3L, prev.pmL.p4 + mulLoN mLo t4L, prev.pmL.p5 + mulLoN mLo t5L,
       prev.pmL.p6 + mulLoN mLo t6L⟩,
      (if isNewBlk then 0 else prev.pr1B) + mulLoN mLo g1Lo,
      (if isNewBlk then 0 else prev.pr2B) + mulHiN mHi g2Hi,
      qEff.1, qEff.2, eHalfKLo⟩ ∧
    n4L = mulLoN cur4Lo s4Lo ∧ n4H = mulHiN cur4Hi s4Hi ∧
    n6L = mulLoN cur6Lo s6Lo ∧ n6H = mulHiN cur6Hi s6Hi ∧
    n2NH = mulHiN cur2NegHi sn2Hi ∧ nehL = mulLoN ehLo shLo ∧ nehH = mulHiN ehHi shHi ∧
    nHN = mulHiN eHalfN snHalfHi ∧ nHK = mulLoN eHalfKLo snHalfLo ∧ nM8 = mulHiN eM8 sn1Hi ∧
    g1H = g1Hi ∧ g2H = g2Hi ∧ g2L = g2Lo ∧
    (mOk = true → isNewBlk = false → 19 * fsiR < k →
      prevG1Hi ≤ g1Lo ∧ prevG2Hi ≤ g2Lo ∧ mulHiN cur2NegHi (g2Hi - prevG2Lo) ≤ g1Lo - prevG1Hi) := by
  dsimp only [stepRRowQuadGen] at hsr
  cases hsr
  dsimp only [quadRemEffPair]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro hmOk hnb h19
  have hcond : (!((k == kStart) || ((k - 1) / blkSize != prevBlk)) && decide (k > 19 * fsiR)) = true := by
    simp only [hnb, Bool.not_false, Bool.true_and, gt_iff_lt, h19, decide_true]
  simp only [hcond, ↓reduceIte] at hmOk
  have h1 := (Bool.and_eq_true _ _).mp hmOk
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  exact ⟨of_decide_eq_true h3.2, of_decide_eq_true h2.2, of_decide_eq_true h1.2⟩

private lemma stepRRowQuad_fields
    (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (prevG1Hi prevG2Hi prevG2Lo : ℕ)
    (row : RRow)
    (n4L n4H n6L n6H n2NH nehL nehH nHN nHK nM8 g1H g2H g2L : ℕ) (mOk : Bool)
    (hsr : stepRRowQuad inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      prevG1Hi prevG2Hi prevG2Lo true =
      (row, (n4L, n4H, n6L, n6H, n2NH, nehL, nehH, nHN, nHK, nM8), (g1H, g2H, g2L, mOk))) :
    let (mLo, mHi) := gridBinMassBoundsN inv128 fsiR k
    let dk := k - kStart
    let t1H := ceilDivN (dk * S18N) tDen; let t1L := (dk * S18N) / tDen
    let t2H := mulHiN t1H t1H; let t2L := mulLoN t1L t1L
    let t3H := mulHiN t2H t1H; let t3L := mulLoN t2L t1L
    let t4H := mulHiN t3H t1H; let t4L := mulLoN t3L t1L
    let t5H := mulHiN t4H t1H; let t5L := mulLoN t4L t1L
    let t6H := mulHiN t5H t1H; let t6L := mulLoN t5L t1L
    let bIdx := (k - 1) / blkSize
    let isNewBlk := (k == kStart) || (bIdx != prevBlk)
    let cur4Lo := if isNewBlk then (if k == kStart then e4Lo else S18N) else e4Lo
    let cur4Hi := if isNewBlk then (if k == kStart then e4Hi else S18N) else e4Hi
    let cur6Lo := if isNewBlk then (if k == kStart then e6Lo else S18N) else e6Lo
    let cur6Hi := if isNewBlk then (if k == kStart then e6Hi else S18N) else e6Hi
    let cur2NegHi := if isNewBlk then (if k == kStart then e2NegHi else S18N) else e2NegHi
    let rNum := k - 1
    let em2 := mulHiN eM8 eM8
    let em3 := mulHiN em2 eM8
    let em4 := mulHiN em3 eM8
    let em5 := mulHiN em4 eM8
    let em6 := mulHiN em5 eM8
    let em7 := mulHiN em6 eM8
    let p1 := normPrimePowerNat18 rNum fsiR 1 eHalfN em2
    let p2 := normPrimePowerNat18 rNum fsiR 2 eHalfN em3
    let p3 := normPrimePowerNat18 rNum fsiR 3 eHalfN em4
    let p4 := normPrimePowerNat18 rNum fsiR 4 eHalfN em5
    let p5 := normPrimePowerNat18 rNum fsiR 5 eHalfN em6
    let p6 := normPrimePowerNat18 rNum fsiR 6 eHalfN em7
    let b0 := p1.2 - p2.1
    let b1I : ℤ :=
      ((p3.2 : ℤ) - (p2.1 : ℤ)) +
      ceilDivS ((p4.2 : ℤ) - (p3.1 : ℤ)) 2 +
      ceilDivS ((p5.2 : ℤ) - (p4.1 : ℤ)) 3 +
      ceilDivS ((p6.2 : ℤ) - (p5.1 : ℤ)) 4
    let pk1Pair :=
      match b1I with
      | .ofNat v => (prev.pk1Pos + mulHiN mHi v, prev.pk1Neg)
      | .negSucc v => (prev.pk1Pos, prev.pk1Neg + mulLoN mLo (v + 1))
    let qEff := quadRemEffPair p1.1 p2.2
    let g1Lo := mulLoN cur4Lo qEff.1; let g1Hi := mulHiN cur4Hi qEff.1
    let g2Lo := mulLoN cur6Lo qEff.2; let g2Hi := mulHiN cur6Hi qEff.2
    let rhLo18 := (k * S18N) / fsiR
    row = ⟨k, prev.pk0 + mulHiN mHi b0, pk1Pair.1, pk1Pair.2,
      prev.pe0 + mulHiN mHi ehHi, prev.pe1 + mulLoN mLo (mulLoN rhLo18 ehLo),
      ⟨prev.pmH.p0 + mHi, prev.pmH.p1 + mulHiN mHi t1H, prev.pmH.p2 + mulHiN mHi t2H,
       prev.pmH.p3 + mulHiN mHi t3H, prev.pmH.p4 + mulHiN mHi t4H, prev.pmH.p5 + mulHiN mHi t5H,
       prev.pmH.p6 + mulHiN mHi t6H⟩,
      ⟨prev.pmL.p0 + mLo, prev.pmL.p1 + mulLoN mLo t1L, prev.pmL.p2 + mulLoN mLo t2L,
       prev.pmL.p3 + mulLoN mLo t3L, prev.pmL.p4 + mulLoN mLo t4L, prev.pmL.p5 + mulLoN mLo t5L,
       prev.pmL.p6 + mulLoN mLo t6L⟩,
      (if isNewBlk then 0 else prev.pr1B) + mulLoN mLo g1Lo,
      (if isNewBlk then 0 else prev.pr2B) + mulHiN mHi g2Hi,
      qEff.1, qEff.2, eHalfKLo⟩ ∧
    n4L = mulLoN cur4Lo s4Lo ∧ n4H = mulHiN cur4Hi s4Hi ∧
    n6L = mulLoN cur6Lo s6Lo ∧ n6H = mulHiN cur6Hi s6Hi ∧
    n2NH = mulHiN cur2NegHi sn2Hi ∧ nehL = mulLoN ehLo shLo ∧ nehH = mulHiN ehHi shHi ∧
    nHN = mulHiN eHalfN snHalfHi ∧ nHK = mulLoN eHalfKLo snHalfLo ∧ nM8 = mulHiN eM8 sn1Hi ∧
    g1H = g1Hi ∧ g2H = g2Hi ∧ g2L = g2Lo ∧
    (mOk = true → isNewBlk = false → 19 * fsiR < k →
      prevG1Hi ≤ g1Lo ∧ prevG2Hi ≤ g2Lo ∧ mulHiN cur2NegHi (g2Hi - prevG2Lo) ≤ g1Lo - prevG1Hi) := by
  rw [stepRRowQuad_eq_gen] at hsr
  exact stepRRowQuadGen_fields normPrimePowerNat18 inv128 fsiR kStart blkSize tDen
    s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
    k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
    prevG1Hi prevG2Hi prevG2Lo row n4L n4H n6L n6H n2NH nehL nehH nHN nHK nM8 g1H g2H g2L mOk hsr

/-- `monoOk` is monotone (`false → false`) in `buildRTableLinLoop`. -/
theorem buildRTableLinLoop_mono_false (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi snHalfHi snHalfLo sn2Hi : ℕ) :
    ∀ steps k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi revAcc,
      (buildRTableLinLoop inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
        steps k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi false revAcc).1 = false := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _ _ _; rfl
  | succ f' ih =>
    intro k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi revAcc
    unfold buildRTableLinLoop
    rcases hsr : stepRRowLin inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi false with
      ⟨row, n4L, n4H, nHN, nHK, n2N, g1H, mOk⟩
    have hm : mOk = false := by
      have h := stepRRowLin_mono_false inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
        k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi
      rw [hsr] at h; exact h
    dsimp only; rw [hm]
    exact ih (k + 1) ((k - 1) / blkSize) row n4L n4H nHN nHK n2N g1H (row :: revAcc)

private theorem buildRTableQuadLoop_zero (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (k prevBlk : ℕ) (prev : RRow)
    (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (g1 g2 g2L : ℕ) (monoOk : Bool) (revAcc : List RRow) :
    buildRTableQuadLoop inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      0 k prevBlk prev st (g1, g2, g2L, monoOk) revAcc = (monoOk, revAcc) := rfl

private theorem buildRTableLinLoop_succ (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi snHalfHi snHalfLo sn2Hi : ℕ)
    (f' k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi : ℕ) (monoOk : Bool) (revAcc : List RRow)
    (row : RRow) (n4L n4H nHN nHK n2N g1H : ℕ) (mOk : Bool)
    (hsr : stepRRowLin inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi monoOk =
      (row, n4L, n4H, nHN, nHK, n2N, g1H, mOk)) :
    buildRTableLinLoop inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      (f' + 1) k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi monoOk revAcc =
    buildRTableLinLoop inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      f' (k + 1) ((k - 1) / blkSize) row n4L n4H nHN nHK n2N g1H mOk (row :: revAcc) := by
  rw [buildRTableLinLoop.eq_2, hsr]

set_option linter.auxLemma false in
private def buildRTableQuadLoopGen
    (stepFn : ℕ → ℕ → RRow → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool →
      RRow × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × Bool))
    (blkSize : ℕ) :
    ℕ → ℕ → ℕ → RRow →
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) →
    (ℕ × ℕ × ℕ × Bool) → List RRow → Bool × List RRow
  | 0, _, _, _, _, (_, _, _, monoOk), revAcc => (monoOk, revAcc)
  | f' + 1, k, prevBlk, prev, (e4Lo, e4Hi, e6Lo, e6Hi, e2NegHi, ehLo, ehHi, eHalfN, eHalfKLo, eM8),
      (prevG1Hi, prevG2Hi, prevG2Lo, monoOk), revAcc =>
    buildRTableQuadLoop.match_1 (fun _ => Bool × List RRow)
      (stepFn k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
        prevG1Hi prevG2Hi prevG2Lo monoOk)
      (fun row st' mo' =>
        buildRTableQuadLoopGen stepFn blkSize f' (k + 1) ((k - 1) / blkSize) row st' mo' (row :: revAcc))

set_option linter.auxLemma false in
private theorem match3_eq_gen_match1_fn :
    @buildRTableQuadLoop.match_3.{1} = @buildRTableQuadLoopGen.match_1.{1} := rfl

set_option linter.auxLemma false in
private theorem buildRTableQuadLoop_eq_gen
    (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (steps k prevBlk : ℕ) (prev : RRow)
    (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (mo : ℕ × ℕ × ℕ × Bool) (revAcc : List RRow) :
    buildRTableQuadLoop inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      steps k prevBlk prev st mo revAcc =
    buildRTableQuadLoopGen
      (stepRRowQuad inv128 fsiR kStart blkSize tDen
        s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi)
      blkSize steps k prevBlk prev st mo revAcc := by
  have hf :
      buildRTableQuadLoop._f inv128 fsiR kStart blkSize tDen
        s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi =
      buildRTableQuadLoopGen._f
        (stepRRowQuad inv128 fsiR kStart blkSize tDen
          s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi)
        blkSize := by
    funext x f x1 x2 x3 x4 x5 x6
    delta buildRTableQuadLoop._f buildRTableQuadLoopGen._f
    repeat apply congrFun
    exact match3_eq_gen_match1_fn
  delta buildRTableQuadLoop buildRTableQuadLoopGen
  rw [hf]

set_option linter.auxLemma false in
private theorem buildRTableQuadLoopGen_succ
    (stepFn : ℕ → ℕ → RRow → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool →
      RRow × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × Bool))
    (blkSize f' k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (g1 g2 g2L : ℕ) (monoOk : Bool) (revAcc : List RRow)
    (row : RRow) (st' : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (mo' : ℕ × ℕ × ℕ × Bool)
    (hsr : stepFn k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      g1 g2 g2L monoOk = (row, st', mo')) :
    buildRTableQuadLoopGen stepFn blkSize
      (f' + 1) k prevBlk prev
      (e4Lo, e4Hi, e6Lo, e6Hi, e2NegHi, ehLo, ehHi, eHalfN, eHalfKLo, eM8)
      (g1, g2, g2L, monoOk) revAcc =
    buildRTableQuadLoopGen stepFn blkSize
      f' (k + 1) ((k - 1) / blkSize) row st' mo' (row :: revAcc) := by
  rw [buildRTableQuadLoopGen.eq_2, hsr]

set_option linter.auxLemma false in
private theorem buildRTableQuadLoop_succ (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ)
    (f' k prevBlk : ℕ) (prev : RRow)
    (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
    (g1 g2 g2L : ℕ) (monoOk : Bool) (revAcc : List RRow)
    (row : RRow) (st' : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (mo' : ℕ × ℕ × ℕ × Bool)
    (hsr : stepRRowQuad inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8
      g1 g2 g2L monoOk = (row, st', mo')) :
    buildRTableQuadLoop inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      (f' + 1) k prevBlk prev
      (e4Lo, e4Hi, e6Lo, e6Hi, e2NegHi, ehLo, ehHi, eHalfN, eHalfKLo, eM8)
      (g1, g2, g2L, monoOk) revAcc =
    buildRTableQuadLoop inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      f' (k + 1) ((k - 1) / blkSize) row st' mo' (row :: revAcc) := by
  rw [buildRTableQuadLoop_eq_gen, buildRTableQuadLoop_eq_gen]
  exact buildRTableQuadLoopGen_succ _ blkSize f' k prevBlk prev
    e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 g1 g2 g2L monoOk revAcc row st' mo' hsr

/-- `monoOk` is monotone (`false → false`) in `buildRTableQuadLoop`. -/
theorem buildRTableQuadLoop_mono_false (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ) :
    ∀ steps k prevBlk prev st g1 g2 g2L revAcc,
      (buildRTableQuadLoop inv128 fsiR kStart blkSize tDen s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
        steps k prevBlk prev st (g1, g2, g2L, false) revAcc).1 = false := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _; rfl
  | succ f' ih =>
    intro k prevBlk prev st g1 g2 g2L revAcc
    rcases st with ⟨e4Lo, e4Hi, e6Lo, e6Hi, e2NegHi, ehLo, ehHi, eHalfN, eHalfKLo, eM8⟩
    rcases hsr : stepRRowQuad inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 g1 g2 g2L false with
      ⟨row, st', ⟨g1H, g2H, g2L', mOk⟩⟩
    rw [buildRTableQuadLoop_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsr]
    have hm : mOk = false := by
      have h := stepRRowQuad_mono_false inv128 fsiR kStart blkSize tDen
        s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
        k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 g1 g2 g2L
      rw [hsr] at h; exact h
    rw [hm]
    exact ih (k + 1) ((k - 1) / blkSize) row st' g1H g2H g2L' (row :: revAcc)

private lemma buildRTableLinLoop_ordered (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi snHalfHi snHalfLo sn2Hi : ℕ) :
    ∀ (s kk pB : ℕ) (pr : RRow) (a1 a2 a3 a4 a5 a6 : ℕ) (mo : Bool) (acc : List RRow),
      RRevOrdered kStart (kk - 1) acc → kStart ≤ kk → 1 ≤ kk →
      RRevOrdered kStart (kk - 1 + s)
        (buildRTableLinLoop inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
          s kk pB pr a1 a2 a3 a4 a5 a6 mo acc).2 := by
  intro s; induction s with
  | zero => intro kk _ _ _ _ _ _ _ _ _ acc ho _ _; simpa [buildRTableLinLoop] using ho
  | succ s' ihs =>
    intro kk pB pr a1 a2 a3 a4 a5 a6 mo acc ho hkS hkk
    unfold buildRTableLinLoop
    rcases hsr : stepRRowLin inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      kk pB pr a1 a2 a3 a4 a5 a6 mo with ⟨row, n4L, n4H, nHN, nHK, n2N, g1H, mOk⟩
    have hfk : row.k = kk := by
      have h := stepRRowLin_k_ok inv128 fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
        kk pB pr a1 a2 a3 a4 a5 a6 mo
      rw [hsr] at h; exact h
    clear hsr; dsimp only
    have ho' : RRevOrdered kStart (kk + 1 - 1) (row :: acc) := by
      rw [Nat.add_sub_cancel]
      refine ⟨by simp [ho.1]; lia, fun i hi => ?_⟩
      cases i with
      | zero => simp [hfk]
      | succ j => simp only [List.getElem_cons_succ]; rw [ho.2 j (by simp at hi; lia)]; lia
    have hr := ihs (kk + 1) ((kk - 1) / blkSize) row n4L n4H nHN nHK n2N g1H mOk (row :: acc) ho' (by lia) (by lia)
    have hi : kk + 1 - 1 + s' = kk - 1 + (s' + 1) := by lia
    rw [hi] at hr; exact hr

private lemma buildRTableQuadLoop_ordered (inv128 : ℕ → ℤ) (fsiR kStart blkSize tDen : ℕ)
    (s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi : ℕ) :
    ∀ (s kk pB : ℕ) (pr : RRow) st mo (acc : List RRow),
      RRevOrdered kStart (kk - 1) acc → kStart ≤ kk → 1 ≤ kk →
      RRevOrdered kStart (kk - 1 + s)
        (buildRTableQuadLoop inv128 fsiR kStart blkSize tDen
          s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
          s kk pB pr st mo acc).2 := by
  intro s; induction s with
  | zero =>
    intro kk _ _ _ mo acc ho _ _
    rcases mo with ⟨_, _, _, _⟩
    rw [buildRTableQuadLoop_zero, Nat.add_zero]
    exact ho
  | succ s' ihs =>
    intro kk pB pr st mo acc ho hkS hkk
    rcases st with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    rcases mo with ⟨b1, b2, b3, b4⟩
    rcases hsr : stepRRowQuad inv128 fsiR kStart blkSize tDen
      s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
      kk pB pr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 with ⟨row, st', mo'⟩
    rw [buildRTableQuadLoop_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsr]
    have hfk : row.k = kk := by
      have h := stepRRowQuad_k_ok inv128 fsiR kStart blkSize tDen
        s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
        kk pB pr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4
      rw [hsr] at h; exact h
    clear hsr
    have ho' : RRevOrdered kStart (kk + 1 - 1) (row :: acc) := by
      rw [Nat.add_sub_cancel]
      refine ⟨by simp [ho.1]; lia, fun i hi => ?_⟩
      cases i with
      | zero => simp [hfk]
      | succ j => simp only [List.getElem_cons_succ]; rw [ho.2 j (by simp at hi; lia)]; lia
    have hr := ihs (kk + 1) ((kk - 1) / blkSize) row st' mo' (row :: acc) ho' (by lia) (by lia)
    have hi : kk + 1 - 1 + s' = kk - 1 + (s' + 1) := by lia
    rw [hi] at hr; exact hr

private lemma rRevOrdered_cons {kStart k : ℕ} {row : RRow} {revAcc : List RRow}
    (hk1 : 1 ≤ kStart) (hkS : kStart ≤ k) (hrow_k : row.k = k) (hord : RRevOrdered kStart (k - 1) revAcc) :
    RRevOrdered kStart k (row :: revAcc) := by
  refine ⟨by simp [hord.1]; omega, fun i hi => ?_⟩
  cases i with
  | zero => simp [hrow_k]
  | succ j =>
    simp only [List.getElem_cons_succ]
    rw [hord.2 j (by simp at hi; omega)]; omega

private lemma rowAtRev_cons_self (k : ℕ) (row : RRow) (revAcc : List RRow) :
    rowAtRev k (row :: revAcc) k = row := by
  unfold rowAtRev; simp

private lemma rowAtRev_cons_lt {k m : ℕ} (row : RRow) (revAcc : List RRow) (hm : m < k) :
    rowAtRev k (row :: revAcc) m = rowAtRev (k - 1) revAcc m := by
  unfold rowAtRev
  have : k - m = (k - 1 - m) + 1 := by lia
  rw [this]; rfl

private lemma isNewBlk_iff_aux {kStart blkSize k prevBlk : ℕ}
    (hblk_pos : 0 < blkSize) (hkS : kStart ≤ k) (hk2 : 2 ≤ k)
    (hprevBlk : prevBlk = (if k = kStart then (kStart - 1) / blkSize else (k - 2) / blkSize)) :
    ((k == kStart) || ((k - 1) / blkSize != prevBlk)) = true ↔
      (k = kStart ∨ k = ((k - 1) / blkSize) * blkSize + 1) := by
  set bIdx := (k - 1) / blkSize
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro (rfl | hne)
    · exact Or.inl rfl
    · right
      have hgt : kStart < k := by
        by_contra hle; have heq : k = kStart := by lia
        subst heq; simp only [↓reduceIte] at hprevBlk; exact hne hprevBlk.symm
      simp only [show k ≠ kStart by lia, ↓reduceIte] at hprevBlk
      have hlt_b : (k - 2) / blkSize < bIdx := by
        have : (k - 2) / blkSize ≤ (k - 1) / blkSize := Nat.div_le_div_right (by lia)
        lia
      have h1 : bIdx * blkSize ≤ k - 1 := by rw [mul_comm]; exact Nat.mul_div_le (k - 1) blkSize
      have h2 : k - 2 < bIdx * blkSize := by
        by_contra hge; push Not at hge
        have : bIdx ≤ (k - 2) / blkSize := (Nat.le_div_iff_mul_le hblk_pos).mpr hge
        lia
      lia
  · rintro (rfl | hstart)
    · exact Or.inl rfl
    · by_cases heq : k = kStart
      · exact Or.inl heq
      · right; simp only [heq, ↓reduceIte] at hprevBlk
        have hlt : (k - 2) / blkSize < bIdx := by rw [Nat.div_lt_iff_lt_mul hblk_pos]; lia
        lia

private lemma mod_succ_of_pos {k blkSize : ℕ} (hk : 1 ≤ k) (hb : 0 < blkSize)
    (hpos : 0 < k % blkSize) : k % blkSize = (k - 1) % blkSize + 1 := by
  have hdm1 := Nat.div_add_mod (k - 1) blkSize
  have hdm2 := Nat.div_add_mod k blkSize
  have hlt1 := Nat.mod_lt (k - 1) hb
  have hlt2 := Nat.mod_lt k hb
  have hdiv_eq : (k - 1) / blkSize = k / blkSize := by
    by_contra hne
    have hle : (k - 1) / blkSize ≤ k / blkSize := Nat.div_le_div_right (by omega)
    have hlt_div : (k - 1) / blkSize + 1 ≤ k / blkSize := by omega
    have : blkSize * ((k - 1) / blkSize) + blkSize ≤ blkSize * (k / blkSize) := by
      calc blkSize * ((k - 1) / blkSize) + blkSize
          = blkSize * ((k - 1) / blkSize + 1) := by ring
        _ ≤ blkSize * (k / blkSize) := Nat.mul_le_mul_left blkSize hlt_div
    omega
  rw [hdiv_eq] at hdm1; omega

private lemma exp2_step_le_sub {fsiR : ℕ} (hfsi : 0 < fsiR) (hfsi128 : fsiR ≤ 128) :
    Real.exp (-(2 / (fsiR : ℝ))) ≤ 1 - 1 / 512 := by
  have hfsiR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsi
  have h1' : Real.exp (-(2 / (fsiR : ℝ))) ≤ Real.exp (-(1 / (fsiR : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by norm_num) hfsiR.le
  have h2' : Real.exp (-(1 / (fsiR : ℝ))) ≤ 1 / (1 + 1 / (fsiR : ℝ)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (1 / (fsiR : ℝ))])
  have h3' : 1 / (1 + 1 / (fsiR : ℝ)) ≤ 1 - 1 / 512 := by
    rw [div_le_iff₀ (by positivity)]
    have hlo : (1 / 128 : ℝ) ≤ 1 / (fsiR : ℝ) := one_div_le_one_div_of_le hfsiR (by exact_mod_cast hfsi128)
    linarith
  exact (h1'.trans h2').trans h3'

private lemma nppMainLo2_le_nppMainHi1 {rLo : ℝ} (hrLo_pos : 0 < rLo) :
    nppMainLo 2 rLo ≤ nppMainHi 1 rLo := by
  unfold nppMainLo nppMainHi
  have h1 : 1 / (((2 + 1 : ℕ) : ℝ) * rLo) ≤ 1 / (((1 + 1 : ℕ) : ℝ) * rLo) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have h2 : 1 / (((2 + 1 : ℕ) : ℝ) * rLo) ^ 2 ≤ 1 / (((1 + 1 : ℕ) : ℝ) * rLo) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
  have h3 : 2 / (((2 + 1 : ℕ) : ℝ) * rLo) ^ 3 ≤ 2 / (((1 + 1 : ℕ) : ℝ) * rLo) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith)
  have h4 : 6 / (((2 + 1 : ℕ) : ℝ) * rLo) ^ 4 ≤ 8 / (((1 + 1 : ℕ) : ℝ) * rLo) ^ 4 := by
    have h4a : 6 / (((2 + 1 : ℕ) : ℝ) * rLo) ^ 4 ≤ 6 / (((1 + 1 : ℕ) : ℝ) * rLo) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith)
    have h4b : 6 / (((1 + 1 : ℕ) : ℝ) * rLo) ^ 4 ≤ 8 / (((1 + 1 : ℕ) : ℝ) * rLo) ^ 4 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact h4a.trans h4b
  linarith

set_option maxHeartbeats 800000 in
/-- Linear loop inductive invariant and soundness (`buildRTableLinLoop`). -/
theorem buildRTableLinLoop_spec (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsiR kStart tDen : ℕ} (hfsi : 0 < fsiR) (hdiv : fsiR ∣ 128) (htDen : 0 < tDen)
    (hkStart : 8 * fsiR + 1 ≤ kStart) :
    let blkSize := 2 * fsiR
    let s4Lo := (expPosLo18 4 fsiR).toNat
    let s4Hi := (expPosHi18 4 fsiR).toNat
    let snHalfHi := (expNegHi18 1 (2 * fsiR)).toNat
    let snHalfLo := (expNegLo18 1 (2 * fsiR)).toNat
    let sn2Hi := (expNegHi18 2 fsiR).toNat
    ∀ (steps k prevBlk : ℕ) (prev : RRow)
      (e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi : ℕ) (revAcc : List RRow),
      kStart ≤ k → k + steps ≤ 10000 * fsiR + 1 →
      RRevOrdered kStart (k - 1) revAcc →
      prev = rowAtRev (k - 1) revAcc (k - 1) →
      prevBlk = (if k = kStart then (kStart - 1) / blkSize else (k - 2) / blkSize) →
      RTableRowSteps fsiR kStart tDen true (k - 1) revAcc →
      ((k = kStart ∨ 0 < (k - 1) % blkSize) →
        (e4Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (4 * (((k - 1) % blkSize : ℕ) : ℝ) / (fsiR : ℝ)) ∧
        Real.exp (4 * (((k - 1) % blkSize : ℕ) : ℝ) / (fsiR : ℝ)) ≤ (e4Hi : ℝ) / (S18N : ℝ)) →
      Real.exp (-(((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) ≤ (eHalfN : ℝ) / (S18N : ℝ) →
      (eHalfN : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13 →
      (eHalfKLo : ℝ) / (S18N : ℝ) ≤ Real.exp (-((k : ℝ) / (fsiR : ℝ)) / 2) →
      Real.exp (-(2 * (((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) ≤ (e2N : ℝ) / (S18N : ℝ) →
      (e2N : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * (((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) + 1 / (10 : ℝ) ^ 14 →
      (kStart < k →
        Real.exp (4 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (prevBlk : ℝ))) * ((prev.p1LoAt : ℝ) / (S18N : ℝ)) ≤
          (prevG1Hi : ℝ) / (S18N : ℝ) ∧
        ∃ eH1 e2N1 : ℕ, prev.p1LoAt = flNatOf fsiR (k - 2) eH1 e2N1 ∧
          Real.exp (-(((k - 2 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) ≤ (eH1 : ℝ) / (S18N : ℝ) ∧
          Real.exp (-(2 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ)))) ≤ (e2N1 : ℝ) / (S18N : ℝ)) →
      let res := buildRTableLinLoop inv128Val fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
        steps k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi true revAcc
      RRevOrdered kStart (k - 1 + steps) res.2 ∧
      (res.1 = true → RTableRowSteps fsiR kStart tDen true (k - 1 + steps) res.2) := by
  intro blkSize s4Lo s4Hi snHalfHi snHalfLo sn2Hi steps
  have hfsi128 : fsiR ≤ 128 := Nat.le_of_dvd (by decide) hdiv
  have hfsiR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsi
  have hs4L : (s4Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (4 / (fsiR : ℝ)) := by
    simpa using expPosLo18_toNat_sound (num := 4) hfsi (by omega)
  have hs4H : Real.exp (4 / (fsiR : ℝ)) ≤ (s4Hi : ℝ) / (S18N : ℝ) := by
    simpa using expPosHi18_toNat_sound (num := 4) hfsi (by omega)
  have hsnH_lo : Real.exp (-(1 / (2 * (fsiR : ℝ)))) ≤ (snHalfHi : ℝ) / (S18N : ℝ) := by
    have h := expNegHi18_toNat_sound 1 (den := 2 * fsiR) (by omega)
    rwa [show -(((1 : ℕ) : ℝ) / ((2 * fsiR : ℕ) : ℝ)) = -(1 / (2 * (fsiR : ℝ))) by push_cast; rfl] at h
  have hsnHL : (snHalfLo : ℝ) / (S18N : ℝ) ≤ Real.exp (-(1 / (2 * (fsiR : ℝ)))) := by
    have h := expNegLo18_toNat_sound (num := 1) (den := 2 * fsiR) (by omega) (by omega)
    rwa [show -(((1 : ℕ) : ℝ) / ((2 * fsiR : ℕ) : ℝ)) = -(1 / (2 * (fsiR : ℝ))) by push_cast; rfl] at h
  have hsn2_lo : Real.exp (-(2 / (fsiR : ℝ))) ≤ (sn2Hi : ℝ) / (S18N : ℝ) := by
    simpa using expNegHi18_toNat_sound 2 hfsi
  obtain ⟨hsnH_hi, _, hsn2_hi⟩ := expNegHi18_step_tight hfsi hdiv
  change (snHalfHi : ℝ) / (S18N : ℝ) ≤ _ at hsnH_hi
  change (sn2Hi : ℝ) / (S18N : ℝ) ≤ _ at hsn2_hi
  clear_value s4Lo s4Hi snHalfHi snHalfLo sn2Hi
  induction steps with
  | zero =>
    intro k _ _ _ _ _ _ _ _ revAcc _ _ hord _ _ hsteps _ _ _ _ _ _ _
    simp only [buildRTableLinLoop, Nat.add_zero]
    exact ⟨hord, fun _ => hsteps⟩
  | succ f' ih =>
    intro k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi revAcc
      hkS hbound hord hprev hprevBlk hsteps he4 heH_lo heH_hi heK he2_lo he2_hi hprevG
    dsimp only
    rcases hsr : stepRRowLin inv128Val fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
      k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi true with
      ⟨row, n4L, n4H, nHN, nHK, n2N, g1H, mOk⟩
    rw [buildRTableLinLoop_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsr]
    have hrow_k : row.k = k := by
      have h := stepRRowLin_k_ok inv128Val fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
        k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi true
      rw [hsr] at h; exact h
    have hord' : RRevOrdered kStart k (row :: revAcc) := rRevOrdered_cons (by omega) hkS hrow_k hord
    have hrowAt_k : rowAtRev k (row :: revAcc) k = row := rowAtRev_cons_self k row revAcc
    have hrowAt_lt : ∀ m, m < k → rowAtRev k (row :: revAcc) m = rowAtRev (k - 1) revAcc m :=
      fun _ hm => rowAtRev_cons_lt row revAcc hm
    have hk2 : 2 ≤ k := by clear hsr; omega
    have hprev_eq : rowAtRev k (row :: revAcc) (k - 1) = prev := by
      rw [hrowAt_lt (k - 1) (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk2) Nat.zero_lt_one), hprev]
    by_cases hmOk : mOk = true
    · -- `mOk = true`: advance all invariants and apply `ih`!
      let bIdx := (k - 1) / blkSize
      let off := (k - 1) % blkSize
      let isNewBlk := (k == kStart) || (bIdx != prevBlk)
      let cur4Lo := if isNewBlk then (if k == kStart then e4Lo else S18N) else e4Lo
      let cur4Hi := if isNewBlk then (if k == kStart then e4Hi else S18N) else e4Hi
      -- Extract all `stepRRowLin` fields first, then clear `hsr`!
      have hfields :
          let (mLo, mHi) := gridBinMassBoundsN inv128Val fsiR k
          let dk := k - kStart
          let t1H := ceilDivN (dk * S18N) tDen; let t1L := (dk * S18N) / tDen
          let t2H := mulHiN t1H t1H; let t2L := mulLoN t1L t1L
          let t3H := mulHiN t2H t1H; let t3L := mulLoN t2L t1L
          let t4H := mulHiN t3H t1H; let t4L := mulLoN t3L t1L
          let t5H := mulHiN t4H t1H; let t5L := mulLoN t4L t1L
          let t6H := mulHiN t5H t1H; let t6L := mulLoN t5L t1L
          let rNum := k - 1
          let invRLo := (fsiR * S18N) / rNum; let invRHi := ceilDivN (fsiR * S18N) rNum
          let invR2Lo := mulLoN invRLo invRLo; let invR2Hi := mulHiN invRHi invRHi
          let invR3Lo := mulLoN invR2Lo invRLo; let invR3Hi := mulHiN invR2Hi invRHi
          let errL := mulHiN (ceilDivN (rNum * S18N) (15 * fsiR)) eHalfN + 8000000 * e2N
          let kl := ceilDivN invRHi 2 + ceilDivN invR2Hi 4 + ceilDivN (13 * invR3Hi) 40 + errL
          let fl := (invRLo / 2 + invR2Lo / 4 + invR3Lo / 4) - errL
          let g1Lo := mulLoN cur4Lo fl; let g1Hi := mulHiN cur4Hi fl
          row = ⟨k, prev.pk0 + mulHiN mHi kl, 0, 0, 0, 0,
            ⟨prev.pmH.p0 + mHi, prev.pmH.p1 + mulHiN mHi t1H, prev.pmH.p2 + mulHiN mHi t2H,
             prev.pmH.p3 + mulHiN mHi t3H, prev.pmH.p4 + mulHiN mHi t4H, prev.pmH.p5 + mulHiN mHi t5H,
             prev.pmH.p6 + mulHiN mHi t6H⟩,
            ⟨prev.pmL.p0 + mLo, prev.pmL.p1 + mulLoN mLo t1L, prev.pmL.p2 + mulLoN mLo t2L,
             prev.pmL.p3 + mulLoN mLo t3L, prev.pmL.p4 + mulLoN mLo t4L, prev.pmL.p5 + mulLoN mLo t5L,
             prev.pmL.p6 + mulLoN mLo t6L⟩,
            (if isNewBlk then 0 else prev.pr1B) + mulLoN mLo g1Lo, 0, fl, 0, eHalfKLo⟩ ∧
          n4L = mulLoN cur4Lo s4Lo ∧ n4H = mulHiN cur4Hi s4Hi ∧
          nHN = mulHiN eHalfN snHalfHi ∧ nHK = mulLoN eHalfKLo snHalfLo ∧ n2N = mulHiN e2N sn2Hi ∧
          g1H = g1Hi ∧
          (isNewBlk = false → 19 * fsiR < k → prevG1Hi ≤ g1Lo) := by
        obtain ⟨hr, h1, h2, h3, h4, h5, h6, h7⟩ :=
          stepRRowLin_fields inv128Val fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
            k prevBlk prev e4Lo e4Hi eHalfN eHalfKLo e2N prevG1Hi row n4L n4H nHN nHK n2N g1H mOk hsr
        exact ⟨hr, h1, h2, h3, h4, h5, h6, h7 hmOk⟩
      clear hsr
      have hS := S18N_real_pos
      have hblk_pos : 0 < blkSize := Nat.mul_pos (by decide) hfsi
      have hoff_eq : ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ) = (off : ℝ) / (fsiR : ℝ) := by
        have hdm := Nat.div_add_mod (k - 1) blkSize
        have hR : ((2 * fsiR : ℕ) : ℝ) * (bIdx : ℝ) + (off : ℝ) = ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast hdm
        push_cast at hR; field_simp [hfsiR.ne']; linarith
      have hisNew_iff : isNewBlk = true ↔ (k = kStart ∨ k = bIdx * blkSize + 1) :=
        isNewBlk_iff_aux hblk_pos hkS hk2 hprevBlk
      have hcur4 : (cur4Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (4 * ((off : ℝ) / (fsiR : ℝ))) ∧
          Real.exp (4 * ((off : ℝ) / (fsiR : ℝ))) ≤ (cur4Hi : ℝ) / (S18N : ℝ) := by
        by_cases hkEq : k = kStart
        · have h1 := he4 (Or.inl hkEq)
          have hnb : isNewBlk = true := hisNew_iff.mpr (Or.inl hkEq)
          dsimp [cur4Lo, cur4Hi]; simp only [hnb, hkEq, beq_self_eq_true, ↓reduceIte]
          simpa [mul_div_assoc] using h1
        · by_cases hoff0 : off = 0
          · have hstart : k = bIdx * blkSize + 1 := by
              have hdm : blkSize * bIdx + off = k - 1 := Nat.div_add_mod (k - 1) blkSize
              rw [mul_comm, hoff0, Nat.add_zero] at hdm
              exact (Nat.sub_eq_iff_eq_add (Nat.le_of_lt (Nat.lt_of_lt_of_le (by decide) hk2))).mp hdm.symm
            have hnb : isNewBlk = true := hisNew_iff.mpr (Or.inr hstart)
            dsimp [cur4Lo, cur4Hi]
            simp only [hnb, beq_false_of_ne hkEq, Bool.false_eq_true, ↓reduceIte, hoff0, Nat.cast_zero, zero_div, mul_zero, Real.exp_zero, div_self hS.ne']
            exact ⟨le_rfl, le_rfl⟩
          · have h1 := he4 (Or.inr (Nat.pos_of_ne_zero hoff0))
            have hnb : isNewBlk = false := Bool.eq_false_iff.mpr fun ht => by
              rcases hisNew_iff.mp ht with h | h
              · exact hkEq h
              · have : off = 0 := by
                  dsimp [off]
                  rw [show k - 1 = bIdx * blkSize by rw [h, Nat.add_sub_cancel], Nat.mul_mod_left]
                exact hoff0 this
            dsimp [cur4Lo, cur4Hi]; simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            simpa [mul_div_assoc] using h1
      -- `kl` and `fl` real bounds at `rLo = (k - 1) / fsiR ≥ 8`
      let rLo : ℝ := ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)
      have hrLo8 : 8 ≤ rLo := by
        dsimp [rLo]; rw [le_div_iff₀ hfsiR]; exact_mod_cast (show 8 * fsiR ≤ k - 1 by omega)
      have hrLo_pos : 0 < rLo := by linarith
      have hrNum_pos : 0 < k - 1 := by omega
      have hkl_fl :
          let invRLo := (fsiR * S18N) / (k - 1); let invRHi := ceilDivN (fsiR * S18N) (k - 1)
          let invR2Lo := mulLoN invRLo invRLo; let invR2Hi := mulHiN invRHi invRHi
          let invR3Lo := mulLoN invR2Lo invRLo; let invR3Hi := mulHiN invR2Hi invRHi
          let errL := mulHiN (ceilDivN ((k - 1) * S18N) (15 * fsiR)) eHalfN + 8000000 * e2N
          let kl := ceilDivN invRHi 2 + ceilDivN invR2Hi 4 + ceilDivN (13 * invR3Hi) 40 + errL
          let fl := (invRLo / 2 + invR2Lo / 4 + invR3Lo / 4) - errL
          klExact rLo ≤ (kl : ℝ) / (S18N : ℝ) ∧
          (fl : ℝ) / (S18N : ℝ) ≤ normPrimePowerReal 1 rLo := by
        intro invRLo invRHi invR2Lo invR2Hi invR3Lo invR3Hi errL kl fl
        have h1L : (invRLo : ℝ) / (S18N : ℝ) ≤ 1 / rLo := by
          dsimp [invRLo, rLo]; rw [one_div_div, div_le_iff₀ hS]
          have h := floorDivN_le (fsiR * S18N) hrNum_pos; push_cast at h; rwa [mul_div_right_comm] at h
        have h1H : 1 / rLo ≤ (invRHi : ℝ) / (S18N : ℝ) := by
          dsimp [invRHi, rLo]; rw [one_div_div, le_div_iff₀ hS]
          have h := le_ceilDivN (fsiR * S18N) hrNum_pos; push_cast at h; rwa [mul_div_right_comm] at h
        have h2L : (invR2Lo : ℝ) / (S18N : ℝ) ≤ 1 / rLo ^ 2 := by
          rw [show 1 / rLo ^ 2 = (1 / rLo) * (1 / rLo) by ring]; exact mulLoN_sound h1L h1L
        have h2H : 1 / rLo ^ 2 ≤ (invR2Hi : ℝ) / (S18N : ℝ) := by
          rw [show 1 / rLo ^ 2 = (1 / rLo) * (1 / rLo) by ring]; exact mulHiN_sound (by positivity) (by positivity) h1H h1H
        have h3L : (invR3Lo : ℝ) / (S18N : ℝ) ≤ 1 / rLo ^ 3 := by
          rw [show 1 / rLo ^ 3 = (1 / rLo ^ 2) * (1 / rLo) by ring]; exact mulLoN_sound h2L h1L
        have h3H : 1 / rLo ^ 3 ≤ (invR3Hi : ℝ) / (S18N : ℝ) := by
          rw [show 1 / rLo ^ 3 = (1 / rLo ^ 2) * (1 / rLo) by ring]; exact mulHiN_sound (by positivity) (by positivity) h2H h1H
        have hr15 : rLo / 15 ≤ (ceilDivN ((k - 1) * S18N) (15 * fsiR) : ℝ) / (S18N : ℝ) := by
          rw [le_div_iff₀ hS]
          have hc := le_ceilDivN ((k - 1) * S18N) (show 0 < 15 * fsiR by omega)
          refine le_trans (le_of_eq ?_) hc; dsimp [rLo]; push_cast; field_simp [hfsiR.ne']
        have herr_ge : (rLo / 15) * Real.exp (-rLo / 2) + 8000000 * Real.exp (-(2 * rLo)) ≤ (errL : ℝ) / (S18N : ℝ) := by
          dsimp [errL]
          have h1 := mulHiN_sound (by positivity) (Real.exp_pos _).le hr15 heH_lo
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]; linarith only [h1, he2_lo]
        have hkl : klExact rLo ≤ (kl : ℝ) / (S18N : ℝ) := by
          unfold klExact; dsimp [kl]
          have hc1 : 1 / (2 * rLo) ≤ (ceilDivN invRHi 2 : ℝ) / (S18N : ℝ) := by
            have := div_le_div_of_nonneg_right (le_ceilDivN invRHi (by decide : 0 < 2)) hS.le
            rw [Nat.cast_ofNat, div_div, mul_comm (2 : ℝ), ← div_div] at this
            have heq2 : 1 / (2 * rLo) = (1 / rLo) / 2 := by ring
            linarith [h1H, heq2]
          have hc2 : 1 / (4 * rLo ^ 2) ≤ (ceilDivN invR2Hi 4 : ℝ) / (S18N : ℝ) := by
            have := div_le_div_of_nonneg_right (le_ceilDivN invR2Hi (by decide : 0 < 4)) hS.le
            rw [Nat.cast_ofNat, div_div, mul_comm (4 : ℝ), ← div_div] at this
            have heq4 : 1 / (4 * rLo ^ 2) = (1 / rLo ^ 2) / 4 := by ring
            linarith [h2H, heq4]
          have hc3 : 13 / (40 * rLo ^ 3) ≤ (ceilDivN (13 * invR3Hi) 40 : ℝ) / (S18N : ℝ) := by
            have := div_le_div_of_nonneg_right (le_ceilDivN (13 * invR3Hi) (by decide : 0 < 40)) hS.le
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, div_div, mul_comm (40 : ℝ), ← div_div, mul_div_assoc] at this
            have h13 := mul_le_mul_of_nonneg_left h3H (by norm_num : (0 : ℝ) ≤ 13 / 40)
            have h3eq : 13 / (40 * rLo ^ 3) = (13 / 40 : ℝ) * (1 / rLo ^ 3) := by ring
            have h3r : (13 : ℝ) * ((invR3Hi : ℝ) / (S18N : ℝ)) / 40 = (13 / 40 : ℝ) * ((invR3Hi : ℝ) / (S18N : ℝ)) := by ring
            rw [h3eq]; linarith [this, h13, h3r]
          push_cast; simp only [add_div]; linarith only [hc1, hc2, hc3, herr_ge]
        have hfl : (fl : ℝ) / (S18N : ℝ) ≤ normPrimePowerReal 1 rLo := by
          have hlin := (normPrimePowerReal_one_lin_bounds hGRH hrLo8).1
          have hnn : 0 ≤ normPrimePowerReal 1 rLo := by
            unfold normPrimePowerReal
            exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) 1) (Real.exp_pos _).le
          dsimp [fl]
          by_cases hsub : errL ≤ invRLo / 2 + invR2Lo / 4 + invR3Lo / 4
          · rw [Nat.cast_sub hsub, sub_div]
            have hf1 : ((invRLo / 2 : ℕ) : ℝ) / (S18N : ℝ) ≤ 1 / (2 * rLo) := by
              have := div_le_div_of_nonneg_right (floorDivN_le invRLo (by decide : 0 < 2)) hS.le
              rw [Nat.cast_ofNat, div_div, mul_comm (2 : ℝ), ← div_div] at this
              have heq2 : 1 / (2 * rLo) = (1 / rLo) / 2 := by ring
              linarith [h1L, heq2]
            have hf2 : ((invR2Lo / 4 : ℕ) : ℝ) / (S18N : ℝ) ≤ 1 / (4 * rLo ^ 2) := by
              have := div_le_div_of_nonneg_right (floorDivN_le invR2Lo (by decide : 0 < 4)) hS.le
              rw [Nat.cast_ofNat, div_div, mul_comm (4 : ℝ), ← div_div] at this
              have heq4 : 1 / (4 * rLo ^ 2) = (1 / rLo ^ 2) / 4 := by ring
              linarith [h2L, heq4]
            have hf3 : ((invR3Lo / 4 : ℕ) : ℝ) / (S18N : ℝ) ≤ 1 / (4 * rLo ^ 3) := by
              have := div_le_div_of_nonneg_right (floorDivN_le invR3Lo (by decide : 0 < 4)) hS.le
              rw [Nat.cast_ofNat, div_div, mul_comm (4 : ℝ), ← div_div] at this
              have heq4 : 1 / (4 * rLo ^ 3) = (1 / rLo ^ 3) / 4 := by ring
              linarith [h3L, heq4]
            unfold flExact at hlin
            rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
            linarith only [hf1, hf2, hf3, herr_ge, hlin]
          · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_div]; exact hnn
        exact ⟨hkl, hfl⟩
      -- Build `RTableRowSteps` at `k`
      have hsteps' : RTableRowSteps fsiR kStart tDen true k (row :: revAcc) := by
        have hpm := pm7_step_bounds (fsiR := fsiR) (kStart := kStart) htDen hk2 prev
        rcases hgb : gridBinMassBoundsN inv128Val fsiR k with ⟨mLo, mHi⟩
        rw [hgb] at hfields hpm; dsimp only at hfields hpm
        obtain ⟨hrow_eq, _, _, _, _, _, _, hmo_check⟩ := hfields
        refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
        · intro m hm1 hm2
          by_cases heq : m = k
          · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
            exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                   Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
          · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pmH_mono m hm1 (by omega)
        · intro m hm1 hm2
          by_cases heq : m = k
          · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
            exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                   Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
          · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pmL_mono m hm1 (by omega)
        · intro m hm1 hm2
          by_cases heq : m = k
          · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
            simpa only [Nat.add_sub_cancel_left] using hpm
          · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pm_step m hm1 (by omega)
        · intro m hm1 hm2
          by_cases heq : m = k
          · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
            refine ⟨Nat.le_add_right _ _, ?_⟩
            simp only [↓reduceIte, Nat.add_sub_cancel_left]
            have hkl_nn : 0 ≤ klExact rLo := by unfold klExact; positivity
            exact mulHiN_sound (binSurrMass_nonneg hk2) hkl_nn hpm.1.2 hkl_fl.1
          · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pk0_step m hm1 (by omega)
        · intro m hm1 hm2
          by_cases heq : m = k
          · subst m; rw [hrowAt_k, hrow_eq]; exact heK
          · rw [hrowAt_lt m (by omega)]; exact hsteps.eHalfKLo_le m hm1 (by omega)
        · intro m hm1 hm2
          by_cases heq : m = k
          · subst m; rw [hrowAt_k, hrow_eq]; simp only [↓reduceIte]; exact hkl_fl.2
          · rw [hrowAt_lt m (by omega)]; exact hsteps.p12_bounds m hm1 (by omega)
        · intro m hm1 hm2
          by_cases heq : m = k
          · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]; dsimp only
            have hiff : (k = kStart ∨ k = bIdx * blkSize + 1) ↔ isNewBlk = true := hisNew_iff.symm
            refine ⟨fun hns => ?_, ?_, fun h => absurd h (by decide)⟩
            · have hf : isNewBlk = false := Bool.eq_false_iff.mpr (fun ht => hns (hisNew_iff.mp ht))
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              exact ⟨Nat.le_add_right _ _, fun h => absurd h (by decide)⟩
            · have hg1 : (mulLoN cur4Lo (flNatOf fsiR (k - 1) eHalfN e2N) : ℝ) / (S18N : ℝ) ≤
                  Real.exp (4 * (rLo - 2 * (bIdx : ℝ))) * ((flNatOf fsiR (k - 1) eHalfN e2N : ℝ) / (S18N : ℝ)) := by
                rw [hoff_eq]; exact mulLoN_sound hcur4.1 le_rfl
              have hstep_le := mulLoN_sound hpm.1.1 hg1
              have hh : (k = kStart ∨ k = (k - 1) / (2 * fsiR) * (2 * fsiR) + 1) ↔ isNewBlk = true := hiff
              by_cases hst : isNewBlk = true
              · simp only [hh, hst, ↓reduceIte, zero_add]
                simpa only [mul_assoc, flNatOf] using hstep_le
              · have hf := Bool.eq_false_iff.mpr hst
                simp only [hh, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
                simpa only [mul_assoc, flNatOf] using hstep_le
          · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.blk_step m hm1 (by omega)
        · intro m hm1 hm2 hm19; dsimp only; intro v hv
          by_cases heq : m = k
          · subst m; rw [hrowAt_k, hprev_eq]; simp only [↓reduceIte]
            by_cases hnb : isNewBlk = true
            · -- Block boundary (`k > kStart` and `k = bIdx * blkSize + 1`, so `10 ≤ bIdx ≤ 5000`)
              have hkStart_ne : k ≠ kStart := by omega
              have hstart : k = bIdx * blkSize + 1 := (hisNew_iff.mp hnb).resolve_left hkStart_ne
              have hstart' : k = 2 * bIdx * fsiR + 1 := by simpa only [blkSize, Nat.mul_left_comm, Nat.mul_assoc] using hstart
              have hb10 : 10 ≤ bIdx := by
                by_contra! h
                have hle := Nat.mul_le_mul_right fsiR (show 2 * bIdx ≤ 18 by omega)
                omega
              have hb5k : bIdx ≤ 5000 := by
                by_contra! h
                have hle := Nat.mul_le_mul_right fsiR (show 10002 ≤ 2 * bIdx by omega)
                omega
              obtain ⟨_, eH1, e2N1, hp1_eq, heH1_lo, he2N1_lo⟩ := hprevG hm1
              have hrN1 : k - 2 = 2 * bIdx * fsiR - 1 := by omega
              have hrN2 : k - 1 = 2 * bIdx * fsiR := by omega
              rw [hp1_eq, hrow_eq]; dsimp only
              change Real.exp (-(2 * (v - 2 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ))))) *
                  ((flNatOf fsiR (k - 2) eH1 e2N1 : ℝ) / (S18N : ℝ)) ≤
                Real.exp (-(2 * (v - 2 * (((k - 1 : ℕ) : ℝ) / (fsiR : ℝ))))) *
                  ((flNatOf fsiR (k - 1) eHalfN e2N : ℝ) / (S18N : ℝ))
              rw [hrN1] at heH1_lo he2N1_lo ⊢
              rw [hrN2] at heH_hi he2_hi ⊢
              exact stepRRowLin_mono_block_bdy hfsi hfsi128 hb10 hb5k heH1_lo he2N1_lo heH_hi he2_hi v
            · -- Intra-block: follows directly from `hmo_check` (`prevG1Hi ≤ g1Lo`)!
              have hnbF : isNewBlk = false := Bool.eq_false_iff.mpr hnb
              have hg1_le := hmo_check hnbF hm19
              have hprevB : prevBlk = bIdx := by
                by_contra hne
                have : isNewBlk = true := by dsimp [isNewBlk]; simp [Ne.symm hne]
                exact hnb this
              have hprevG1 := (hprevG hm1).1
              rw [hprevB] at hprevG1
              have h1 : (prevG1Hi : ℝ) / (S18N : ℝ) ≤ (mulLoN cur4Lo row.p1LoAt : ℝ) / (S18N : ℝ) := by
                rw [hrow_eq]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hg1_le) hS.le
              have h2 : (mulLoN cur4Lo row.p1LoAt : ℝ) / (S18N : ℝ) ≤
                  Real.exp (4 * (rLo - 2 * (bIdx : ℝ))) * ((row.p1LoAt : ℝ) / (S18N : ℝ)) := by
                rw [hoff_eq]; exact mulLoN_sound hcur4.1 le_rfl
              have hstep := (hprevG1.trans h1).trans h2
              have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-(2 * (v - 4 * (bIdx : ℝ))))).le
              have heL : Real.exp (-(2 * (v - 4 * (bIdx : ℝ)))) * Real.exp (4 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ))) =
                  Real.exp (-(2 * (v - 2 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ))))) := by
                rw [← Real.exp_add]; congr 1; ring
              have heR : Real.exp (-(2 * (v - 4 * (bIdx : ℝ)))) * Real.exp (4 * (rLo - 2 * (bIdx : ℝ))) =
                  Real.exp (-(2 * (v - 2 * rLo))) := by
                rw [← Real.exp_add]; congr 1; ring
              rwa [← mul_assoc, ← mul_assoc, heL, heR] at hmul
          · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.rem_mono_step m hm1 (by omega) hm19 v hv
      -- Step exponential invariants to `k + 1` and invoke `ih`!
      obtain ⟨hrow_eq, hn4L, hn4H, hnHN, hnHK, hn2N, hg1H, _⟩ := hfields
      have hih := ih (k + 1) bIdx row n4L n4H nHN nHK n2N g1H (row :: revAcc)
        (by omega) (by omega) (by simpa [Nat.add_sub_cancel] using hord')
        (by simpa [Nat.add_sub_cancel] using hrowAt_k.symm)
        (by simp only [show k + 1 ≠ kStart by omega, ↓reduceIte, show k + 1 - 2 = k - 1 by omega]; rfl) (by simpa [Nat.add_sub_cancel] using hsteps')
        (fun hor => by
          have hoff_pos : 0 < k % blkSize := hor.resolve_left (by omega)
          have hoff_succ : k % blkSize = off + 1 :=
            mod_succ_of_pos (by omega) hblk_pos hoff_pos
          rw [Nat.add_sub_cancel, hoff_succ, hn4L, hn4H]
          have harg : 4 * (((off + 1 : ℕ) : ℝ)) / (fsiR : ℝ) = 4 * ((off : ℝ) / (fsiR : ℝ)) + 4 / (fsiR : ℝ) := by
            push_cast; ring
          rw [harg, Real.exp_add]
          exact ⟨mulLoN_sound hcur4.1 hs4L, mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le hcur4.2 hs4H⟩)
        (by
          rw [Nat.add_sub_cancel, hnHN]
          have h1 := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le heH_lo hsnH_lo
          have hexp : Real.exp (-(((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) * Real.exp (-(1 / (2 * (fsiR : ℝ)))) =
              Real.exp (-((k : ℝ) / (fsiR : ℝ)) / 2) := by
            rw [← Real.exp_add]; congr 1
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hfsiR.ne']; ring
          rwa [hexp] at h1)
        (by
          rw [Nat.add_sub_cancel, hnHN]
          have h1 := exp_step_contract (h := 1 / (2 * (fsiR : ℝ)))
            (by
              rw [one_div_le_one_div (by norm_num) (mul_pos two_pos hfsiR)]
              have : (fsiR : ℝ) ≤ 128 := by exact_mod_cast hfsi128
              linarith)
            (by
              rw [div_le_one (mul_pos two_pos hfsiR)]
              have : (1 : ℝ) ≤ (fsiR : ℝ) := by exact_mod_cast hfsi
              linarith)
            (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity))
            (by norm_num) (by norm_num) heH_hi hsnH_hi
          have hexp : Real.exp (-(((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) * Real.exp (-(1 / (2 * (fsiR : ℝ)))) =
              Real.exp (-((k : ℝ) / (fsiR : ℝ)) / 2) := by
            rw [← Real.exp_add]; congr 1
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hfsiR.ne']; ring
          rwa [hexp] at h1)
        (by
          rw [hnHK]
          have h1 := mulLoN_sound heK hsnHL
          have hexp : Real.exp (-((k : ℝ) / (fsiR : ℝ)) / 2) * Real.exp (-(1 / (2 * (fsiR : ℝ)))) =
              Real.exp (-(((k + 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) := by
            rw [← Real.exp_add]; congr 1; push_cast; field_simp [hfsiR.ne']; ring
          rwa [hexp] at h1)
        (by
          rw [Nat.add_sub_cancel, hn2N]
          have h1 := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le he2_lo hsn2_lo
          have hexp : Real.exp (-(2 * (((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) * Real.exp (-(2 / (fsiR : ℝ))) =
              Real.exp (-(2 * ((k : ℝ) / (fsiR : ℝ)))) := by
            rw [← Real.exp_add]; congr 1
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hfsiR.ne']; ring
          rwa [hexp] at h1)
        (by
          rw [Nat.add_sub_cancel, hn2N]
          have hS18 : (S18N : ℝ) = (10 : ℝ) ^ 18 := by unfold S18N; norm_num
          have hm := mulHiN_le_exact_add e2N sn2Hi
          have hp := mul_le_mul he2_hi hsn2_hi (by positivity) (by positivity)
          have hexp2 : Real.exp (-(2 / (fsiR : ℝ))) ≤ 1 - 1 / 512 := exp2_step_le_sub hfsi hfsi128
          have hE1 : Real.exp (-(2 * (((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          have hE0 : 0 ≤ Real.exp (-(2 * (((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) := (Real.exp_pos _).le
          have hexp : Real.exp (-(2 * (((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) * Real.exp (-(2 / (fsiR : ℝ))) =
              Real.exp (-(2 * ((k : ℝ) / (fsiR : ℝ)))) := by
            rw [← Real.exp_add]; congr 1
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hfsiR.ne']; ring
          rw [hS18] at hm hp ⊢; rw [← hexp]
          nlinarith only [hm, hp, hexp2, hE0, hE1])
        (fun _ => by
          rw [show k + 1 - 2 = k - 1 by omega, hg1H, hrow_eq]
          refine ⟨?_, eHalfN, e2N, rfl, heH_lo, he2_lo⟩
          rw [hoff_eq]; exact mulHiN_sound (Real.exp_pos _).le (by positivity) hcur4.2 le_rfl)
      have hidx : k + 1 - 1 + f' = k - 1 + (f' + 1) := by omega
      rw [hidx] at hih
      simpa only [hmOk] using hih
    · -- `mOk = false`: result `.1` stays `false`, only need `RRevOrdered`!
      clear hsr
      have hmF : mOk = false := Bool.eq_false_iff.mpr hmOk
      refine ⟨?_, fun ht => ?_⟩
      · have h := buildRTableLinLoop_ordered inv128Val fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
          f' (k + 1) ((k - 1) / blkSize) row n4L n4H nHN nHK n2N g1H mOk (row :: revAcc)
          (by simpa [Nat.add_sub_cancel] using hord') (by omega) (by omega)
        rwa [show k + 1 - 1 + f' = k - 1 + (f' + 1) by omega] at h
      · rw [hmF] at ht
        have hf := buildRTableLinLoop_mono_false inv128Val fsiR kStart blkSize tDen s4Lo s4Hi snHalfHi snHalfLo sn2Hi
          f' (k + 1) ((k - 1) / blkSize) row n4L n4H nHN nHK n2N g1H (row :: revAcc)
        rw [hf] at ht; exact absurd ht (by decide)

/-! ### 4.7 Quad Loop Invariant (`buildRTableQuadLoop_spec`) & Top-Level `buildRTable_spec` -/

private theorem exists_quad_step_fields
    (st : RRow × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × Bool)) :
    ∃ row n4L n4H n6L n6H n2NH nehL nehH nHN nHK nM8 g1H g2H g2L mOk,
      st = (row, (n4L, n4H, n6L, n6H, n2NH, nehL, nehH, nHN, nHK, nM8), (g1H, g2H, g2L, mOk)) := by
  rcases st with ⟨row, ⟨n4L, n4H, n6L, n6H, n2NH, nehL, nehH, nHN, nHK, nM8⟩, ⟨g1H, g2H, g2L, mOk⟩⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem buildRTableQuadLoop_spec (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsiR kStart tDen : ℕ} (hfsi : 0 < fsiR) (hdiv : fsiR ∣ 128) (htDen : 0 < tDen)
    (hkStart : 8 * fsiR + 1 ≤ kStart) :
    let blkSize := 2 * fsiR
    let s4Lo := (expPosLo18 4 fsiR).toNat
    let s4Hi := (expPosHi18 4 fsiR).toNat
    let s6Lo := (expPosLo18 6 fsiR).toNat
    let s6Hi := (expPosHi18 6 fsiR).toNat
    let shLo := (expPosLo18 1 (2 * fsiR)).toNat
    let shHi := (expPosHi18 1 (2 * fsiR)).toNat
    let snHalfHi := (expNegHi18 1 (2 * fsiR)).toNat
    let snHalfLo := (expNegLo18 1 (2 * fsiR)).toNat
    let sn1Hi := (expNegHi18 1 fsiR).toNat
    let sn2Hi := (expNegHi18 2 fsiR).toNat
    ∀ (steps k prevBlk : ℕ) (prev : RRow)
      (e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 : ℕ)
      (prevG1Hi prevG2Hi prevG2Lo : ℕ) (revAcc : List RRow),
      kStart ≤ k → k + steps ≤ 10000 * fsiR + 1 →
      RRevOrdered kStart (k - 1) revAcc →
      prev = rowAtRev (k - 1) revAcc (k - 1) →
      prevBlk = (if k = kStart then (kStart - 1) / blkSize else (k - 2) / blkSize) →
      RTableRowSteps fsiR kStart tDen false (k - 1) revAcc →
      (∀ m, kStart ≤ m → m ≤ k - 1 →
        let p := rowAtRev (k - 1) revAcc (m - 1); let r := rowAtRev (k - 1) revAcc m
        let rLo : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
        p.pk0 ≤ r.pk0 ∧
        binSurrMass fsiR m * ((nppMainHi 1 rLo + nppErr 1 rLo) - max 0 (nppMainLo 2 rLo - nppErr 2 rLo)) ≤
          ((r.pk0 - p.pk0 : ℕ) : ℝ) / (S18N : ℝ)) →
      (∀ m, kStart ≤ m → m ≤ k - 1 →
        let p := rowAtRev (k - 1) revAcc (m - 1); let r := rowAtRev (k - 1) revAcc m
        let rLo : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
        p.pk1Pos ≤ r.pk1Pos ∧ p.pk1Neg ≤ r.pk1Neg ∧
        binSurrMass fsiR m *
          (((nppMainHi 3 rLo + nppErr 3 rLo) - max 0 (nppMainLo 2 rLo - nppErr 2 rLo)) +
           ((nppMainHi 4 rLo + nppErr 4 rLo) - max 0 (nppMainLo 3 rLo - nppErr 3 rLo)) / 2 +
           ((nppMainHi 5 rLo + nppErr 5 rLo) - max 0 (nppMainLo 4 rLo - nppErr 4 rLo)) / 3 +
           ((nppMainHi 6 rLo + nppErr 6 rLo) - max 0 (nppMainLo 5 rLo - nppErr 5 rLo)) / 4) ≤
          (((r.pk1Pos - p.pk1Pos : ℕ) : ℝ) - ((r.pk1Neg - p.pk1Neg : ℕ) : ℝ)) / (S18N : ℝ)) →
      ((k = kStart ∨ 0 < (k - 1) % blkSize) →
        (e4Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (4 * (((k - 1) % blkSize : ℕ) : ℝ) / (fsiR : ℝ)) ∧
        Real.exp (4 * (((k - 1) % blkSize : ℕ) : ℝ) / (fsiR : ℝ)) ≤ (e4Hi : ℝ) / (S18N : ℝ) ∧
        (e6Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (6 * (((k - 1) % blkSize : ℕ) : ℝ) / (fsiR : ℝ)) ∧
        Real.exp (6 * (((k - 1) % blkSize : ℕ) : ℝ) / (fsiR : ℝ)) ≤ (e6Hi : ℝ) / (S18N : ℝ) ∧
        Real.exp (-(2 * (((k - 1) % blkSize : ℕ) : ℝ) / (fsiR : ℝ))) ≤ (e2NegHi : ℝ) / (S18N : ℝ)) →
      (ehLo : ℝ) / (S18N : ℝ) ≤ Real.exp (((k - kStart : ℕ) : ℝ) / (2 * (fsiR : ℝ))) →
      Real.exp (((k - kStart : ℕ) : ℝ) / (2 * (fsiR : ℝ))) ≤ (ehHi : ℝ) / (S18N : ℝ) →
      Real.exp (-(((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) ≤ (eHalfN : ℝ) / (S18N : ℝ) →
      (eHalfN : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13 →
      (eHalfKLo : ℝ) / (S18N : ℝ) ≤ Real.exp (-((k : ℝ) / (fsiR : ℝ)) / 2) →
      Real.exp (-((((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) ≤ (eM8 : ℝ) / (S18N : ℝ) →
      (eM8 : ℝ) / (S18N : ℝ) ≤ Real.exp (-((((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) + 1 / (10 : ℝ) ^ 12 →
      (kStart < k →
        Real.exp (4 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (prevBlk : ℝ))) * ((prev.p1LoAt : ℝ) / (S18N : ℝ)) ≤
          (prevG1Hi : ℝ) / (S18N : ℝ) ∧
        (prevG2Lo : ℝ) / (S18N : ℝ) ≤
          Real.exp (6 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (prevBlk : ℝ))) * ((prev.p2HiAt : ℝ) / (S18N : ℝ)) ∧
        Real.exp (6 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (prevBlk : ℝ))) * ((prev.p2HiAt : ℝ) / (S18N : ℝ)) ≤
          (prevG2Hi : ℝ) / (S18N : ℝ) ∧
        ∃ eH1 eM8_1 : ℕ,
          (prev.p1LoAt, prev.p2HiAt) =
            quadRemEffPair (normPrimePowerNat18 (k - 2) fsiR 1 eH1 (mulHiN eM8_1 eM8_1)).1
                           (normPrimePowerNat18 (k - 2) fsiR 2 eH1 (mulHiN (mulHiN eM8_1 eM8_1) eM8_1)).2 ∧
          Real.exp (-(((k - 2 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) ≤ (eH1 : ℝ) / (S18N : ℝ) ∧
          (eH1 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((k - 2 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13 ∧
          Real.exp (-((((k - 2 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) ≤ (eM8_1 : ℝ) / (S18N : ℝ) ∧
          (eM8_1 : ℝ) / (S18N : ℝ) ≤ Real.exp (-((((k - 2 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) + 1 / (10 : ℝ) ^ 12) →
      let res := buildRTableQuadLoop inv128Val fsiR kStart blkSize tDen
        s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
        steps k prevBlk prev (e4Lo, e4Hi, e6Lo, e6Hi, e2NegHi, ehLo, ehHi, eHalfN, eHalfKLo, eM8)
        (prevG1Hi, prevG2Hi, prevG2Lo, true) revAcc
      RRevOrdered kStart (k - 1 + steps) res.2 ∧
      (res.1 = true →
        RTableRowSteps fsiR kStart tDen false (k - 1 + steps) res.2 ∧
        (∀ m, kStart ≤ m → m ≤ k - 1 + steps →
          let p := rowAtRev (k - 1 + steps) res.2 (m - 1); let r := rowAtRev (k - 1 + steps) res.2 m
          let rLo : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
          p.pk0 ≤ r.pk0 ∧
          binSurrMass fsiR m * ((nppMainHi 1 rLo + nppErr 1 rLo) - max 0 (nppMainLo 2 rLo - nppErr 2 rLo)) ≤
            ((r.pk0 - p.pk0 : ℕ) : ℝ) / (S18N : ℝ)) ∧
        (∀ m, kStart ≤ m → m ≤ k - 1 + steps →
          let p := rowAtRev (k - 1 + steps) res.2 (m - 1); let r := rowAtRev (k - 1 + steps) res.2 m
          let rLo : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
          p.pk1Pos ≤ r.pk1Pos ∧ p.pk1Neg ≤ r.pk1Neg ∧
          binSurrMass fsiR m *
            (((nppMainHi 3 rLo + nppErr 3 rLo) - max 0 (nppMainLo 2 rLo - nppErr 2 rLo)) +
             ((nppMainHi 4 rLo + nppErr 4 rLo) - max 0 (nppMainLo 3 rLo - nppErr 3 rLo)) / 2 +
             ((nppMainHi 5 rLo + nppErr 5 rLo) - max 0 (nppMainLo 4 rLo - nppErr 4 rLo)) / 3 +
             ((nppMainHi 6 rLo + nppErr 6 rLo) - max 0 (nppMainLo 5 rLo - nppErr 5 rLo)) / 4) ≤
            (((r.pk1Pos - p.pk1Pos : ℕ) : ℝ) - ((r.pk1Neg - p.pk1Neg : ℕ) : ℝ)) / (S18N : ℝ))) := by
  intro blkSize s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi steps
  have hfsi128 : fsiR ≤ 128 := Nat.le_of_dvd (by decide) hdiv
  have hfsiR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsi
  have hs4L : (s4Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (4 / (fsiR : ℝ)) := by simpa using expPosLo18_toNat_sound (num := 4) hfsi (by omega)
  have hs4H : Real.exp (4 / (fsiR : ℝ)) ≤ (s4Hi : ℝ) / (S18N : ℝ) := by simpa using expPosHi18_toNat_sound (num := 4) hfsi (by omega)
  have hs6L : (s6Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (6 / (fsiR : ℝ)) := by simpa using expPosLo18_toNat_sound (num := 6) hfsi (by omega)
  have hs6H : Real.exp (6 / (fsiR : ℝ)) ≤ (s6Hi : ℝ) / (S18N : ℝ) := by simpa using expPosHi18_toNat_sound (num := 6) hfsi (by omega)
  have hshL : (shLo : ℝ) / (S18N : ℝ) ≤ Real.exp (1 / (2 * (fsiR : ℝ))) := by
    have h := expPosLo18_toNat_sound (num := 1) (den := 2 * fsiR) (by omega) (by omega)
    rwa [show ((1 : ℕ) : ℝ) / ((2 * fsiR : ℕ) : ℝ) = 1 / (2 * (fsiR : ℝ)) by push_cast; rfl] at h
  have hshH : Real.exp (1 / (2 * (fsiR : ℝ))) ≤ (shHi : ℝ) / (S18N : ℝ) := by
    have h := expPosHi18_toNat_sound (num := 1) (den := 2 * fsiR) (by omega) (by omega)
    rwa [show ((1 : ℕ) : ℝ) / ((2 * fsiR : ℕ) : ℝ) = 1 / (2 * (fsiR : ℝ)) by push_cast; rfl] at h
  have hsnH_lo : Real.exp (-(1 / (2 * (fsiR : ℝ)))) ≤ (snHalfHi : ℝ) / (S18N : ℝ) := by
    have h := expNegHi18_toNat_sound 1 (den := 2 * fsiR) (by omega)
    rwa [show -(((1 : ℕ) : ℝ) / ((2 * fsiR : ℕ) : ℝ)) = -(1 / (2 * (fsiR : ℝ))) by push_cast; rfl] at h
  have hsnHL : (snHalfLo : ℝ) / (S18N : ℝ) ≤ Real.exp (-(1 / (2 * (fsiR : ℝ)))) := by
    have h := expNegLo18_toNat_sound (num := 1) (den := 2 * fsiR) (by omega) (by omega)
    rwa [show -(((1 : ℕ) : ℝ) / ((2 * fsiR : ℕ) : ℝ)) = -(1 / (2 * (fsiR : ℝ))) by push_cast; rfl] at h
  have hsn1_lo : Real.exp (-(1 / (fsiR : ℝ))) ≤ (sn1Hi : ℝ) / (S18N : ℝ) := by simpa using expNegHi18_toNat_sound 1 hfsi
  have hsn2_lo : Real.exp (-(2 / (fsiR : ℝ))) ≤ (sn2Hi : ℝ) / (S18N : ℝ) := by simpa using expNegHi18_toNat_sound 2 hfsi
  obtain ⟨hsnH_hi, hsn1_hi, _⟩ := expNegHi18_step_tight hfsi hdiv
  change (snHalfHi : ℝ) / (S18N : ℝ) ≤ _ at hsnH_hi
  change (sn1Hi : ℝ) / (S18N : ℝ) ≤ _ at hsn1_hi
  clear_value s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
  induction steps with
  | zero =>
    intro k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ revAcc _ _ hord _ _ hsteps henv0 henv1 _ _ _ _ _ _ _ _ _
    dsimp only
    rw [buildRTableQuadLoop_zero, Nat.add_zero]
    exact ⟨hord, fun _ => ⟨hsteps, henv0, henv1⟩⟩
  | succ f' ih => as_aux_lemma =>
    intro k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 prevG1Hi prevG2Hi prevG2Lo revAcc
      hkS hbound hord hprev hprevBlk hsteps henv0 henv1 he46 hehL hehH heH_lo heH_hi heK heM_lo heM_hi hprevG
    dsimp only
    obtain ⟨row, n4L, n4H, n6L, n6H, n2NH, nehL, nehH, nHN, nHK, nM8, g1H, g2H, g2L, mOk, hsr⟩ :=
      exists_quad_step_fields (stepRRowQuad inv128Val fsiR kStart blkSize tDen
        s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
        k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 prevG1Hi prevG2Hi prevG2Lo true)
    rw [buildRTableQuadLoop_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsr]
    as_aux_lemma =>
      have hrow_k : row.k = k := by
        have h := stepRRowQuad_k_ok inv128Val fsiR kStart blkSize tDen
          s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
          k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 prevG1Hi prevG2Hi prevG2Lo true
        rw [hsr] at h; exact h
      have hord' : RRevOrdered kStart k (row :: revAcc) := rRevOrdered_cons (by omega) hkS hrow_k hord
      have hrowAt_k : rowAtRev k (row :: revAcc) k = row := rowAtRev_cons_self k row revAcc
      have hrowAt_lt : ∀ m, m < k → rowAtRev k (row :: revAcc) m = rowAtRev (k - 1) revAcc m :=
        fun _ hm => rowAtRev_cons_lt row revAcc hm
      have hk2 : 2 ≤ k := by clear hsr; omega
      have hprev_eq : rowAtRev k (row :: revAcc) (k - 1) = prev := by
        rw [hrowAt_lt (k - 1) (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk2) Nat.zero_lt_one), hprev]
      by_cases hmOk : mOk = true
      · as_aux_lemma =>
        have hS := S18N_real_pos
        let bIdx := (k - 1) / blkSize
        let off := (k - 1) % blkSize
        have hblk_pos : 0 < blkSize := Nat.mul_pos (by decide) hfsi
        have hoff_eq : ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ) = (off : ℝ) / (fsiR : ℝ) := by
          have hdm := Nat.div_add_mod (k - 1) blkSize
          have hR : ((2 * fsiR : ℕ) : ℝ) * (bIdx : ℝ) + (off : ℝ) = ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hdm
          push_cast at hR; field_simp [hfsiR.ne']; linarith
        let isNewBlk := (k == kStart) || (bIdx != prevBlk)
        have hisNew_iff : isNewBlk = true ↔ (k = kStart ∨ k = bIdx * blkSize + 1) :=
          isNewBlk_iff_aux hblk_pos hkS hk2 hprevBlk
        let cur4Lo := if isNewBlk then (if k == kStart then e4Lo else S18N) else e4Lo
        let cur4Hi := if isNewBlk then (if k == kStart then e4Hi else S18N) else e4Hi
        let cur6Lo := if isNewBlk then (if k == kStart then e6Lo else S18N) else e6Lo
        let cur6Hi := if isNewBlk then (if k == kStart then e6Hi else S18N) else e6Hi
        let cur2NegHi := if isNewBlk then (if k == kStart then e2NegHi else S18N) else e2NegHi
        have hcur46 :
            (cur4Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (4 * ((off : ℝ) / (fsiR : ℝ))) ∧
            Real.exp (4 * ((off : ℝ) / (fsiR : ℝ))) ≤ (cur4Hi : ℝ) / (S18N : ℝ) ∧
            (cur6Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (6 * ((off : ℝ) / (fsiR : ℝ))) ∧
            Real.exp (6 * ((off : ℝ) / (fsiR : ℝ))) ≤ (cur6Hi : ℝ) / (S18N : ℝ) ∧
            Real.exp (-(2 * ((off : ℝ) / (fsiR : ℝ)))) ≤ (cur2NegHi : ℝ) / (S18N : ℝ) := by
          by_cases hkEq : k = kStart
          · have h1 := he46 (Or.inl hkEq)
            have hnb : isNewBlk = true := hisNew_iff.mpr (Or.inl hkEq)
            dsimp [cur4Lo, cur4Hi, cur6Lo, cur6Hi, cur2NegHi]; simp only [hnb, hkEq, beq_self_eq_true, ↓reduceIte]
            simpa [mul_div_assoc] using h1
          · by_cases hoff0 : off = 0
            · have hstart : k = bIdx * blkSize + 1 := by
                have hdm : blkSize * bIdx + off = k - 1 := Nat.div_add_mod (k - 1) blkSize
                rw [mul_comm, hoff0, Nat.add_zero] at hdm
                exact (Nat.sub_eq_iff_eq_add (Nat.le_of_lt (Nat.lt_of_lt_of_le (by decide) hk2))).mp hdm.symm
              have hnb : isNewBlk = true := hisNew_iff.mpr (Or.inr hstart)
              dsimp [cur4Lo, cur4Hi, cur6Lo, cur6Hi, cur2NegHi]
              simp only [hnb, beq_false_of_ne hkEq, Bool.false_eq_true, ↓reduceIte, hoff0, Nat.cast_zero, zero_div, mul_zero, neg_zero, Real.exp_zero, div_self hS.ne']
              exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
            · have h1 := he46 (Or.inr (Nat.pos_of_ne_zero hoff0))
              have hnb : isNewBlk = false := Bool.eq_false_iff.mpr fun ht => by
                rcases hisNew_iff.mp ht with h | h
                · exact hkEq h
                · have : off = 0 := by
                    dsimp [off]
                    rw [show k - 1 = bIdx * blkSize by rw [h, Nat.add_sub_cancel], Nat.mul_mod_left]
                  exact hoff0 this
              dsimp [cur4Lo, cur4Hi, cur6Lo, cur6Hi, cur2NegHi]; simp only [hnb, Bool.false_eq_true, ↓reduceIte]
              simpa [mul_div_assoc] using h1
        as_aux_lemma =>
          let rLo : ℝ := ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)
          set em2 := mulHiN eM8 eM8
          set em3 := mulHiN em2 eM8
          set em4 := mulHiN em3 eM8
          set em5 := mulHiN em4 eM8
          set em6 := mulHiN em5 eM8
          set em7 := mulHiN em6 eM8
          have hem_ge :
              Real.exp (-(2 * (rLo - 8))) ≤ (em2 : ℝ) / (S18N : ℝ) ∧
              Real.exp (-(3 * (rLo - 8))) ≤ (em3 : ℝ) / (S18N : ℝ) ∧
              Real.exp (-(4 * (rLo - 8))) ≤ (em4 : ℝ) / (S18N : ℝ) ∧
              Real.exp (-(5 * (rLo - 8))) ≤ (em5 : ℝ) / (S18N : ℝ) ∧
              Real.exp (-(6 * (rLo - 8))) ≤ (em6 : ℝ) / (S18N : ℝ) ∧
              Real.exp (-(7 * (rLo - 8))) ≤ (em7 : ℝ) / (S18N : ℝ) := by
            have hstepE : ∀ {m a : ℕ}, Real.exp (-((m : ℝ) * (rLo - 8))) ≤ (a : ℝ) / (S18N : ℝ) →
                Real.exp (-(((m + 1 : ℕ) : ℝ) * (rLo - 8))) ≤ (mulHiN a eM8 : ℝ) / (S18N : ℝ) := by
              intro m a ha
              have h := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le ha heM_lo
              rwa [← Real.exp_add, show -((m : ℝ) * (rLo - 8)) + -(rLo - 8) = -(((m + 1 : ℕ) : ℝ) * (rLo - 8)) by push_cast; ring] at h
            have h2 := hstepE (m := 1) (by simpa using heM_lo)
            have h3 := hstepE (m := 2) h2
            have h4 := hstepE (m := 3) h3
            have h5 := hstepE (m := 4) h4
            have h6 := hstepE (m := 5) h5
            have h7 := hstepE (m := 6) h6
            exact ⟨by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5, by simpa using h6, by simpa using h7⟩
          have hr8 : 8 * fsiR ≤ k - 1 := by clear hsr; omega
          have hp1 := normPrimePowerNat18_sound hGRH hfsi (k := 1) (by decide) (by decide) hr8 heH_lo (by simpa using hem_ge.1)
          have hp2 := normPrimePowerNat18_sound hGRH hfsi (k := 2) (by decide) (by decide) hr8 heH_lo (by simpa using hem_ge.2.1)
          have hp3 := normPrimePowerNat18_sound hGRH hfsi (k := 3) (by decide) (by decide) hr8 heH_lo (by simpa using hem_ge.2.2.1)
          have hp4 := normPrimePowerNat18_sound hGRH hfsi (k := 4) (by decide) (by decide) hr8 heH_lo (by simpa using hem_ge.2.2.2.1)
          have hp5 := normPrimePowerNat18_sound hGRH hfsi (k := 5) (by decide) (by decide) hr8 heH_lo (by simpa using hem_ge.2.2.2.2.1)
          have hp6 := normPrimePowerNat18_sound hGRH hfsi (k := 6) (by decide) (by decide) hr8 heH_lo (by simpa using hem_ge.2.2.2.2.2)
          as_aux_lemma =>
            rw [stepRRowQuad_eq_gen] at hsr
            set npp := normPrimePowerNat18 with hnpp_def
            clear_value npp
            as_aux_lemma =>
              set p1 := npp (k - 1) fsiR 1 eHalfN em2
              set p2 := npp (k - 1) fsiR 2 eHalfN em3
              set p3 := npp (k - 1) fsiR 3 eHalfN em4
              set p4 := npp (k - 1) fsiR 4 eHalfN em5
              set p5 := npp (k - 1) fsiR 5 eHalfN em6
              set p6 := npp (k - 1) fsiR 6 eHalfN em7
              set b0 := p1.2 - p2.1
              set b1I : ℤ := ((p3.2 : ℤ) - (p2.1 : ℤ)) + ceilDivS ((p4.2 : ℤ) - (p3.1 : ℤ)) 2 +
                ceilDivS ((p5.2 : ℤ) - (p4.1 : ℤ)) 3 + ceilDivS ((p6.2 : ℤ) - (p5.1 : ℤ)) 4
              set qEff := quadRemEffPair p1.1 p2.2
              have hfields :
                  let (mLo, mHi) := gridBinMassBoundsN inv128Val fsiR k
                  let dk := k - kStart
                  let t1H := ceilDivN (dk * S18N) tDen; let t1L := (dk * S18N) / tDen
                  let t2H := mulHiN t1H t1H; let t2L := mulLoN t1L t1L
                  let t3H := mulHiN t2H t1H; let t3L := mulLoN t2L t1L
                  let t4H := mulHiN t3H t1H; let t4L := mulLoN t3L t1L
                  let t5H := mulHiN t4H t1H; let t5L := mulLoN t4L t1L
                  let t6H := mulHiN t5H t1H; let t6L := mulLoN t5L t1L
                  let pk1Pair := match b1I with
                    | .ofNat v => (prev.pk1Pos + mulHiN mHi v, prev.pk1Neg)
                    | .negSucc v => (prev.pk1Pos, prev.pk1Neg + mulLoN mLo (v + 1))
                  let g1Lo := mulLoN cur4Lo qEff.1; let g1Hi := mulHiN cur4Hi qEff.1
                  let g2Lo := mulLoN cur6Lo qEff.2; let g2Hi := mulHiN cur6Hi qEff.2
                  let rhLo18 := (k * S18N) / fsiR
                  row = ⟨k, prev.pk0 + mulHiN mHi b0, pk1Pair.1, pk1Pair.2,
                    prev.pe0 + mulHiN mHi ehHi, prev.pe1 + mulLoN mLo (mulLoN rhLo18 ehLo),
                    ⟨prev.pmH.p0 + mHi, prev.pmH.p1 + mulHiN mHi t1H, prev.pmH.p2 + mulHiN mHi t2H,
                     prev.pmH.p3 + mulHiN mHi t3H, prev.pmH.p4 + mulHiN mHi t4H, prev.pmH.p5 + mulHiN mHi t5H,
                     prev.pmH.p6 + mulHiN mHi t6H⟩,
                    ⟨prev.pmL.p0 + mLo, prev.pmL.p1 + mulLoN mLo t1L, prev.pmL.p2 + mulLoN mLo t2L,
                     prev.pmL.p3 + mulLoN mLo t3L, prev.pmL.p4 + mulLoN mLo t4L, prev.pmL.p5 + mulLoN mLo t5L,
                     prev.pmL.p6 + mulLoN mLo t6L⟩,
                    (if isNewBlk then 0 else prev.pr1B) + mulLoN mLo g1Lo,
                    (if isNewBlk then 0 else prev.pr2B) + mulHiN mHi g2Hi,
                    qEff.1, qEff.2, eHalfKLo⟩ ∧
                  n4L = mulLoN cur4Lo s4Lo ∧ n4H = mulHiN cur4Hi s4Hi ∧
                  n6L = mulLoN cur6Lo s6Lo ∧ n6H = mulHiN cur6Hi s6Hi ∧
                  n2NH = mulHiN cur2NegHi sn2Hi ∧ nehL = mulLoN ehLo shLo ∧ nehH = mulHiN ehHi shHi ∧
                  nHN = mulHiN eHalfN snHalfHi ∧ nHK = mulLoN eHalfKLo snHalfLo ∧ nM8 = mulHiN eM8 sn1Hi ∧
                  g1H = g1Hi ∧ g2H = g2Hi ∧ g2L = g2Lo ∧
                  (isNewBlk = false → 19 * fsiR < k →
                    prevG1Hi ≤ g1Lo ∧ prevG2Hi ≤ g2Lo ∧ mulHiN cur2NegHi (g2Hi - prevG2Lo) ≤ g1Lo - prevG1Hi) := by
                obtain ⟨hr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
                  stepRRowQuadGen_fields npp inv128Val fsiR kStart blkSize tDen
                    s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
                    k prevBlk prev e4Lo e4Hi e6Lo e6Hi e2NegHi ehLo ehHi eHalfN eHalfKLo eM8 prevG1Hi prevG2Hi prevG2Lo
                    row n4L n4H n6L n6H n2NH nehL nehH nHN nHK nM8 g1H g2H g2L mOk hsr
                exact ⟨hr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14 hmOk⟩
              clear hsr
              as_aux_lemma =>
                rcases hgb : gridBinMassBoundsN inv128Val fsiR k with ⟨mLo, mHi⟩
                rw [hgb] at hfields; dsimp only at hfields
                -- Build `RTableRowSteps` at `k`
                have hsteps' : RTableRowSteps fsiR kStart tDen false k (row :: revAcc) := by as_aux_lemma =>
                  obtain ⟨hrow_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, hmo_check⟩ := hfields
                  have hpm := pm7_step_bounds (fsiR := fsiR) (kStart := kStart) htDen hk2 prev
                  rw [hgb] at hpm; dsimp only at hpm
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro m hm1 hm2
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
                      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                             Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
                    · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pmH_mono m hm1 (by omega)
                  · intro m hm1 hm2
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
                      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                             Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
                    · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pmL_mono m hm1 (by omega)
                  · intro m hm1 hm2
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
                      simpa only [Nat.add_sub_cancel_left] using hpm
                    · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pm_step m hm1 (by omega)
                  · intro m hm1 hm2
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
                      refine ⟨Nat.le_add_right _ _, ?_⟩
                      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
                      have hdiff_nn : 0 ≤ normPrimePowerReal 1 rLo - normPrimePowerReal 2 rLo := by
                        unfold normPrimePowerReal
                        have hle : (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp rLo))).filter Nat.Prime, (p : ℝ) ^ 2) / Real.exp (((2 + 1 : ℕ) : ℝ) * rLo) ≤
                            (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp rLo))).filter Nat.Prime, (p : ℝ) ^ 1) / Real.exp (((1 + 1 : ℕ) : ℝ) * rLo) := by
                          rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), Finset.sum_mul, Finset.sum_mul]
                          refine Finset.sum_le_sum fun p hp => ?_
                          simp only [Finset.mem_filter, Finset.mem_Icc] at hp
                          have hp_le : (p : ℝ) ≤ Real.exp rLo := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
                          have hexp : Real.exp (((2 + 1 : ℕ) : ℝ) * rLo) = Real.exp rLo * Real.exp (((1 + 1 : ℕ) : ℝ) * rLo) := by
                            rw [← Real.exp_add]; congr 1; push_cast; ring
                          rw [hexp, pow_two, pow_one]
                          have := mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg p)
                          have := mul_le_mul_of_nonneg_right this (Real.exp_pos (((1 + 1 : ℕ) : ℝ) * rLo)).le
                          linarith
                        linarith
                      have hb0_ge : normPrimePowerReal 1 rLo - normPrimePowerReal 2 rLo ≤ (b0 : ℝ) / (S18N : ℝ) := by
                        dsimp [b0]
                        have hp12 : p2.1 ≤ p1.2 := by
                          have hR : (p2.1 : ℝ) ≤ (p1.2 : ℝ) := by
                            have := hp2.2.2.1; have := hp1.2.2.2
                            have hle : (p2.1 : ℝ) / (S18N : ℝ) ≤ (p1.2 : ℝ) / (S18N : ℝ) := by linarith
                            rwa [div_le_div_iff_of_pos_right hS] at hle
                          exact_mod_cast hR
                        rw [Nat.cast_sub hp12, sub_div]; linarith [hp1.2.2.2, hp2.2.2.1]
                      exact mulHiN_sound (binSurrMass_nonneg hk2) hdiff_nn hpm.1.2 hb0_ge
                    · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pk0_step m hm1 (by omega)
                  · intro _ m hm1 hm2
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
                      have hb1_ge : (normPrimePowerReal 3 rLo - normPrimePowerReal 2 rLo) +
                          (normPrimePowerReal 4 rLo - normPrimePowerReal 3 rLo) / 2 +
                          (normPrimePowerReal 5 rLo - normPrimePowerReal 4 rLo) / 3 +
                          (normPrimePowerReal 6 rLo - normPrimePowerReal 5 rLo) / 4 ≤ (b1I : ℝ) / (S18N : ℝ) := by
                        dsimp only [b1I]
                        have hc2 : ((p4.2 : ℝ) / (S18N : ℝ) - (p3.1 : ℝ) / (S18N : ℝ)) / 2 ≤
                            ((ceilDivS ((p4.2 : ℤ) - (p3.1 : ℤ)) 2 : ℤ) : ℝ) / (S18N : ℝ) := by
                          have h := div_le_div_of_nonneg_right (le_ceilDivS ((p4.2 : ℤ) - (p3.1 : ℤ)) (by decide : 0 < 2)) hS.le
                          have hL : ((p4.2 : ℝ) / (S18N : ℝ) - (p3.1 : ℝ) / (S18N : ℝ)) / 2 =
                              ((((p4.2 : ℤ) - (p3.1 : ℤ) : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) / (S18N : ℝ) := by push_cast; ring
                          rwa [hL]
                        have hc3 : ((p5.2 : ℝ) / (S18N : ℝ) - (p4.1 : ℝ) / (S18N : ℝ)) / 3 ≤
                            ((ceilDivS ((p5.2 : ℤ) - (p4.1 : ℤ)) 3 : ℤ) : ℝ) / (S18N : ℝ) := by
                          have h := div_le_div_of_nonneg_right (le_ceilDivS ((p5.2 : ℤ) - (p4.1 : ℤ)) (by decide : 0 < 3)) hS.le
                          have hL : ((p5.2 : ℝ) / (S18N : ℝ) - (p4.1 : ℝ) / (S18N : ℝ)) / 3 =
                              ((((p5.2 : ℤ) - (p4.1 : ℤ) : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) / (S18N : ℝ) := by push_cast; ring
                          rwa [hL]
                        have hc4 : ((p6.2 : ℝ) / (S18N : ℝ) - (p5.1 : ℝ) / (S18N : ℝ)) / 4 ≤
                            ((ceilDivS ((p6.2 : ℤ) - (p5.1 : ℤ)) 4 : ℤ) : ℝ) / (S18N : ℝ) := by
                          have h := div_le_div_of_nonneg_right (le_ceilDivS ((p6.2 : ℤ) - (p5.1 : ℤ)) (by decide : 0 < 4)) hS.le
                          have hL : ((p6.2 : ℝ) / (S18N : ℝ) - (p5.1 : ℝ) / (S18N : ℝ)) / 4 =
                              ((((p6.2 : ℤ) - (p5.1 : ℤ) : ℤ) : ℝ) / ((4 : ℕ) : ℝ)) / (S18N : ℝ) := by push_cast; ring
                          rwa [hL]
                        simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, add_div, sub_div]
                        linarith [hp2.2.2.1, hp3.2.2.1, hp3.2.2.2, hp4.2.2.1, hp4.2.2.2, hp5.2.2.1, hp5.2.2.2, hp6.2.2.2, hc2, hc3, hc4]
                      have hstep_b1 := evalPoly7_pick_sound hb1_ge (binSurrMass_nonneg hk2) hpm.1.1 hpm.1.2
                      cases hb1c : b1I with
                      | ofNat v =>
                        simp only [hb1c] at hstep_b1 ⊢
                        refine ⟨Nat.le_add_right _ _, le_rfl, ?_⟩
                        simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.cast_zero, sub_zero]
                        rw [mulHiN_comm]; simpa [mul_comm] using hstep_b1
                      | negSucc v =>
                        simp only [hb1c] at hstep_b1 ⊢
                        refine ⟨le_rfl, Nat.le_add_right _ _, ?_⟩
                        simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.cast_zero, zero_sub]
                        rw [mulLoN_comm]; simpa [mul_comm] using hstep_b1
                    · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pk1_step rfl m hm1 (by omega)
                  · intro _ m hm1 hm2
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
                      refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, ?_, ?_⟩
                      · simp only [Nat.add_sub_cancel_left]
                        have harg : ((k : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2 = ((k - kStart : ℕ) : ℝ) / (2 * (fsiR : ℝ)) := by
                          rw [Nat.cast_sub hkS]; field_simp [hfsiR.ne']
                        rw [harg]
                        exact mulHiN_sound (binSurrMass_nonneg hk2) (Real.exp_pos _).le hpm.1.2 hehH
                      · simp only [Nat.add_sub_cancel_left]
                        have harg : ((k : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2 = ((k - kStart : ℕ) : ℝ) / (2 * (fsiR : ℝ)) := by
                          rw [Nat.cast_sub hkS]; field_simp [hfsiR.ne']
                        rw [harg]
                        have hrh : (((k * S18N) / fsiR : ℕ) : ℝ) / (S18N : ℝ) ≤ (k : ℝ) / (fsiR : ℝ) := by
                          rw [div_le_iff₀ hS]
                          have h := floorDivN_le (k * S18N) hfsi; push_cast at h; rwa [mul_div_right_comm] at h
                        have hm1 := mulLoN_sound hrh hehL
                        have hm2 := mulLoN_sound hpm.1.1 hm1
                        rwa [← mul_assoc] at hm2
                    · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.pe_step rfl m hm1 (by omega)
                  · intro m hm1 hm2
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hrow_eq]; exact heK
                    · rw [hrowAt_lt m (by omega)]; exact hsteps.eHalfKLo_le m hm1 (by omega)
                  · intro m hm1 hm2
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hrow_eq]
                      rename_i x y
                      intro hx0 hxy hy1
                      have hq := quad_rem_eff_lower p1.1 p2.2 hx0 hxy hy1
                      have hdiv := div_le_div_of_nonneg_right hq hS.le
                      have hrewL : (((quadRemEffPair p1.1 p2.2).1 : ℝ) * x ^ 2 - ((quadRemEffPair p1.1 p2.2).2 : ℝ) * x ^ 3) / (S18N : ℝ) =
                          (((quadRemEffPair p1.1 p2.2).1 : ℝ) / (S18N : ℝ)) * x ^ 2 - (((quadRemEffPair p1.1 p2.2).2 : ℝ) / (S18N : ℝ)) * x ^ 3 := by ring
                      rw [hrewL] at hdiv
                      refine hdiv.trans ?_
                      rw [← max_div_div_right hS.le, zero_div]
                      refine max_le_max le_rfl ?_
                      have hrewR : ((p1.1 : ℝ) * y ^ 2 - (p2.2 : ℝ) * y ^ 3) / (S18N : ℝ) =
                          ((p1.1 : ℝ) / (S18N : ℝ)) * y ^ 2 - ((p2.2 : ℝ) / (S18N : ℝ)) * y ^ 3 := by ring
                      rw [hrewR]
                      have h1 := mul_le_mul_of_nonneg_right hp1.2.2.1 (sq_nonneg y)
                      have h2 := mul_le_mul_of_nonneg_right hp2.2.2.2 (pow_nonneg (hx0.trans hxy) 3)
                      linarith only [h1, h2]
                    · rw [hrowAt_lt m (by omega)]; exact hsteps.p12_bounds m hm1 (by omega)
                  · intro m hm1 hm2
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]; dsimp only
                      have hiff : (k = kStart ∨ k = bIdx * blkSize + 1) ↔ isNewBlk = true := hisNew_iff.symm
                      refine ⟨fun hns => ?_, ?_, fun _ => ?_⟩
                      · have hf : isNewBlk = false := Bool.eq_false_iff.mpr (fun ht => hns (hisNew_iff.mp ht))
                        simp only [hf, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _⟩
                      · have hg1 : (mulLoN cur4Lo qEff.1 : ℝ) / (S18N : ℝ) ≤
                            Real.exp (4 * (rLo - 2 * (bIdx : ℝ))) * ((qEff.1 : ℝ) / (S18N : ℝ)) := by
                          rw [hoff_eq]; exact mulLoN_sound hcur46.1 le_rfl
                        have hstep_le := mulLoN_sound hpm.1.1 hg1
                        have hh : (k = kStart ∨ k = (k - 1) / (2 * fsiR) * (2 * fsiR) + 1) ↔ isNewBlk = true := hiff
                        by_cases hst : isNewBlk = true
                        · simp only [hh, hst, ↓reduceIte, zero_add]
                          simpa only [mul_assoc] using hstep_le
                        · have hf := Bool.eq_false_iff.mpr hst
                          simp only [hh, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
                          simpa only [mul_assoc] using hstep_le
                      · have hg2 : Real.exp (6 * (rLo - 2 * (bIdx : ℝ))) * ((qEff.2 : ℝ) / (S18N : ℝ)) ≤
                            (mulHiN cur6Hi qEff.2 : ℝ) / (S18N : ℝ) := by
                          rw [hoff_eq]; exact mulHiN_sound (Real.exp_pos _).le (by positivity) hcur46.2.2.2.1 le_rfl
                        have hstep_ge := mulHiN_sound (binSurrMass_nonneg hk2) (by positivity) hpm.1.2 hg2
                        have hh : (k = kStart ∨ k = (k - 1) / (2 * fsiR) * (2 * fsiR) + 1) ↔ isNewBlk = true := hiff
                        by_cases hst : isNewBlk = true
                        · simp only [hh, hst, ↓reduceIte, zero_add]
                          simpa only [mul_assoc] using hstep_ge
                        · have hf := Bool.eq_false_iff.mpr hst
                          simp only [hh, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
                          simpa only [mul_assoc] using hstep_ge
                    · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.blk_step m hm1 (by omega)
                  · intro m hm1 hm2 hm19; dsimp only; intro v hv
                    by_cases heq : m = k
                    · subst m; rw [hrowAt_k, hprev_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
                      by_cases hnb : isNewBlk = true
                      · -- Block boundary via `stepRRowQuad_mono_block_bdy`!
                        have hkStart_ne : k ≠ kStart := by omega
                        have hstart : k = bIdx * blkSize + 1 := (hisNew_iff.mp hnb).resolve_left hkStart_ne
                        have hstart' : k = 2 * bIdx * fsiR + 1 := by simpa only [blkSize, Nat.mul_left_comm, Nat.mul_assoc] using hstart
                        have hb10 : 10 ≤ bIdx := by
                          by_contra! h
                          have hle := Nat.mul_le_mul_right fsiR (show 2 * bIdx ≤ 18 by omega)
                          omega
                        have hb5k : bIdx ≤ 5000 := by
                          by_contra! h
                          have hle := Nat.mul_le_mul_right fsiR (show 10002 ≤ 2 * bIdx by omega)
                          omega
                        obtain ⟨_, _, _, eH1, eM8_1, hq1_eq, heH1_lo, heH1_hi, heM1_lo, heM1_hi⟩ := hprevG hm1
                        have hrN1 : k - 2 = 2 * bIdx * fsiR - 1 := by omega
                        have hrN2 : k - 1 = 2 * bIdx * fsiR := by omega
                        rw [hnpp_def] at hq1_eq
                        have hp1 : prev.p1LoAt = (quadRemEffPair (normPrimePowerNat18 (k - 2) fsiR 1 eH1 (mulHiN eM8_1 eM8_1)).1
                            (normPrimePowerNat18 (k - 2) fsiR 2 eH1 (mulHiN (mulHiN eM8_1 eM8_1) eM8_1)).2).1 := congrArg Prod.fst hq1_eq
                        have hp2 : prev.p2HiAt = (quadRemEffPair (normPrimePowerNat18 (k - 2) fsiR 1 eH1 (mulHiN eM8_1 eM8_1)).1
                            (normPrimePowerNat18 (k - 2) fsiR 2 eH1 (mulHiN (mulHiN eM8_1 eM8_1) eM8_1)).2).2 := congrArg Prod.snd hq1_eq
                        rw [hp1, hp2, hrow_eq]; dsimp only [qEff, p1, p2, em2, em3]; rw [hnpp_def]
                        rw [hrN1] at heH1_lo heH1_hi heM1_lo heM1_hi ⊢
                        rw [hrN2] at heH_hi heM_hi hv ⊢
                        exact stepRRowQuad_mono_block_bdy hfsi hfsi128 hb10 hb5k heH1_lo heH1_hi heM1_lo heM1_hi heH_hi heM_hi hv
                      · -- Intra-block via `hmo_check`!
                        have hnbF : isNewBlk = false := Bool.eq_false_iff.mpr hnb
                        obtain ⟨h1_le, h2_le, hdiff_le⟩ := hmo_check hnbF hm19
                        have hprevB : prevBlk = bIdx := by
                          by_contra hne
                          have : isNewBlk = true := by dsimp [isNewBlk]; simp [bne_iff_ne, Ne.symm hne]
                          exact hnb this
                        obtain ⟨hpG1H, hpG2L, hpG2H, _⟩ := hprevG hm1
                        rw [hprevB] at hpG1H hpG2L hpG2H
                        set g1Prev := Real.exp (4 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ))) * ((prev.p1LoAt : ℝ) / (S18N : ℝ))
                        set g2Prev := Real.exp (6 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ))) * ((prev.p2HiAt : ℝ) / (S18N : ℝ))
                        set g1Cur := Real.exp (4 * (rLo - 2 * (bIdx : ℝ))) * ((row.p1LoAt : ℝ) / (S18N : ℝ))
                        set g2Cur := Real.exp (6 * (rLo - 2 * (bIdx : ℝ))) * ((row.p2HiAt : ℝ) / (S18N : ℝ))
                        have hg1L_le : (mulLoN cur4Lo qEff.1 : ℝ) / (S18N : ℝ) ≤ g1Cur := by
                          dsimp [g1Cur]; rw [hoff_eq, hrow_eq]; exact mulLoN_sound hcur46.1 le_rfl
                        have hg2L_le : (mulLoN cur6Lo qEff.2 : ℝ) / (S18N : ℝ) ≤ g2Cur := by
                          dsimp [g2Cur]; rw [hoff_eq, hrow_eq]; exact mulLoN_sound hcur46.2.2.1 le_rfl
                        have hg2H_ge : g2Cur ≤ (mulHiN cur6Hi qEff.2 : ℝ) / (S18N : ℝ) := by
                          dsimp [g2Cur]; rw [hoff_eq, hrow_eq]; exact mulHiN_sound (Real.exp_pos _).le (by positivity) hcur46.2.2.2.1 le_rfl
                        have hg2_inc : 0 ≤ g2Cur - g2Prev := by
                          have hR : (prevG2Hi : ℝ) / (S18N : ℝ) ≤ (mulLoN cur6Lo qEff.2 : ℝ) / (S18N : ℝ) :=
                            div_le_div_of_nonneg_right (Nat.cast_le.mpr h2_le) hS.le
                          linarith only [hpG2H, hR, hg2L_le]
                        have hg2_diff_le : g2Cur - g2Prev ≤ ((mulHiN cur6Hi qEff.2 - prevG2Lo : ℕ) : ℝ) / (S18N : ℝ) := by
                          have hleN : prevG2Lo ≤ mulHiN cur6Hi qEff.2 := by
                            have hR : (prevG2Lo : ℝ) / (S18N : ℝ) ≤ (mulHiN cur6Hi qEff.2 : ℝ) / (S18N : ℝ) := by
                              linarith only [hpG2L, hg2_inc, hg2H_ge]
                            rw [div_le_div_iff_of_pos_right hS] at hR; exact_mod_cast hR
                          rw [Nat.cast_sub hleN, sub_div]; linarith only [hpG2L, hg2H_ge]
                        have hg1_diff_ge : ((mulLoN cur4Lo qEff.1 - prevG1Hi : ℕ) : ℝ) / (S18N : ℝ) ≤ g1Cur - g1Prev := by
                          rw [Nat.cast_sub h1_le, sub_div]; linarith only [hpG1H, hg1L_le]
                        set d := v - 4 * (bIdx : ℝ)
                        have hd_ge : 2 * ((off : ℝ) / (fsiR : ℝ)) ≤ d := by
                          dsimp [d]; rw [← hoff_eq]; linarith only [hv]
                        have hexp_d : Real.exp (-d) ≤ (cur2NegHi : ℝ) / (S18N : ℝ) :=
                          (Real.exp_le_exp.mpr (by linarith)).trans hcur46.2.2.2.2
                        have hprod : Real.exp (-d) * (g2Cur - g2Prev) ≤ g1Cur - g1Prev := by
                          have h1 := mulHiN_sound (Real.exp_pos (-d)).le hg2_inc hexp_d hg2_diff_le
                          have h2 : (mulHiN cur2NegHi (mulHiN cur6Hi qEff.2 - prevG2Lo) : ℝ) / (S18N : ℝ) ≤
                              ((mulLoN cur4Lo qEff.1 - prevG1Hi : ℕ) : ℝ) / (S18N : ℝ) :=
                            div_le_div_of_nonneg_right (Nat.cast_le.mpr hdiff_le) hS.le
                          exact (h1.trans h2).trans hg1_diff_ge
                        have hmain := mul_le_mul_of_nonneg_left (show g1Prev - Real.exp (-d) * g2Prev ≤ g1Cur - Real.exp (-d) * g2Cur by linarith only [hprod])
                          (Real.exp_pos (-(2 * d))).le
                        have he2P : Real.exp (-(2 * d)) * Real.exp (4 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ))) =
                            Real.exp (-(2 * (v - 2 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ))))) := by
                          dsimp [d]; rw [← Real.exp_add]; congr 1; ring
                        have he3P : Real.exp (-(2 * d)) * Real.exp (-d) * Real.exp (6 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ))) =
                            Real.exp (-(3 * (v - 2 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ))))) := by
                          dsimp [d]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                        have he2C : Real.exp (-(2 * d)) * Real.exp (4 * (rLo - 2 * (bIdx : ℝ))) =
                            Real.exp (-(2 * (v - 2 * rLo))) := by
                          dsimp [d]; rw [← Real.exp_add]; congr 1; ring
                        have he3C : Real.exp (-(2 * d)) * Real.exp (-d) * Real.exp (6 * (rLo - 2 * (bIdx : ℝ))) =
                            Real.exp (-(3 * (v - 2 * rLo))) := by
                          dsimp [d]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                        rw [mul_sub _ g1Prev _, mul_sub _ g1Cur _] at hmain
                        dsimp only [g1Prev, g2Prev, g1Cur, g2Cur] at hmain
                        have hL1 : Real.exp (-(2 * d)) * (Real.exp (4 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ))) * ((prev.p1LoAt : ℝ) / (S18N : ℝ))) =
                            Real.exp (-(2 * (v - 2 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ))))) * ((prev.p1LoAt : ℝ) / (S18N : ℝ)) := by rw [← mul_assoc, he2P]
                        have hL2 : Real.exp (-(2 * d)) * (Real.exp (-d) * (Real.exp (6 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ))) * ((prev.p2HiAt : ℝ) / (S18N : ℝ)))) =
                            Real.exp (-(3 * (v - 2 * (((k - 2 : ℕ) : ℝ) / (fsiR : ℝ))))) * ((prev.p2HiAt : ℝ) / (S18N : ℝ)) := by
                          rw [← mul_assoc, ← mul_assoc, he3P]
                        have hR1 : Real.exp (-(2 * d)) * (Real.exp (4 * (rLo - 2 * (bIdx : ℝ))) * ((row.p1LoAt : ℝ) / (S18N : ℝ))) =
                            Real.exp (-(2 * (v - 2 * rLo))) * ((row.p1LoAt : ℝ) / (S18N : ℝ)) := by rw [← mul_assoc, he2C]
                        have hR2 : Real.exp (-(2 * d)) * (Real.exp (-d) * (Real.exp (6 * (rLo - 2 * (bIdx : ℝ))) * ((row.p2HiAt : ℝ) / (S18N : ℝ)))) =
                            Real.exp (-(3 * (v - 2 * rLo))) * ((row.p2HiAt : ℝ) / (S18N : ℝ)) := by
                          rw [← mul_assoc, ← mul_assoc, he3C]
                        rw [hL1, hL2, hR1, hR2] at hmain
                        exact hmain
                    · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact hsteps.rem_mono_step m hm1 (by omega) hm19 v hv
                -- Step `.quad` analytic envelopes (`quadB0Env`, `quadB1Env`) at `k`
                obtain ⟨hrow_eq, hn4L, hn4H, hn6L, hn6H, hn2NH, hnehL, hnehH, hnHN, hnHK, hnM8, hg1H, hg2H, hg2L, _⟩ := hfields
                have hpm_env := pm7_step_bounds (fsiR := fsiR) (kStart := kStart) htDen hk2 prev
                rw [hgb] at hpm_env; dsimp only at hpm_env
                have henv0' : ∀ m, kStart ≤ m → m ≤ k →
                    let p := rowAtRev k (row :: revAcc) (m - 1); let r := rowAtRev k (row :: revAcc) m
                    let rLoM : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
                    p.pk0 ≤ r.pk0 ∧
                    binSurrMass fsiR m * ((nppMainHi 1 rLoM + nppErr 1 rLoM) - max 0 (nppMainLo 2 rLoM - nppErr 2 rLoM)) ≤
                      ((r.pk0 - p.pk0 : ℕ) : ℝ) / (S18N : ℝ) := by
                  intro m hm1 hm2
                  by_cases heq : m = k
                  · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
                    refine ⟨Nat.le_add_right _ _, ?_⟩
                    simp only [Nat.add_sub_cancel_left]
                    have hrLo8 : (8 : ℝ) ≤ rLo := by
                      dsimp [rLo]; rw [le_div_iff₀ hfsiR]; exact_mod_cast hr8
                    have hrLo_pos : 0 < rLo := by linarith
                    have herr1_nn : 0 ≤ nppErr 1 rLo := by unfold nppErr; positivity
                    have herr2_nn : 0 ≤ nppErr 2 rLo := by unfold nppErr; positivity
                    have hmain_ge : nppMainLo 2 rLo ≤ nppMainHi 1 rLo := nppMainLo2_le_nppMainHi1 hrLo_pos
                    have hmain1_nn : 0 ≤ nppMainHi 1 rLo := by unfold nppMainHi; positivity
                    have hb0_env_nn : 0 ≤ (nppMainHi 1 rLo + nppErr 1 rLo) - max 0 (nppMainLo 2 rLo - nppErr 2 rLo) := by
                      have hmax : max 0 (nppMainLo 2 rLo - nppErr 2 rLo) ≤ nppMainHi 1 rLo + nppErr 1 rLo :=
                        max_le (by linarith) (by linarith)
                      linarith
                    have hp12 : p2.1 ≤ p1.2 := by
                      have hR : (p2.1 : ℝ) ≤ (p1.2 : ℝ) := by
                        have hle : (p2.1 : ℝ) / (S18N : ℝ) ≤ (p1.2 : ℝ) / (S18N : ℝ) := by linarith [hp1.2.1, hp2.1, hb0_env_nn]
                        rwa [div_le_div_iff_of_pos_right hS] at hle
                      exact_mod_cast hR
                    have hb0_env_le : (nppMainHi 1 rLo + nppErr 1 rLo) - max 0 (nppMainLo 2 rLo - nppErr 2 rLo) ≤ (b0 : ℝ) / (S18N : ℝ) := by
                      dsimp [b0]; rw [Nat.cast_sub hp12, sub_div]; linarith [hp1.2.1, hp2.1]
                    exact mulHiN_sound (binSurrMass_nonneg hk2) hb0_env_nn hpm_env.1.2 hb0_env_le
                  · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact henv0 m hm1 (by omega)
                have henv1' : ∀ m, kStart ≤ m → m ≤ k →
                    let p := rowAtRev k (row :: revAcc) (m - 1); let r := rowAtRev k (row :: revAcc) m
                    let rLoM : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
                    p.pk1Pos ≤ r.pk1Pos ∧ p.pk1Neg ≤ r.pk1Neg ∧
                    binSurrMass fsiR m *
                      (((nppMainHi 3 rLoM + nppErr 3 rLoM) - max 0 (nppMainLo 2 rLoM - nppErr 2 rLoM)) +
                       ((nppMainHi 4 rLoM + nppErr 4 rLoM) - max 0 (nppMainLo 3 rLoM - nppErr 3 rLoM)) / 2 +
                       ((nppMainHi 5 rLoM + nppErr 5 rLoM) - max 0 (nppMainLo 4 rLoM - nppErr 4 rLoM)) / 3 +
                       ((nppMainHi 6 rLoM + nppErr 6 rLoM) - max 0 (nppMainLo 5 rLoM - nppErr 5 rLoM)) / 4) ≤
                      (((r.pk1Pos - p.pk1Pos : ℕ) : ℝ) - ((r.pk1Neg - p.pk1Neg : ℕ) : ℝ)) / (S18N : ℝ) := by
                  intro m hm1 hm2
                  by_cases heq : m = k
                  · subst m; rw [hrowAt_k, hprev_eq, hrow_eq]
                    have hb1_env_le :
                        ((nppMainHi 3 rLo + nppErr 3 rLo) - max 0 (nppMainLo 2 rLo - nppErr 2 rLo)) +
                        ((nppMainHi 4 rLo + nppErr 4 rLo) - max 0 (nppMainLo 3 rLo - nppErr 3 rLo)) / 2 +
                        ((nppMainHi 5 rLo + nppErr 5 rLo) - max 0 (nppMainLo 4 rLo - nppErr 4 rLo)) / 3 +
                        ((nppMainHi 6 rLo + nppErr 6 rLo) - max 0 (nppMainLo 5 rLo - nppErr 5 rLo)) / 4 ≤
                        (b1I : ℝ) / (S18N : ℝ) := by
                      dsimp only [b1I]
                      have hc2 : ((p4.2 : ℝ) / (S18N : ℝ) - (p3.1 : ℝ) / (S18N : ℝ)) / 2 ≤
                          ((ceilDivS ((p4.2 : ℤ) - (p3.1 : ℤ)) 2 : ℤ) : ℝ) / (S18N : ℝ) := by
                        have h := div_le_div_of_nonneg_right (le_ceilDivS ((p4.2 : ℤ) - (p3.1 : ℤ)) (by decide : 0 < 2)) hS.le
                        have hL : ((p4.2 : ℝ) / (S18N : ℝ) - (p3.1 : ℝ) / (S18N : ℝ)) / 2 =
                            ((((p4.2 : ℤ) - (p3.1 : ℤ) : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) / (S18N : ℝ) := by push_cast; ring
                        rwa [hL]
                      have hc3 : ((p5.2 : ℝ) / (S18N : ℝ) - (p4.1 : ℝ) / (S18N : ℝ)) / 3 ≤
                          ((ceilDivS ((p5.2 : ℤ) - (p4.1 : ℤ)) 3 : ℤ) : ℝ) / (S18N : ℝ) := by
                        have h := div_le_div_of_nonneg_right (le_ceilDivS ((p5.2 : ℤ) - (p4.1 : ℤ)) (by decide : 0 < 3)) hS.le
                        have hL : ((p5.2 : ℝ) / (S18N : ℝ) - (p4.1 : ℝ) / (S18N : ℝ)) / 3 =
                            ((((p5.2 : ℤ) - (p4.1 : ℤ) : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) / (S18N : ℝ) := by push_cast; ring
                        rwa [hL]
                      have hc4 : ((p6.2 : ℝ) / (S18N : ℝ) - (p5.1 : ℝ) / (S18N : ℝ)) / 4 ≤
                          ((ceilDivS ((p6.2 : ℤ) - (p5.1 : ℤ)) 4 : ℤ) : ℝ) / (S18N : ℝ) := by
                        have h := div_le_div_of_nonneg_right (le_ceilDivS ((p6.2 : ℤ) - (p5.1 : ℤ)) (by decide : 0 < 4)) hS.le
                        have hL : ((p6.2 : ℝ) / (S18N : ℝ) - (p5.1 : ℝ) / (S18N : ℝ)) / 4 =
                            ((((p6.2 : ℤ) - (p5.1 : ℤ) : ℤ) : ℝ) / ((4 : ℕ) : ℝ)) / (S18N : ℝ) := by push_cast; ring
                        rwa [hL]
                      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, add_div, sub_div]
                      linarith [hp2.1, hp3.1, hp3.2.1, hp4.1, hp4.2.1, hp5.1, hp5.2.1, hp6.2.1, hc2, hc3, hc4]
                    have hstep_b1 := evalPoly7_pick_sound hb1_env_le (binSurrMass_nonneg hk2) hpm_env.1.1 hpm_env.1.2
                    cases hb1c : b1I with
                    | ofNat v =>
                      simp only [hb1c] at hstep_b1 ⊢
                      refine ⟨Nat.le_add_right _ _, le_rfl, ?_⟩
                      simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.cast_zero, sub_zero]
                      rw [mulHiN_comm]; simpa [mul_comm] using hstep_b1
                    | negSucc v =>
                      simp only [hb1c] at hstep_b1 ⊢
                      refine ⟨le_rfl, Nat.le_add_right _ _, ?_⟩
                      simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.cast_zero, zero_sub]
                      rw [mulLoN_comm]; simpa [mul_comm] using hstep_b1
                  · rw [hrowAt_lt m (by omega), hrowAt_lt (m - 1) (by omega)]; exact henv1 m hm1 (by omega)
                -- Step exponential invariants to `k + 1` and apply `ih`!
                as_aux_lemma =>
                  have hih := ih (k + 1) bIdx row n4L n4H n6L n6H n2NH nehL nehH nHN nHK nM8 g1H g2H g2L (row :: revAcc)
                    (by omega) (by omega) (by simpa [Nat.add_sub_cancel] using hord')
                    (by simpa [Nat.add_sub_cancel] using hrowAt_k.symm)
                    (by simp only [show k + 1 ≠ kStart by omega, ↓reduceIte, show k + 1 - 2 = k - 1 by omega]; rfl)
                    (by simpa [Nat.add_sub_cancel] using hsteps')
                    (by simpa [Nat.add_sub_cancel] using henv0')
                    (by simpa [Nat.add_sub_cancel] using henv1')
                    (fun hor => by
                      have hoff_pos : 0 < k % blkSize := hor.resolve_left (by omega)
                      have hoff_succ : k % blkSize = off + 1 := by
                        have hdm1 := Nat.div_add_mod (k - 1) blkSize; have hdm2 := Nat.div_add_mod k blkSize
                        have hlt1 := Nat.mod_lt (k - 1) hblk_pos; have hlt2 := Nat.mod_lt k hblk_pos
                        have hdiv_eq : (k - 1) / blkSize = k / blkSize := by
                          by_contra hne
                          have hle : (k - 1) / blkSize ≤ k / blkSize := Nat.div_le_div_right (by omega)
                          have : (k - 1) / blkSize + 1 ≤ k / blkSize := by omega
                          have : blkSize * ((k - 1) / blkSize) + blkSize ≤ blkSize * (k / blkSize) := by nlinarith
                          omega
                        rw [hdiv_eq] at hdm1
                        have : off = (k - 1) % blkSize := rfl
                        omega
                      rw [Nat.add_sub_cancel, hoff_succ, hn4L, hn4H, hn6L, hn6H, hn2NH]
                      have h4a : 4 * (((off + 1 : ℕ) : ℝ)) / (fsiR : ℝ) = 4 * ((off : ℝ) / (fsiR : ℝ)) + 4 / (fsiR : ℝ) := by push_cast; ring
                      have h6a : 6 * (((off + 1 : ℕ) : ℝ)) / (fsiR : ℝ) = 6 * ((off : ℝ) / (fsiR : ℝ)) + 6 / (fsiR : ℝ) := by push_cast; ring
                      have h2a : -(2 * (((off + 1 : ℕ) : ℝ)) / (fsiR : ℝ)) = -(2 * ((off : ℝ) / (fsiR : ℝ))) + -(2 / (fsiR : ℝ)) := by push_cast; ring
                      rw [h4a, h6a, h2a, Real.exp_add, Real.exp_add, Real.exp_add]
                      exact ⟨mulLoN_sound hcur46.1 hs4L,
                             mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le hcur46.2.1 hs4H,
                             mulLoN_sound hcur46.2.2.1 hs6L,
                             mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le hcur46.2.2.2.1 hs6H,
                             mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le hcur46.2.2.2.2 hsn2_lo⟩)
                    (by
                      rw [hnehL]
                      have h1 := mulLoN_sound hehL hshL
                      have hexp : Real.exp (((k - kStart : ℕ) : ℝ) / (2 * (fsiR : ℝ))) * Real.exp (1 / (2 * (fsiR : ℝ))) =
                          Real.exp (((k + 1 - kStart : ℕ) : ℝ) / (2 * (fsiR : ℝ))) := by
                        rw [← Real.exp_add]; congr 1; rw [show k + 1 - kStart = (k - kStart) + 1 by omega]; push_cast; ring
                      rwa [hexp] at h1)
                    (by
                      rw [hnehH]
                      have h1 := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le hehH hshH
                      have hexp : Real.exp (((k - kStart : ℕ) : ℝ) / (2 * (fsiR : ℝ))) * Real.exp (1 / (2 * (fsiR : ℝ))) =
                          Real.exp (((k + 1 - kStart : ℕ) : ℝ) / (2 * (fsiR : ℝ))) := by
                        rw [← Real.exp_add]; congr 1; rw [show k + 1 - kStart = (k - kStart) + 1 by omega]; push_cast; ring
                      rwa [hexp] at h1)
                    (by
                      rw [Nat.add_sub_cancel, hnHN]
                      have h1 := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le heH_lo hsnH_lo
                      have hexp : Real.exp (-(((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) * Real.exp (-(1 / (2 * (fsiR : ℝ)))) =
                          Real.exp (-((k : ℝ) / (fsiR : ℝ)) / 2) := by
                        rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hfsiR.ne']; ring
                      rwa [hexp] at h1)
                    (by
                      rw [Nat.add_sub_cancel, hnHN]
                      have h1 := exp_step_contract (h := 1 / (2 * (fsiR : ℝ)))
                        (by
                          rw [one_div_le_one_div (by norm_num) (by positivity)]
                          have : (fsiR : ℝ) ≤ 128 := by exact_mod_cast hfsi128
                          linarith)
                        (by
                          rw [div_le_one (by positivity)]
                          have : (1 : ℝ) ≤ (fsiR : ℝ) := by exact_mod_cast hfsi
                          linarith)
                        (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity))
                        (by norm_num) (by norm_num) heH_hi hsnH_hi
                      have hexp : Real.exp (-(((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) * Real.exp (-(1 / (2 * (fsiR : ℝ)))) =
                          Real.exp (-((k : ℝ) / (fsiR : ℝ)) / 2) := by
                        rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hfsiR.ne']; ring
                      rwa [hexp] at h1)
                    (by
                      rw [hnHK]
                      have h1 := mulLoN_sound heK hsnHL
                      have hexp : Real.exp (-((k : ℝ) / (fsiR : ℝ)) / 2) * Real.exp (-(1 / (2 * (fsiR : ℝ)))) =
                          Real.exp (-(((k + 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) := by
                        rw [← Real.exp_add]; congr 1; push_cast; field_simp [hfsiR.ne']; ring
                      rwa [hexp] at h1)
                    (by
                      rw [Nat.add_sub_cancel, hnM8]
                      have h1 := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le heM_lo hsn1_lo
                      have hexp : Real.exp (-((((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) * Real.exp (-(1 / (fsiR : ℝ))) =
                          Real.exp (-(((k : ℝ) / (fsiR : ℝ)) - 8)) := by
                        rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hfsiR.ne']; ring
                      rwa [hexp] at h1)
                    (by
                      rw [Nat.add_sub_cancel, hnM8]
                      have h8r : 8 ≤ ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ) := by
                        rw [le_div_iff₀ hfsiR]; exact_mod_cast (show 8 * fsiR ≤ k - 1 by omega)
                      have h1 := exp_step_contract (h := 1 / (fsiR : ℝ))
                        (by
                          rw [one_div_le_one_div (by norm_num) (by positivity)]
                          have : (fsiR : ℝ) ≤ 128 := by exact_mod_cast hfsi128
                          linarith)
                        (by rw [div_le_one hfsiR]; exact_mod_cast hfsi)
                        (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
                        (by norm_num) (by norm_num) heM_hi hsn1_hi
                      have hexp : Real.exp (-((((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) * Real.exp (-(1 / (fsiR : ℝ))) =
                          Real.exp (-(((k : ℝ) / (fsiR : ℝ)) - 8)) := by
                        rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; field_simp [hfsiR.ne']; ring
                      rwa [hexp] at h1)
                    (fun _ => by
                      rw [show k + 1 - 2 = k - 1 by omega, hg1H, hg2H, hg2L, hrow_eq]
                      refine ⟨?_, ?_, ?_, eHalfN, eM8, rfl, heH_lo, heH_hi, heM_lo, heM_hi⟩
                      · rw [hoff_eq]; exact mulHiN_sound (Real.exp_pos _).le (by positivity) hcur46.2.1 le_rfl
                      · rw [hoff_eq]; exact mulLoN_sound hcur46.2.2.1 le_rfl
                      · rw [hoff_eq]; exact mulHiN_sound (Real.exp_pos _).le (by positivity) hcur46.2.2.2.1 le_rfl)
                  have hidx : k + 1 - 1 + f' = k - 1 + (f' + 1) := by omega
                  rw [hidx] at hih
                  simpa only [hmOk] using hih
      · clear hsr
        have hmF : mOk = false := Bool.eq_false_iff.mpr hmOk
        refine ⟨?_, fun ht => ?_⟩
        · have h := buildRTableQuadLoop_ordered inv128Val fsiR kStart blkSize tDen
            s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
            f' (k + 1) ((k - 1) / blkSize) row
            (n4L, n4H, n6L, n6H, n2NH, nehL, nehH, nHN, nHK, nM8) (g1H, g2H, g2L, mOk) (row :: revAcc)
            (by simpa [Nat.add_sub_cancel] using hord') (by omega) (by omega)
          rwa [show k + 1 - 1 + f' = k - 1 + (f' + 1) by omega] at h
        · rw [hmF] at ht
          have hf := buildRTableQuadLoop_mono_false inv128Val fsiR kStart blkSize tDen
            s4Lo s4Hi s6Lo s6Hi shLo shHi snHalfHi snHalfLo sn1Hi sn2Hi
            f' (k + 1) ((k - 1) / blkSize) row
            (n4L, n4H, n6L, n6H, n2NH, nehL, nehH, nHN, nHK, nM8) g1H g2H g2L (row :: revAcc)
          rw [hf] at ht; exact absurd ht (by decide)

/-- Top-level soundness theorem for `buildRTable`: combines descending/ascending row order,
    exact `seekFwd`/`seekRev` indexing, all prefix/block sum bounds, and global across-block
    removal monotonicity whenever `rt.monoOk = true`. -/
theorem buildRTable_spec (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsiR kStart kEnd : ℕ} (isLin : Bool)
    (hfsi : 0 < fsiR) (hdiv : fsiR ∣ 128)
    (hkStart : 8 * fsiR + 1 ≤ kStart) (hkStart_hi : kStart ≤ 5000 * fsiR + 1)
    (hkLe : kStart ≤ kEnd) (hkEnd : kEnd ≤ 10000 * fsiR) :
    let rt := buildRTable inv128Val fsiR kStart kEnd isLin
    rt.fsiR = fsiR ∧ rt.kStart = kStart ∧ rt.kEnd = kEnd ∧ rt.blkSize = 2 * fsiR ∧
    rt.isLin = isLin ∧ 0 < rt.rScaleNat ∧ rt.rScale = RatQ.ofNat rt.rScaleNat ∧
    rt.rRef = ⟨(kStart : ℤ), fsiR⟩ ∧ rt.fwdRows = rt.revRows.reverse ∧
    RRevOrdered kStart kEnd rt.revRows ∧
    (rt.monoOk = true →
      RTableRowSteps fsiR kStart (fsiR * rt.rScaleNat) isLin kEnd rt.revRows ∧
      (isLin = false →
        (∀ m, kStart ≤ m → m ≤ kEnd →
          let p := rowAtRev kEnd rt.revRows (m - 1); let r := rowAtRev kEnd rt.revRows m
          let rLo : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
          p.pk0 ≤ r.pk0 ∧
          binSurrMass fsiR m * ((nppMainHi 1 rLo + nppErr 1 rLo) - max 0 (nppMainLo 2 rLo - nppErr 2 rLo)) ≤
            ((r.pk0 - p.pk0 : ℕ) : ℝ) / (S18N : ℝ)) ∧
        (∀ m, kStart ≤ m → m ≤ kEnd →
          let p := rowAtRev kEnd rt.revRows (m - 1); let r := rowAtRev kEnd rt.revRows m
          let rLo : ℝ := ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
          p.pk1Pos ≤ r.pk1Pos ∧ p.pk1Neg ≤ r.pk1Neg ∧
          binSurrMass fsiR m *
            (((nppMainHi 3 rLo + nppErr 3 rLo) - max 0 (nppMainLo 2 rLo - nppErr 2 rLo)) +
             ((nppMainHi 4 rLo + nppErr 4 rLo) - max 0 (nppMainLo 3 rLo - nppErr 3 rLo)) / 2 +
             ((nppMainHi 5 rLo + nppErr 5 rLo) - max 0 (nppMainLo 4 rLo - nppErr 4 rLo)) / 3 +
             ((nppMainHi 6 rLo + nppErr 6 rLo) - max 0 (nppMainLo 5 rLo - nppErr 5 rLo)) / 4) ≤
            (((r.pk1Pos - p.pk1Pos : ℕ) : ℝ) - ((r.pk1Neg - p.pk1Neg : ℕ) : ℝ)) / (S18N : ℝ)))) := by
  intro rt
  have hS := S18N_real_pos
  have hfsiR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsi
  have hrScale_pos : 0 < rt.rScaleNat := by
    dsimp only [rt, buildRTable]
    set s0 := if kEnd ≤ kStart then 1 else (kEnd - kStart + fsiR - 1) / fsiR
    by_cases h0 : s0 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact Nat.zero_lt_one
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]; omega
  have hnot_lt : ¬ kEnd < kStart := by omega
  have hsteps_eq : kStart - 1 + (kEnd - kStart + 1) = kEnd := by omega
  have hord0 : RRevOrdered kStart (kStart - 1) [RRow.zero (kStart - 1)] := by
    refine ⟨by simp, fun i hi => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [RRow.zero]
  have hsteps0 : RTableRowSteps fsiR kStart (fsiR * rt.rScaleNat) isLin (kStart - 1) [RRow.zero (kStart - 1)] := by
    refine ⟨fun k h1 h2 => by omega, fun k h1 h2 => by omega, fun k h1 h2 => by omega,
      fun k h1 h2 => by omega, fun _ k h1 h2 => by omega, fun _ k h1 h2 => by omega,
      fun k h1 h2 => by omega, fun k h1 h2 => by omega, fun k h1 h2 => by omega,
      fun k h1 h2 => by omega⟩
  set blkSize := 2 * fsiR
  have hblk_pos : 0 < blkSize := by dsimp [blkSize]; omega
  set bIdx0 := (kStart - 1) / blkSize
  set off0 := (kStart - 1) - bIdx0 * blkSize
  have hoff0_eq : off0 = (kStart - 1) % blkSize := by
    have := Nat.div_add_mod (kStart - 1) blkSize; rw [Nat.mul_comm] at this; dsimp [off0, bIdx0]; omega
  have hoff0_lt : off0 < 2 * fsiR := by rw [hoff0_eq]; exact Nat.mod_lt _ hblk_pos
  have he4_0 :
      ((if off0 == 0 then S18N else (expPosLo18 (4 * off0) fsiR).toNat : ℕ) : ℝ) / (S18N : ℝ) ≤
        Real.exp (4 * ((off0 : ℝ)) / (fsiR : ℝ)) ∧
      Real.exp (4 * ((off0 : ℝ)) / (fsiR : ℝ)) ≤
        ((if off0 == 0 then S18N else (expPosHi18 (4 * off0) fsiR).toNat : ℕ) : ℝ) / (S18N : ℝ) := by
    by_cases h0 : off0 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, div_self hS.ne']
      exact ⟨le_rfl, le_rfl⟩
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      have hL := expPosLo18_toNat_sound (num := 4 * off0) hfsi (by omega)
      have hH := expPosHi18_toNat_sound (num := 4 * off0) hfsi (by omega)
      push_cast at hL hH; exact ⟨hL, hH⟩
  have heH0_lo : Real.exp (-(((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) ≤
      ((expNegHi18 (kStart - 1) (2 * fsiR)).toNat : ℝ) / (S18N : ℝ) := by
    have h := expNegHi18_toNat_sound (kStart - 1) (den := 2 * fsiR) (by omega)
    rwa [show -(((kStart - 1 : ℕ) : ℝ) / ((2 * fsiR : ℕ) : ℝ)) = -(((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2 by
      push_cast; field_simp [hfsiR.ne']] at h
  have heH0_hi : ((expNegHi18 (kStart - 1) (2 * fsiR)).toNat : ℝ) / (S18N : ℝ) ≤
      Real.exp (-(((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13 := by
    have h := expNegHi18_toNat_le_add (num := kStart - 1) (den := 2 * fsiR) (by omega) (by omega)
    rw [show -(((kStart - 1 : ℕ) : ℝ) / ((2 * fsiR : ℕ) : ℝ)) = -(((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2 by
      push_cast; field_simp [hfsiR.ne']] at h
    linarith only [h]
  have heK0 : ((expNegLo18 kStart (2 * fsiR)).toNat : ℝ) / (S18N : ℝ) ≤ Real.exp (-((kStart : ℝ) / (fsiR : ℝ)) / 2) := by
    have h := expNegLo18_toNat_sound (num := kStart) (den := 2 * fsiR) (by omega) (by omega)
    rwa [show -((kStart : ℝ) / ((2 * fsiR : ℕ) : ℝ)) = -((kStart : ℝ) / (fsiR : ℝ)) / 2 by
      push_cast; field_simp [hfsiR.ne']] at h
  refine ⟨rfl, rfl, rfl, rfl, rfl, hrScale_pos, rfl, rfl, rfl, ?_⟩
  cases isLin with
  | true =>
    have he2_0_lo : Real.exp (-(2 * (((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) ≤
        ((expNegHi18 (2 * (kStart - 1)) fsiR).toNat : ℝ) / (S18N : ℝ) := by
      have h := expNegHi18_toNat_sound (2 * (kStart - 1)) hfsi
      rwa [show -(((2 * (kStart - 1) : ℕ) : ℝ) / (fsiR : ℝ)) = -(2 * (((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ))) by
        push_cast; ring] at h
    have he2_0_hi : ((expNegHi18 (2 * (kStart - 1)) fsiR).toNat : ℝ) / (S18N : ℝ) ≤
        Real.exp (-(2 * (((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) + 1 / (10 : ℝ) ^ 14 := by
      have h := expNegHi18_toNat_le_add (num := 2 * (kStart - 1)) hfsi (by omega)
      rwa [show -(((2 * (kStart - 1) : ℕ) : ℝ) / (fsiR : ℝ)) = -(2 * (((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ))) by
        push_cast; ring] at h
    have hloop := buildRTableLinLoop_spec hGRH hfsi hdiv (Nat.mul_pos hfsi hrScale_pos) hkStart
      (kEnd - kStart + 1) kStart bIdx0 (RRow.zero (kStart - 1))
      (if off0 == 0 then S18N else (expPosLo18 (4 * off0) fsiR).toNat)
      (if off0 == 0 then S18N else (expPosHi18 (4 * off0) fsiR).toNat)
      (expNegHi18 (kStart - 1) (2 * fsiR)).toNat
      (expNegLo18 kStart (2 * fsiR)).toNat
      (expNegHi18 (2 * (kStart - 1)) fsiR).toNat
      0 [RRow.zero (kStart - 1)]
      le_rfl (by omega) hord0 (by unfold rowAtRev; simp) (by simp [bIdx0, blkSize]) hsteps0
      (fun _ => by rw [← hoff0_eq]; exact he4_0) heH0_lo heH0_hi heK0 he2_0_lo he2_0_hi (fun h => by omega)
    rw [hsteps_eq] at hloop
    dsimp only [rt, buildRTable]
    simp only [hnot_lt, ↓reduceIte]
    exact ⟨hloop.1, fun h => ⟨hloop.2 h, fun hf => absurd hf (by decide)⟩⟩
  | false =>
    have he62_0 :
        ((if off0 == 0 then S18N else (expPosLo18 (6 * off0) fsiR).toNat : ℕ) : ℝ) / (S18N : ℝ) ≤
          Real.exp (6 * ((off0 : ℝ)) / (fsiR : ℝ)) ∧
        Real.exp (6 * ((off0 : ℝ)) / (fsiR : ℝ)) ≤
          ((if off0 == 0 then S18N else (expPosHi18 (6 * off0) fsiR).toNat : ℕ) : ℝ) / (S18N : ℝ) ∧
        Real.exp (-(2 * ((off0 : ℝ)) / (fsiR : ℝ))) ≤
          ((if off0 == 0 then S18N else (expNegHi18 (2 * off0) fsiR).toNat : ℕ) : ℝ) / (S18N : ℝ) := by
      by_cases h0 : off0 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, div_self hS.ne']
        exact ⟨le_rfl, le_rfl, le_rfl⟩
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        have h6L := expPosLo18_toNat_sound (num := 6 * off0) hfsi (by omega)
        have h6H := expPosHi18_toNat_sound (num := 6 * off0) hfsi (by omega)
        have h2N := expNegHi18_toNat_sound (2 * off0) hfsi
        push_cast at h6L h6H h2N; exact ⟨h6L, h6H, h2N⟩
    have hge8 : kStart - 1 ≥ 8 * fsiR := by omega
    have heM8_0_lo : Real.exp (-((((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) ≤
        ((if kStart - 1 ≥ 8 * fsiR then (expNegHi18 (kStart - 1 - 8 * fsiR) fsiR).toNat else S18N : ℕ) : ℝ) / (S18N : ℝ) := by
      simp only [hge8, ↓reduceIte]
      have h := expNegHi18_toNat_sound (kStart - 1 - 8 * fsiR) hfsi
      rwa [show -(((kStart - 1 - 8 * fsiR : ℕ) : ℝ) / (fsiR : ℝ)) = -((((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8) by
        rw [Nat.cast_sub hge8]; push_cast; field_simp [hfsiR.ne']] at h
    have heM8_0_hi : ((if kStart - 1 ≥ 8 * fsiR then (expNegHi18 (kStart - 1 - 8 * fsiR) fsiR).toNat else S18N : ℕ) : ℝ) / (S18N : ℝ) ≤
        Real.exp (-((((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8)) + 1 / (10 : ℝ) ^ 12 := by
      simp only [hge8, ↓reduceIte]
      have h := expNegHi18_toNat_le_add (num := kStart - 1 - 8 * fsiR) hfsi (by omega)
      rw [show -(((kStart - 1 - 8 * fsiR : ℕ) : ℝ) / (fsiR : ℝ)) = -((((kStart - 1 : ℕ) : ℝ) / (fsiR : ℝ)) - 8) by
        rw [Nat.cast_sub hge8]; push_cast; field_simp [hfsiR.ne']] at h
      linarith only [h]
    have hloop := buildRTableQuadLoop_spec hGRH hfsi hdiv (Nat.mul_pos hfsi hrScale_pos) hkStart
      (kEnd - kStart + 1) kStart bIdx0 (RRow.zero (kStart - 1))
      (if off0 == 0 then S18N else (expPosLo18 (4 * off0) fsiR).toNat)
      (if off0 == 0 then S18N else (expPosHi18 (4 * off0) fsiR).toNat)
      (if off0 == 0 then S18N else (expPosLo18 (6 * off0) fsiR).toNat)
      (if off0 == 0 then S18N else (expPosHi18 (6 * off0) fsiR).toNat)
      (if off0 == 0 then S18N else (expNegHi18 (2 * off0) fsiR).toNat)
      S18N S18N
      (expNegHi18 (kStart - 1) (2 * fsiR)).toNat
      (expNegLo18 kStart (2 * fsiR)).toNat
      (if kStart - 1 ≥ 8 * fsiR then (expNegHi18 (kStart - 1 - 8 * fsiR) fsiR).toNat else S18N)
      0 0 0 [RRow.zero (kStart - 1)]
      le_rfl (by omega) hord0 (by unfold rowAtRev; simp) (by simp [bIdx0, blkSize]) hsteps0
      (fun m hm1 hm2 => by omega) (fun m hm1 hm2 => by omega)
      (fun _ => by rw [← hoff0_eq]; exact ⟨he4_0.1, he4_0.2, he62_0.1, he62_0.2.1, he62_0.2.2⟩)
      (by simp [div_self hS.ne']) (by simp [div_self hS.ne'])
      heH0_lo heH0_hi heK0 heM8_0_lo heM8_0_hi (fun h => by omega)
    rw [hsteps_eq] at hloop
    dsimp only [rt, buildRTable]
    simp only [hnot_lt, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hloop.1, fun h => ⟨(hloop.2 h).1, fun _ => (hloop.2 h).2⟩⟩

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
