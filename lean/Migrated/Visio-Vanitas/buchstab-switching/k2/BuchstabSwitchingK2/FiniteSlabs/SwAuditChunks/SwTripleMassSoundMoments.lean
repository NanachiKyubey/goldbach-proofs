import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundMomentsB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# `quadRatCoeffs`, `keptBoundNat18`, `quad_rem_eff_lower` & Block-Boundary Monotonicity (`SwTripleMassSoundMoments.lean`)

Layer 2C (top of Moments layer) of the `SwTripleMassCore` soundness bridge (Section 5).
Re-exports `SwTripleMassSoundMomentsA` and `SwTripleMassSoundMomentsB` transitively.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

noncomputable section

private lemma exp_ge_of_lo18 (num den : ℕ) (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30)
    (c : ℝ) (hc : c ≤ (expPosLo18 num den : ℝ) / (SW18 : ℝ)) :
    c ≤ Real.exp ((num : ℝ) / (den : ℝ)) :=
  hc.trans (expPosLo18_tm_sound hden hsmall).2

private lemma exp_le_of_hi18 (num den : ℕ) (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30)
    (c : ℝ) (hc : (expPosHi18 num den : ℝ) / (SW18 : ℝ) ≤ c) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ c :=
  (expPosHi18_tm_sound hden hsmall).2.trans hc

/-! ## Section 5: `quadRatCoeffs`, `keptBoundNat18`, `quad_rem_eff_lower` & Block-Boundary Monotonicity -/

/-- Exact rational formulas for `quadRatCoeffs bQ` (`bQ.WF`, `0 < bQ.val`). -/
theorem quadRatCoeffs_vals {bQ : RatQ} (hb : bQ.WF) (hb_pos : 0 < bQ.val) :
    let A := quadRatCoeffs bQ
    A.a1.WF ∧ A.a2.WF ∧ A.a3.WF ∧ A.a4.WF ∧
    A.a1.val = (1 / 6 : ℝ) - (79 / 630 : ℝ) / bQ.val ∧
    A.a2.val = (5 / 36 : ℝ) - (69619 / 1058400 : ℝ) / bQ.val ∧
    A.a3.val = (19 / 108 : ℝ) - (11902921 / 222264000 : ℝ) / bQ.val ∧
    A.a4.val = (23 / 54 : ℝ) - (4631102809 / 93350880000 : ℝ) / bQ.val := by
  have hb0 : bQ.num ≠ 0 := by
    intro h0; unfold RatQ.val at hb_pos; rw [h0] at hb_pos; simp at hb_pos
  have haddP : ∀ (p : ℕ) (m : RatQ) (isUp : Bool) (A : QuadCoeff4),
      m.WF → A.a1.WF → A.a2.WF → A.a3.WF → A.a4.WF →
      let R := addQuadP p m isUp A
      R.a1.WF ∧ R.a2.WF ∧ R.a3.WF ∧ R.a4.WF ∧
      R.a1.val = A.a1.val + m.val / ((p + 1 : ℕ) : ℝ) ∧
      R.a2.val = A.a2.val + m.val / (((p + 1 : ℕ) : ℝ) ^ 2) ∧
      R.a3.val = A.a3.val + 2 * m.val / (((p + 1 : ℕ) : ℝ) ^ 3) ∧
      R.a4.val = A.a4.val + (if isUp then (8 : ℝ) else 6) * m.val / (((p + 1 : ℕ) : ℝ) ^ 4) := by
    intro p m isUp A hm h1 h2 h3 h4
    unfold addQuadP; dsimp only
    have hq_wf : (RatQ.ofNat (p + 1)).WF := RatQ.ofNat_wf _
    have hq_val : (RatQ.ofNat (p + 1)).val = ((p + 1 : ℕ) : ℝ) := RatQ.ofNat_val _
    have hq_pos : (0 : ℝ) < (RatQ.ofNat (p + 1)).val := by rw [hq_val]; positivity
    have hq0 : (RatQ.ofNat (p + 1)).num ≠ 0 := by intro h0; unfold RatQ.val at hq_pos; rw [h0] at hq_pos; simp at hq_pos
    have hq2_wf : ((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).WF := RatQ.mul_wf _ _
    have hq2_val : ((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).val = ((p + 1 : ℕ) : ℝ) ^ 2 := by
      rw [RatQ.mul_val hq_wf hq_wf, hq_val, sq]
    have hq2_0 : ((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).num ≠ 0 := by
      intro h0; have : ((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).val = 0 := by unfold RatQ.val; rw [h0]; simp
      rw [hq2_val] at this; exact pow_ne_zero 2 (by positivity) this
    have hq3_wf : (((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).WF := RatQ.mul_wf _ _
    have hq3_val : (((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).val = ((p + 1 : ℕ) : ℝ) ^ 3 := by
      rw [RatQ.mul_val hq2_wf hq_wf, hq2_val, hq_val]; ring
    have hq3_0 : (((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).num ≠ 0 := by
      intro h0; have : (((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).val = 0 := by
        unfold RatQ.val; rw [h0]; simp
      rw [hq3_val] at this; exact pow_ne_zero 3 (by positivity) this
    have hq4_wf : ((((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).WF :=
      RatQ.mul_wf _ _
    have hq4_val : ((((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).val =
        ((p + 1 : ℕ) : ℝ) ^ 4 := by
      rw [RatQ.mul_val hq3_wf hq_wf, hq3_val, hq_val]; ring
    have hq4_0 : ((((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).num ≠ 0 := by
      intro h0
      have : ((((RatQ.ofNat (p + 1)).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).mul (RatQ.ofNat (p + 1))).val = 0 := by
        unfold RatQ.val; rw [h0]; simp
      rw [hq4_val] at this; exact pow_ne_zero 4 (by positivity) this
    refine ⟨RatQ.add_wf _ _, RatQ.add_wf _ _, RatQ.add_wf _ _, RatQ.add_wf _ _, ?_, ?_, ?_, ?_⟩
    · rw [RatQ.add_val h1 (RatQ.div_wf _ _), RatQ.div_val hm hq_wf hq0, hq_val]
    · rw [RatQ.add_val h2 (RatQ.div_wf _ _), RatQ.div_val hm hq2_wf hq2_0, hq2_val]
    · rw [RatQ.add_val h3 (RatQ.div_wf _ _), RatQ.div_val (RatQ.mul_wf _ _) hq3_wf hq3_0,
          RatQ.mul_val hm (RatQ.ofNat_wf 2), RatQ.ofNat_val, hq3_val]; ring
    · rw [RatQ.add_val h4 (RatQ.div_wf _ _), RatQ.div_val (RatQ.mul_wf _ _) hq4_wf hq4_0,
          RatQ.mul_val hm (RatQ.ofNat_wf _), RatQ.ofNat_val, hq4_val]
      cases isUp <;> simp <;> ring
  unfold quadRatCoeffs; dsimp only
  set invB := (RatQ.ofNat 1).div bQ
  have hinvB_wf : invB.WF := RatQ.div_wf _ _
  have hinvB_val : invB.val = 1 / bQ.val := by
    dsimp [invB]; rw [RatQ.div_val (RatQ.ofNat_wf 1) hb hb0, RatQ.ofNat_val]; norm_num
  have hpos_j : ∀ j : ℕ, 0 < j →
      (invB.div (RatQ.ofNat j)).WF ∧ (invB.div (RatQ.ofNat j)).val = (1 / (j : ℝ)) / bQ.val := by
    intro j hj
    refine ⟨RatQ.div_wf _ _, ?_⟩
    rw [RatQ.div_val hinvB_wf (RatQ.ofNat_wf j) (by simp [RatQ.ofNat]; lia), RatQ.ofNat_val, hinvB_val]; ring
  have hneg_j : ∀ j : ℕ, 0 < j →
      let p := invB.div (RatQ.ofNat j)
      (⟨-p.num, p.den⟩ : RatQ).WF ∧ (⟨-p.num, p.den⟩ : RatQ).val = -((1 / (j : ℝ)) / bQ.val) := by
    intro j hj
    obtain ⟨hw, hv⟩ := hpos_j j hj
    refine ⟨hw, ?_⟩
    unfold RatQ.val at hv ⊢; dsimp; rw [Int.cast_neg, neg_div, hv]
  have h0_wf : (⟨0, 1⟩ : RatQ).WF := by unfold RatQ.WF; decide
  have h0_val : (⟨0, 1⟩ : RatQ).val = 0 := by unfold RatQ.val; norm_num
  have h1_wf : (⟨1, 1⟩ : RatQ).WF := by unfold RatQ.WF; decide
  have h1_val : (⟨1, 1⟩ : RatQ).val = 1 := by unfold RatQ.val; norm_num
  have hm1_wf : (⟨-1, 1⟩ : RatQ).WF := by unfold RatQ.WF; decide
  have hm1_val : (⟨-1, 1⟩ : RatQ).val = -1 := by unfold RatQ.val; norm_num
  have s1 := haddP 1 ⟨1, 1⟩ true ⟨⟨0,1⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨0,1⟩⟩ h1_wf h0_wf h0_wf h0_wf h0_wf
  have s2 := haddP 2 ⟨-1, 1⟩ false _ hm1_wf s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1
  have s3a := haddP 2 _ false _ (hneg_j 1 (by decide)).1 s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1
  have s3b := haddP 3 _ true _ (hpos_j 1 (by decide)).1 s3a.1 s3a.2.1 s3a.2.2.1 s3a.2.2.2.1
  have s4a := haddP 3 _ false _ (hneg_j 2 (by decide)).1 s3b.1 s3b.2.1 s3b.2.2.1 s3b.2.2.2.1
  have s4b := haddP 4 _ true _ (hpos_j 2 (by decide)).1 s4a.1 s4a.2.1 s4a.2.2.1 s4a.2.2.2.1
  have s5a := haddP 4 _ false _ (hneg_j 3 (by decide)).1 s4b.1 s4b.2.1 s4b.2.2.1 s4b.2.2.2.1
  have s5b := haddP 5 _ true _ (hpos_j 3 (by decide)).1 s5a.1 s5a.2.1 s5a.2.2.1 s5a.2.2.2.1
  have s6a := haddP 5 _ false _ (hneg_j 4 (by decide)).1 s5b.1 s5b.2.1 s5b.2.2.1 s5b.2.2.2.1
  have s6b := haddP 6 _ true _ (hpos_j 4 (by decide)).1 s6a.1 s6a.2.1 s6a.2.2.1 s6a.2.2.2.1
  have hp1 := (hpos_j 1 (by decide)).2; have hn1 := (hneg_j 1 (by decide)).2
  have hp2 := (hpos_j 2 (by decide)).2; have hn2 := (hneg_j 2 (by decide)).2
  have hp3 := (hpos_j 3 (by decide)).2; have hn3 := (hneg_j 3 (by decide)).2
  have hp4 := (hpos_j 4 (by decide)).2; have hn4 := (hneg_j 4 (by decide)).2
  dsimp only [RatQ.ofNat] at s1 s2 s3a s3b s4a s4b s5a s5b s6a s6b hp1 hn1 hp2 hn2 hp3 hn3 hp4 hn4 ⊢
  simp only [Nat.cast_one, Nat.cast_ofNat] at s1 s2 s3a s3b s4a s4b s5a s5b s6a s6b hp1 hn1 hp2 hn2 hp3 hn3 hp4 hn4 ⊢
  refine ⟨s6b.1, s6b.2.1, s6b.2.2.1, s6b.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [s6b.2.2.2.2.1, s6a.2.2.2.2.1, s5b.2.2.2.2.1, s5a.2.2.2.2.1, s4b.2.2.2.2.1, s4a.2.2.2.2.1,
        s3b.2.2.2.2.1, s3a.2.2.2.2.1, s2.2.2.2.2.1, s1.2.2.2.2.1,
        h0_val, h1_val, hm1_val, hp1, hn1, hp2, hn2, hp3, hn3, hp4, hn4]
    norm_num; ring
  · rw [s6b.2.2.2.2.2.1, s6a.2.2.2.2.2.1, s5b.2.2.2.2.2.1, s5a.2.2.2.2.2.1, s4b.2.2.2.2.2.1, s4a.2.2.2.2.2.1,
        s3b.2.2.2.2.2.1, s3a.2.2.2.2.2.1, s2.2.2.2.2.2.1, s1.2.2.2.2.2.1,
        h0_val, h1_val, hm1_val, hp1, hn1, hp2, hn2, hp3, hn3, hp4, hn4]
    norm_num; ring
  · rw [s6b.2.2.2.2.2.2.1, s6a.2.2.2.2.2.2.1, s5b.2.2.2.2.2.2.1, s5a.2.2.2.2.2.2.1, s4b.2.2.2.2.2.2.1, s4a.2.2.2.2.2.2.1,
        s3b.2.2.2.2.2.2.1, s3a.2.2.2.2.2.2.1, s2.2.2.2.2.2.2.1, s1.2.2.2.2.2.2.1,
        h0_val, h1_val, hm1_val, hp1, hn1, hp2, hn2, hp3, hn3, hp4, hn4]
    norm_num; ring
  · rw [s6b.2.2.2.2.2.2.2, s6a.2.2.2.2.2.2.2, s5b.2.2.2.2.2.2.2, s5a.2.2.2.2.2.2.2, s4b.2.2.2.2.2.2.2, s4a.2.2.2.2.2.2.2,
        s3b.2.2.2.2.2.2.2, s3a.2.2.2.2.2.2.2, s2.2.2.2.2.2.2.2, s1.2.2.2.2.2.2.2,
        h0_val, h1_val, hm1_val, hp1, hn1, hp2, hn2, hp3, hn3, hp4, hn4]
    norm_num; ring

theorem quadRatCoeffs_pos {bQ : RatQ} (hb : bQ.WF) (hb1 : 1 ≤ bQ.val) :
    let A := quadRatCoeffs bQ
    0 < A.a1.val ∧ 0 < A.a2.val ∧ 0 < A.a3.val ∧ 0 < A.a4.val := by
  have h := quadRatCoeffs_vals hb (by linarith)
  dsimp only at h ⊢
  have hinv : 1 / bQ.val ≤ 1 := (div_le_one (by linarith)).mpr hb1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.2.2.2.2.1, div_eq_mul_one_div (79 / 630 : ℝ) bQ.val]; linarith only [hinv]
  · rw [h.2.2.2.2.2.1, div_eq_mul_one_div (69619 / 1058400 : ℝ) bQ.val]; linarith only [hinv]
  · rw [h.2.2.2.2.2.2.1, div_eq_mul_one_div (11902921 / 222264000 : ℝ) bQ.val]; linarith only [hinv]
  · rw [h.2.2.2.2.2.2.2, div_eq_mul_one_div (4631102809 / 93350880000 : ℝ) bQ.val]; linarith only [hinv]

theorem quadCeQ_val {bQ : RatQ} (hb : bQ.WF) (hb_pos : 0 < bQ.val) :
    (quadCeQ bQ).WF ∧
    (quadCeQ bQ).val =
      ((5 : ℝ) / 75 + 9 / 125) +
      (((13 : ℝ) / 175 + 9 / 125) / (1 * bQ.val) +
       ((17 : ℝ) / 225 + 13 / 175) / (2 * bQ.val) +
       ((21 : ℝ) / 275 + 17 / 225) / (3 * bQ.val) +
       ((25 : ℝ) / 325 + 21 / 275) / (4 * bQ.val)) := by
  have hb0 : bQ.num ≠ 0 := by
    intro h0; unfold RatQ.val at hb_pos; rw [h0] at hb_pos; simp at hb_pos
  unfold quadCeQ
  have hterm : ∀ jj : ℕ, 0 < jj →
      let p1 := jj + 2
      let p2 := jj + 1
      let t1 : RatQ := ⟨(4 * p1 + 1 : ℤ), 25 * (2 * p1 + 1)⟩
      let t2 : RatQ := ⟨(4 * p2 + 1 : ℤ), 25 * (2 * p2 + 1)⟩
      ((t1.add t2).div (bQ.mul (RatQ.ofNat jj))).WF ∧
      ((t1.add t2).div (bQ.mul (RatQ.ofNat jj))).val =
        (((4 * p1 + 1 : ℕ) : ℝ) / ((25 * (2 * p1 + 1) : ℕ) : ℝ) +
         ((4 * p2 + 1 : ℕ) : ℝ) / ((25 * (2 * p2 + 1) : ℕ) : ℝ)) / ((jj : ℝ) * bQ.val) := by
    intro jj hjj
    have hbj_wf : (bQ.mul (RatQ.ofNat jj)).WF := RatQ.mul_wf _ _
    have hbj_val : (bQ.mul (RatQ.ofNat jj)).val = (jj : ℝ) * bQ.val := by
      rw [RatQ.mul_val hb (RatQ.ofNat_wf jj), RatQ.ofNat_val]; ring
    have hbj0 : (bQ.mul (RatQ.ofNat jj)).num ≠ 0 := by
      intro h0; have : (bQ.mul (RatQ.ofNat jj)).val = 0 := by unfold RatQ.val; rw [h0]; simp
      rw [hbj_val] at this; exact (mul_pos (Nat.cast_pos.mpr hjj) hb_pos).ne' this
    refine ⟨RatQ.div_wf _ _, ?_⟩
    rw [RatQ.div_val (RatQ.add_wf _ _) hbj_wf hbj0, hbj_val,
        RatQ.add_val (show (⟨4 * ((jj + 2 : ℕ) : ℤ) + 1, 25 * (2 * (jj + 2) + 1)⟩ : RatQ).WF by unfold RatQ.WF; lia)
                     (show (⟨4 * ((jj + 1 : ℕ) : ℤ) + 1, 25 * (2 * (jj + 1) + 1)⟩ : RatQ).WF by unfold RatQ.WF; lia)]
    unfold RatQ.val; dsimp; push_cast; rfl
  dsimp only
  refine ⟨RatQ.add_wf _ _, ?_⟩
  have t1 := hterm 1 (by decide)
  have t2 := hterm 2 (by decide)
  have t3 := hterm 3 (by decide)
  have t4 := hterm 4 (by decide)
  dsimp only at t1 t2 t3 t4
  rw [RatQ.add_val (RatQ.add_wf _ _) t4.1, RatQ.add_val (RatQ.add_wf _ _) t3.1,
      RatQ.add_val (RatQ.add_wf _ _) t2.1, RatQ.add_val (RatQ.add_wf _ _) t1.1,
      RatQ.add_val (show (⟨5, 75⟩ : RatQ).WF by unfold RatQ.WF; decide)
                   (show (⟨9, 125⟩ : RatQ).WF by unfold RatQ.WF; decide),
      t1.2, t2.2, t3.2, t4.2]
  have h5 : (⟨5, 75⟩ : RatQ).val = 5 / 75 := by unfold RatQ.val; norm_num
  have h9 : (⟨9, 125⟩ : RatQ).val = 9 / 125 := by unfold RatQ.val; norm_num
  rw [h5, h9]; norm_num; ring

/-- Exact analytic `quadKeptExact` upper envelope (`u ≥ 8`, `b > 0`). -/
def quadKeptExact (b u : ℝ) : ℝ :=
  (nppMainHi 1 u - nppMainLo 2 u +
    ((nppMainHi 3 u - nppMainLo 2 u) + (nppMainHi 4 u - nppMainLo 3 u) / 2 +
     (nppMainHi 5 u - nppMainLo 4 u) / 3 + (nppMainHi 6 u - nppMainLo 5 u) / 4) / b) +
  (nppErr 1 u + nppErr 2 u +
    ((nppErr 3 u + nppErr 2 u) + (nppErr 4 u + nppErr 3 u) / 2 +
     (nppErr 5 u + nppErr 4 u) / 3 + (nppErr 6 u + nppErr 5 u) / 4) / b)

theorem quadKeptExact_eq_rat_add_err {bQ : RatQ} (hb : bQ.WF) (hb_pos : 0 < bQ.val) {u : ℝ} (hu : 0 < u) :
    let A := quadRatCoeffs bQ
    quadKeptExact bQ.val u =
      (A.a1.val / u + A.a2.val / u ^ 2 + A.a3.val / u ^ 3 + A.a4.val / u ^ 4) +
      (quadCeQ bQ).val * u * Real.exp (-u / 2) +
      Real.exp (-(2 * (u - 8))) *
        (2 + 2 * Real.exp (-(u - 8)) +
         (2 * (Real.exp (-(2 * (u - 8))) + Real.exp (-(u - 8))) +
          (Real.exp (-(3 * (u - 8))) + Real.exp (-(2 * (u - 8)))) +
          (2 / 3 : ℝ) * (Real.exp (-(4 * (u - 8))) + Real.exp (-(3 * (u - 8)))) +
          (1 / 2 : ℝ) * (Real.exp (-(5 * (u - 8))) + Real.exp (-(4 * (u - 8))))) / bQ.val) := by
  have hA := quadRatCoeffs_vals hb hb_pos
  have hC := quadCeQ_val hb hb_pos
  dsimp only at hA ⊢
  unfold quadKeptExact nppMainHi nppMainLo nppErr
  rw [hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2, hC.2]
  have he2 : Real.exp (-(((1 + 1 : ℕ) : ℝ) * (u - 8))) = Real.exp (-(2 * (u - 8))) := by push_cast; ring_nf
  have he3 : Real.exp (-(((2 + 1 : ℕ) : ℝ) * (u - 8))) = Real.exp (-(2 * (u - 8))) * Real.exp (-(u - 8)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have he4 : Real.exp (-(((3 + 1 : ℕ) : ℝ) * (u - 8))) = Real.exp (-(2 * (u - 8))) * Real.exp (-(2 * (u - 8))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have he5 : Real.exp (-(((4 + 1 : ℕ) : ℝ) * (u - 8))) = Real.exp (-(2 * (u - 8))) * Real.exp (-(3 * (u - 8))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have he6 : Real.exp (-(((5 + 1 : ℕ) : ℝ) * (u - 8))) = Real.exp (-(2 * (u - 8))) * Real.exp (-(4 * (u - 8))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have he7 : Real.exp (-(((6 + 1 : ℕ) : ℝ) * (u - 8))) = Real.exp (-(2 * (u - 8))) * Real.exp (-(5 * (u - 8))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [he2, he3, he4, he5, he6, he7]
  push_cast; field_simp [hu.ne', hb_pos.ne']; ring

theorem quadC2Hi18_sound {bQ uMin : RatQ} (hb : bQ.WF) (hb_pos : 0 < bQ.val)
    (huM : uMin.WF) (huM8 : 8 ≤ uMin.val) {u : ℝ} (hu : uMin.val ≤ u) :
    (2 + 2 * Real.exp (-(u - 8)) +
      (2 * (Real.exp (-(2 * (u - 8))) + Real.exp (-(u - 8))) +
       (Real.exp (-(3 * (u - 8))) + Real.exp (-(2 * (u - 8)))) +
       (2 / 3 : ℝ) * (Real.exp (-(4 * (u - 8))) + Real.exp (-(3 * (u - 8)))) +
       (1 / 2 : ℝ) * (Real.exp (-(5 * (u - 8))) + Real.exp (-(4 * (u - 8))))) / bQ.val) ≤
    (quadC2Hi18 bQ uMin : ℝ) / (S18N : ℝ) := by
  have hS := S18N_real_pos
  have hb0 : bQ.num ≠ 0 := by
    intro h0; unfold RatQ.val at hb_pos; rw [h0] at hb_pos; simp at hb_pos
  unfold quadC2Hi18
  set invB18 := ((RatQ.ofNat 1).div bQ).to18Hi.toNat
  have hinvB_le : 1 / bQ.val ≤ (invB18 : ℝ) / (S18N : ℝ) := by
    have hv : ((RatQ.ofNat 1).div bQ).val = 1 / bQ.val := by
      rw [RatQ.div_val (RatQ.ofNat_wf 1) hb hb0, RatQ.ofNat_val]; norm_num
    have h1 := RatQ.le_to18Hi (RatQ.div_wf (RatQ.ofNat 1) bQ)
    rw [hv] at h1
    have hnn : 0 ≤ ((RatQ.ofNat 1).div bQ).to18Hi := by
      have hpos : (0 : ℝ) ≤ (((RatQ.ofNat 1).div bQ).to18Hi : ℝ) / (SW18 : ℝ) := (by positivity : 0 ≤ 1 / bQ.val).trans h1
      have h2 : (0 : ℝ) ≤ (((RatQ.ofNat 1).div bQ).to18Hi : ℝ) := (div_nonneg_iff.mp hpos).elim (fun h => h.1)
        (fun h => absurd h.2 (not_le.mpr SW18_real_pos))
      exact_mod_cast h2
    rw [S18N_real_eq]
    have hcast : (invB18 : ℝ) = (((RatQ.ofNat 1).div bQ).to18Hi : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]; exact h1
  set uM8 := uMin.sub (RatQ.ofNat 8)
  have huM8_wf : uM8.WF := RatQ.sub_wf _ _
  have huM8_val : uM8.val = uMin.val - 8 := by dsimp [uM8]; rw [RatQ.sub_val huM (RatQ.ofNat_wf 8), RatQ.ofNat_val]; norm_num
  have huM8_nn : uM8.isNonneg = true := by
    rw [RatQ.isNonneg_iff]; refine ⟨?_, huM8_wf⟩
    have h0 : 0 ≤ uM8.val := by linarith
    unfold RatQ.val at h0
    have h1 : (0 : ℝ) ≤ (uM8.num : ℝ) := (div_nonneg_iff.mp h0).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr huM8_wf)))
    exact_mod_cast h1
  simp only [huM8_nn, ↓reduceIte]
  set e1 := (expNegHi18 uM8.num.toNat uM8.den).toNat
  have he1 : Real.exp (-(u - 8)) ≤ (e1 : ℝ) / (S18N : ℝ) := by
    have hmono : Real.exp (-(u - 8)) ≤ Real.exp (-(uMin.val - 8)) := Real.exp_le_exp.mpr (by linarith)
    have h1 := expNegHi18_sound uM8.num.toNat huM8_wf
    have harg : -((uM8.num.toNat : ℝ) / (uM8.den : ℝ)) = -(uMin.val - 8) := by
      rw [← huM8_val]; unfold RatQ.val
      have hn : (uM8.num.toNat : ℝ) = (uM8.num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (RatQ.isNonneg_iff.mp huM8_nn).1
      rw [hn]
    rw [harg] at h1
    have hnn : 0 ≤ expNegHi18 uM8.num.toNat uM8.den := by
      have hpos : (0 : ℝ) ≤ (expNegHi18 uM8.num.toNat uM8.den : ℝ) / (SW18 : ℝ) := (Real.exp_pos _).le.trans h1
      have h2 : (0 : ℝ) ≤ (expNegHi18 uM8.num.toNat uM8.den : ℝ) := (div_nonneg_iff.mp hpos).elim (fun h => h.1)
        (fun h => absurd h.2 (not_le.mpr SW18_real_pos))
      exact_mod_cast h2
    rw [S18N_real_eq]
    have hcast : (e1 : ℝ) = (expNegHi18 uM8.num.toNat uM8.den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]; exact hmono.trans h1
  set E := Real.exp (-(u - 8))
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have he2 : E ^ 2 ≤ (mulHiN e1 e1 : ℝ) / (S18N : ℝ) := by rw [sq]; exact mulHiN_sound hE_nn hE_nn he1 he1
  have he3 : E ^ 3 ≤ (mulHiN (mulHiN e1 e1) e1 : ℝ) / (S18N : ℝ) := by
    rw [show E ^ 3 = E ^ 2 * E by ring]; exact mulHiN_sound (sq_nonneg _) hE_nn he2 he1
  have he4 : E ^ 4 ≤ (mulHiN (mulHiN (mulHiN e1 e1) e1) e1 : ℝ) / (S18N : ℝ) := by
    rw [show E ^ 4 = E ^ 3 * E by ring]; exact mulHiN_sound (pow_nonneg hE_nn 3) hE_nn he3 he1
  have he5 : E ^ 5 ≤ (mulHiN (mulHiN (mulHiN (mulHiN e1 e1) e1) e1) e1 : ℝ) / (S18N : ℝ) := by
    rw [show E ^ 5 = E ^ 4 * E by ring]; exact mulHiN_sound (pow_nonneg hE_nn 4) hE_nn he4 he1
  have hpow : ∀ n : ℕ, Real.exp (-((n : ℝ) * (u - 8))) = E ^ n := fun n => by
    dsimp [E]; rw [← Real.exp_nat_mul]; ring_nf
  have hp2 : Real.exp (-(2 * (u - 8))) = E ^ 2 := by simpa using hpow 2
  have hp3 : Real.exp (-(3 * (u - 8))) = E ^ 3 := by simpa using hpow 3
  have hp4 : Real.exp (-(4 * (u - 8))) = E ^ 4 := by simpa using hpow 4
  have hp5 : Real.exp (-(5 * (u - 8))) = E ^ 5 := by simpa using hpow 5
  rw [hp2, hp3, hp4, hp5]
  have hs1 : (2 * (E ^ 2 + E)) / bQ.val ≤ (mulHiN (2 * (mulHiN e1 e1 + e1)) invB18 : ℝ) / (S18N : ℝ) := by
    rw [div_eq_mul_one_div]
    refine mulHiN_sound (by positivity) (by positivity) ?_ hinvB_le
    push_cast; rw [mul_div_assoc, add_div]; linarith
  have hs2 : (E ^ 3 + E ^ 2) / bQ.val ≤
      (mulHiN (ceilDivN (2 * (mulHiN (mulHiN e1 e1) e1 + mulHiN e1 e1)) 2) invB18 : ℝ) / (S18N : ℝ) := by
    rw [div_eq_mul_one_div]
    refine mulHiN_sound (by positivity) (by positivity) ?_ hinvB_le
    have hc := le_ceilDivN (2 * (mulHiN (mulHiN e1 e1) e1 + mulHiN e1 e1)) (by decide : 0 < 2)
    have hc' := div_le_div_of_nonneg_right hc hS.le
    push_cast at hc'
    have hrew : 2 * ((mulHiN (mulHiN e1 e1) e1 : ℝ) + (mulHiN e1 e1 : ℝ)) / 2 / (S18N : ℝ) =
        (mulHiN (mulHiN e1 e1) e1 : ℝ) / (S18N : ℝ) + (mulHiN e1 e1 : ℝ) / (S18N : ℝ) := by ring
    rw [hrew] at hc'; linarith
  have hs3 : ((2 / 3 : ℝ) * (E ^ 4 + E ^ 3)) / bQ.val ≤
      (mulHiN (ceilDivN (2 * (mulHiN (mulHiN (mulHiN e1 e1) e1) e1 + mulHiN (mulHiN e1 e1) e1)) 3) invB18 : ℝ) / (S18N : ℝ) := by
    rw [div_eq_mul_one_div]
    refine mulHiN_sound (by positivity) (by positivity) ?_ hinvB_le
    have hc := le_ceilDivN (2 * (mulHiN (mulHiN (mulHiN e1 e1) e1) e1 + mulHiN (mulHiN e1 e1) e1)) (by decide : 0 < 3)
    have hc' := div_le_div_of_nonneg_right hc hS.le
    push_cast at hc'
    have hrew : 2 * ((mulHiN (mulHiN (mulHiN e1 e1) e1) e1 : ℝ) + (mulHiN (mulHiN e1 e1) e1 : ℝ)) / 3 / (S18N : ℝ) =
        (2 / 3 : ℝ) * ((mulHiN (mulHiN (mulHiN e1 e1) e1) e1 : ℝ) / (S18N : ℝ) +
          (mulHiN (mulHiN e1 e1) e1 : ℝ) / (S18N : ℝ)) := by ring
    rw [hrew] at hc'; linarith
  have hs4 : ((1 / 2 : ℝ) * (E ^ 5 + E ^ 4)) / bQ.val ≤
      (mulHiN (ceilDivN (2 * (mulHiN (mulHiN (mulHiN (mulHiN e1 e1) e1) e1) e1 +
        mulHiN (mulHiN (mulHiN e1 e1) e1) e1)) 4) invB18 : ℝ) / (S18N : ℝ) := by
    rw [div_eq_mul_one_div]
    refine mulHiN_sound (by positivity) (by positivity) ?_ hinvB_le
    have hc := le_ceilDivN (2 * (mulHiN (mulHiN (mulHiN (mulHiN e1 e1) e1) e1) e1 +
        mulHiN (mulHiN (mulHiN e1 e1) e1) e1)) (by decide : 0 < 4)
    have hc' := div_le_div_of_nonneg_right hc hS.le
    push_cast at hc'
    have hrew : 2 * ((mulHiN (mulHiN (mulHiN (mulHiN e1 e1) e1) e1) e1 : ℝ) +
        (mulHiN (mulHiN (mulHiN e1 e1) e1) e1 : ℝ)) / 4 / (S18N : ℝ) =
        (1 / 2 : ℝ) * ((mulHiN (mulHiN (mulHiN (mulHiN e1 e1) e1) e1) e1 : ℝ) / (S18N : ℝ) +
          (mulHiN (mulHiN (mulHiN e1 e1) e1) e1 : ℝ) / (S18N : ℝ)) := by ring
    rw [hrew] at hc'; linarith
  have hrew_rhs : ((2 * S18N + 2 * e1 + mulHiN (2 * (mulHiN e1 e1 + e1)) invB18 +
      mulHiN (ceilDivN (2 * (mulHiN (mulHiN e1 e1) e1 + mulHiN e1 e1)) 2) invB18 +
      mulHiN (ceilDivN (2 * (mulHiN (mulHiN (mulHiN e1 e1) e1) e1 + mulHiN (mulHiN e1 e1) e1)) 3) invB18 +
      mulHiN (ceilDivN (2 * (mulHiN (mulHiN (mulHiN (mulHiN e1 e1) e1) e1) e1 + mulHiN (mulHiN (mulHiN e1 e1) e1) e1)) 4) invB18 : ℕ) : ℝ) / (S18N : ℝ) =
      2 + 2 * ((e1 : ℝ) / (S18N : ℝ)) +
      (mulHiN (2 * (mulHiN e1 e1 + e1)) invB18 : ℝ) / (S18N : ℝ) +
      (mulHiN (ceilDivN (2 * (mulHiN (mulHiN e1 e1) e1 + mulHiN e1 e1)) 2) invB18 : ℝ) / (S18N : ℝ) +
      (mulHiN (ceilDivN (2 * (mulHiN (mulHiN (mulHiN e1 e1) e1) e1 + mulHiN (mulHiN e1 e1) e1)) 3) invB18 : ℝ) / (S18N : ℝ) +
      (mulHiN (ceilDivN (2 * (mulHiN (mulHiN (mulHiN (mulHiN e1 e1) e1) e1) e1 + mulHiN (mulHiN (mulHiN e1 e1) e1) e1)) 4) invB18 : ℝ) / (S18N : ℝ) := by
    push_cast; field_simp [hS.ne']
  rw [hrew_rhs]
  have hrew_lhs : (2 * (E ^ 2 + E) + (E ^ 3 + E ^ 2) + (2 / 3 : ℝ) * (E ^ 4 + E ^ 3) + (1 / 2 : ℝ) * (E ^ 5 + E ^ 4)) / bQ.val =
      (2 * (E ^ 2 + E)) / bQ.val + (E ^ 3 + E ^ 2) / bQ.val + ((2 / 3 : ℝ) * (E ^ 4 + E ^ 3)) / bQ.val + ((1 / 2 : ℝ) * (E ^ 5 + E ^ 4)) / bQ.val := by
    simp only [add_div]
  rw [hrew_lhs]; linarith only [he1, hs1, hs2, hs3, hs4]

theorem quadKeptExact_antitone {bQ : RatQ} (hb : bQ.WF) (hb1 : 1 ≤ bQ.val)
    {u v : ℝ} (hu8 : 8 ≤ u) (huv : u ≤ v) :
    quadKeptExact bQ.val v ≤ quadKeptExact bQ.val u := by
  have hb_pos : 0 < bQ.val := by linarith
  rw [quadKeptExact_eq_rat_add_err hb hb_pos (by linarith),
      quadKeptExact_eq_rat_add_err hb hb_pos (by linarith)]
  have hpos := quadRatCoeffs_pos hb hb1
  have hC := quadCeQ_val hb hb_pos
  have hC_nn : 0 ≤ (quadCeQ bQ).val := by rw [hC.2]; positivity
  have hv_pos : 0 < v := by linarith
  have hinv : 1 / v ≤ 1 / u := one_div_le_one_div_of_le (by linarith) huv
  have h2p := pow_le_pow_left₀ (by positivity) hinv 2
  have h3p := pow_le_pow_left₀ (by positivity) hinv 3
  have h4p := pow_le_pow_left₀ (by positivity) hinv 4
  simp only [div_pow, one_pow] at h2p h3p h4p
  have hdec := mul_exp_neg_le_of_ge (r := v) (r0 := u) (c := 1 / 2) (by norm_num) (by linarith) huv
  have he_half : v * Real.exp (-v / 2) ≤ u * Real.exp (-u / 2) := by
    rw [show -(1 / 2 * v) = -v / 2 by ring, show -(1 / 2 * u) = -u / 2 by ring] at hdec; exact hdec
  have hexp_n : ∀ c : ℝ, 0 ≤ c → Real.exp (-(c * (v - 8))) ≤ Real.exp (-(c * (u - 8))) := fun c hc =>
    Real.exp_le_exp.mpr (by nlinarith)
  have hrat : (quadRatCoeffs bQ).a1.val / v + (quadRatCoeffs bQ).a2.val / v ^ 2 +
      (quadRatCoeffs bQ).a3.val / v ^ 3 + (quadRatCoeffs bQ).a4.val / v ^ 4 ≤
      (quadRatCoeffs bQ).a1.val / u + (quadRatCoeffs bQ).a2.val / u ^ 2 +
      (quadRatCoeffs bQ).a3.val / u ^ 3 + (quadRatCoeffs bQ).a4.val / u ^ 4 := by
    dsimp only at hpos
    rw [div_eq_mul_one_div _ v, div_eq_mul_one_div _ (v ^ 2), div_eq_mul_one_div _ (v ^ 3), div_eq_mul_one_div _ (v ^ 4),
        div_eq_mul_one_div _ u, div_eq_mul_one_div _ (u ^ 2), div_eq_mul_one_div _ (u ^ 3), div_eq_mul_one_div _ (u ^ 4)]
    nlinarith only [hinv, h2p, h3p, h4p, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2]
  have hce : (quadCeQ bQ).val * v * Real.exp (-v / 2) ≤ (quadCeQ bQ).val * u * Real.exp (-u / 2) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left he_half hC_nn
  have he_prod : Real.exp (-(2 * (v - 8))) *
        (2 + 2 * Real.exp (-(v - 8)) +
         (2 * (Real.exp (-(2 * (v - 8))) + Real.exp (-(v - 8))) +
          (Real.exp (-(3 * (v - 8))) + Real.exp (-(2 * (v - 8)))) +
          (2 / 3 : ℝ) * (Real.exp (-(4 * (v - 8))) + Real.exp (-(3 * (v - 8)))) +
          (1 / 2 : ℝ) * (Real.exp (-(5 * (v - 8))) + Real.exp (-(4 * (v - 8))))) / bQ.val) ≤
      Real.exp (-(2 * (u - 8))) *
        (2 + 2 * Real.exp (-(u - 8)) +
         (2 * (Real.exp (-(2 * (u - 8))) + Real.exp (-(u - 8))) +
          (Real.exp (-(3 * (u - 8))) + Real.exp (-(2 * (u - 8)))) +
          (2 / 3 : ℝ) * (Real.exp (-(4 * (u - 8))) + Real.exp (-(3 * (u - 8)))) +
          (1 / 2 : ℝ) * (Real.exp (-(5 * (u - 8))) + Real.exp (-(4 * (u - 8))))) / bQ.val) := by
    refine mul_le_mul (hexp_n 2 (by norm_num)) ?_ (by positivity) (Real.exp_pos _).le
    have h1 := hexp_n 1 (by norm_num); simp only [one_mul] at h1
    have h2 := hexp_n 2 (by norm_num)
    have h3 := hexp_n 3 (by norm_num)
    have h4 := hexp_n 4 (by norm_num)
    have h5 := hexp_n 5 (by norm_num)
    refine add_le_add (by linarith) (div_le_div_of_nonneg_right (by linarith) hb_pos.le)
  linarith

theorem klExact_antitone {u v : ℝ} (hu8 : 8 ≤ u) (huv : u ≤ v) : klExact v ≤ klExact u := by
  unfold klExact
  have hv_pos : 0 < v := by linarith
  have hinv : 1 / v ≤ 1 / u := one_div_le_one_div_of_le (by linarith) huv
  have h2p := pow_le_pow_left₀ (by positivity) hinv 2
  have h3p := pow_le_pow_left₀ (by positivity) hinv 3
  simp only [div_pow, one_pow] at h2p h3p
  have hdec := mul_exp_neg_le_of_ge (r := v) (r0 := u) (c := 1 / 2) (by norm_num) (by linarith) huv
  have he1 : v * Real.exp (-v / 2) ≤ u * Real.exp (-u / 2) := by
    rw [show -(1 / 2 * v) = -v / 2 by ring, show -(1 / 2 * u) = -u / 2 by ring] at hdec; exact hdec
  have he2 : Real.exp (-(2 * v)) ≤ Real.exp (-(2 * u)) := Real.exp_le_exp.mpr (by linarith)
  have hv1 : 1 / (2 * v) = (1 / 2) * (1 / v) := by ring
  have hv2 : 1 / (4 * v ^ 2) = (1 / 4) * (1 / v ^ 2) := by ring
  have hv3 : 13 / (40 * v ^ 3) = (13 / 40) * (1 / v ^ 3) := by ring
  have hu1 : 1 / (2 * u) = (1 / 2) * (1 / u) := by ring
  have hu2 : 1 / (4 * u ^ 2) = (1 / 4) * (1 / u ^ 2) := by ring
  have hu3 : 13 / (40 * u ^ 3) = (13 / 40) * (1 / u ^ 3) := by ring
  rw [hv1, hv2, hv3, hu1, hu2, hu3]; linarith

/-- Soundness of `quadKeptExact`: upper-bounds the normalized `quadMajorant 4 L` prime sum for `L ≤ b`, `u ≥ 8`! -/
theorem quad_prime_sum_le_quadKeptExact (hGRH : CitedPremises.UpstreamGRHPremise)
    {b L u : ℝ} (hL : 0 < L) (hLb : L ≤ b) (hu : 8 ≤ u) :
    (1 / Real.exp u) * ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp u))).filter Nat.Prime,
        quadMajorant 4 L ((p : ℝ) / Real.exp u) / L ≤ quadKeptExact b u := by
  have hb_pos : 0 < b := lt_of_lt_of_le hL hLb
  have hmono_L :
      (1 / Real.exp u) * ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp u))).filter Nat.Prime,
        quadMajorant 4 L ((p : ℝ) / Real.exp u) / L ≤
      (1 / Real.exp u) * ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp u))).filter Nat.Prime,
        quadMajorant 4 b ((p : ℝ) / Real.exp u) / b := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_le : (p : ℝ) ≤ Real.exp u := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (Real.exp_pos u).le)
    exact quadMajorant_div_mono_L 4 hL hLb (by positivity) ((div_le_one (Real.exp_pos u)).mpr hp_le)
  refine hmono_L.trans ?_
  have hexp_eq :
      (1 / Real.exp u) * ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp u))).filter Nat.Prime,
        quadMajorant 4 b ((p : ℝ) / Real.exp u) / b =
      (normPrimePowerReal 1 u - normPrimePowerReal 2 u) +
      ((normPrimePowerReal 3 u - normPrimePowerReal 2 u) +
       (normPrimePowerReal 4 u - normPrimePowerReal 3 u) / 2 +
       (normPrimePowerReal 5 u - normPrimePowerReal 4 u) / 3 +
       (normPrimePowerReal 6 u - normPrimePowerReal 5 u) / 4) / b := by
    have hterm : ∀ p : ℕ, quadMajorant 4 b ((p : ℝ) / Real.exp u) / b =
        (((p : ℝ) / Real.exp u) ^ 1 - ((p : ℝ) / Real.exp u) ^ 2) +
        ((((p : ℝ) / Real.exp u) ^ 3 - ((p : ℝ) / Real.exp u) ^ 2) +
         (((p : ℝ) / Real.exp u) ^ 4 - ((p : ℝ) / Real.exp u) ^ 3) / 2 +
         (((p : ℝ) / Real.exp u) ^ 5 - ((p : ℝ) / Real.exp u) ^ 4) / 3 +
         (((p : ℝ) / Real.exp u) ^ 6 - ((p : ℝ) / Real.exp u) ^ 5) / 4) / b := by
      intro p
      rw [quadMajorant_div_eq_power_sum 4 hb_pos.ne']
      rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]; simp; ring
    simp_rw [hterm]
    set S := (Finset.Icc 2 (Nat.floor (Real.exp u))).filter Nat.Prime
    have hnp : ∀ k : ℕ, (1 / Real.exp u) * (∑ p ∈ S, ((p : ℝ) / Real.exp u) ^ k) = normPrimePowerReal k u := by
      intro k; unfold normPrimePowerReal
      simp_rw [div_pow, ← Finset.sum_div]
      rw [one_div_mul_eq_div, div_div, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    have h1 := hnp 1
    have h2 := hnp 2; have h3 := hnp 3; have h4 := hnp 4; have h5 := hnp 5; have h6 := hnp 6
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      mul_add, mul_sub, mul_div_assoc', h1, h2, h3, h4, h5, h6]
  rw [hexp_eq]
  have b1 := normPrimePowerReal_bounds hGRH (k := 1) (by decide) (by decide) hu
  have b2 := normPrimePowerReal_bounds hGRH (k := 2) (by decide) (by decide) hu
  have b3 := normPrimePowerReal_bounds hGRH (k := 3) (by decide) (by decide) hu
  have b4 := normPrimePowerReal_bounds hGRH (k := 4) (by decide) (by decide) hu
  have b5 := normPrimePowerReal_bounds hGRH (k := 5) (by decide) (by decide) hu
  have b6 := normPrimePowerReal_bounds hGRH (k := 6) (by decide) (by decide) hu
  unfold quadKeptExact
  have hdiv : ((normPrimePowerReal 3 u - normPrimePowerReal 2 u) +
       (normPrimePowerReal 4 u - normPrimePowerReal 3 u) / 2 +
       (normPrimePowerReal 5 u - normPrimePowerReal 4 u) / 3 +
       (normPrimePowerReal 6 u - normPrimePowerReal 5 u) / 4) / b ≤
      ((nppMainHi 3 u - nppMainLo 2 u) + (nppMainHi 4 u - nppMainLo 3 u) / 2 +
       (nppMainHi 5 u - nppMainLo 4 u) / 3 + (nppMainHi 6 u - nppMainLo 5 u) / 4) / b +
      ((nppErr 3 u + nppErr 2 u) + (nppErr 4 u + nppErr 3 u) / 2 +
       (nppErr 5 u + nppErr 4 u) / 3 + (nppErr 6 u + nppErr 5 u) / 4) / b := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hb_pos.le
  linarith

/-- Soundness of `keptBoundNat18` (for both `isLin = true` and `isLin = false`). -/
theorem keptBoundNat18_sound {Ai : QuadCoeff4Nat} {isLin : Bool}
    {a1 a2 a3 a4 expAtUmin u : ℝ} {expAtUmin18 uLo18 : ℕ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hA1 : a1 ≤ (Ai.a1Hi : ℝ) / (S18N : ℝ))
    (hA2 : a2 ≤ (Ai.a2Hi : ℝ) / (S18N : ℝ))
    (hA3 : a3 ≤ (Ai.a3Hi : ℝ) / (S18N : ℝ))
    (hA4 : a4 ≤ (Ai.a4Hi : ℝ) / (S18N : ℝ))
    (hexp : expAtUmin ≤ (expAtUmin18 : ℝ) / (S18N : ℝ))
    (huLo_pos : 0 < uLo18) (hu : (uLo18 : ℝ) / (S18N : ℝ) ≤ u) :
    (a1 / u + a2 / u ^ 2 + a3 / u ^ 3 + (if isLin then 0 else a4 / u ^ 4)) + expAtUmin ≤
      (keptBoundNat18 Ai isLin expAtUmin18 uLo18 : ℝ) / (S18N : ℝ) := by
  have hS := S18N_real_pos
  have hu_pos : 0 < u := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr huLo_pos) hS) hu
  unfold keptBoundNat18
  simp only [beq_false_of_ne huLo_pos.ne', Bool.false_eq_true, ↓reduceIte]
  have hinv1 : 1 / u ≤ (divHiN S18N uLo18 : ℝ) / (S18N : ℝ) :=
    divHiN_sound (x := 1) (y := u) (a := S18N) (b := uLo18) (by norm_num) huLo_pos (by rw [div_self hS.ne']) hu
  have hinv2 : 1 / u ^ 2 ≤ (mulHiN (divHiN S18N uLo18) (divHiN S18N uLo18) : ℝ) / (S18N : ℝ) := by
    rw [show 1 / u ^ 2 = (1 / u) * (1 / u) by ring]
    exact mulHiN_sound (by positivity) (by positivity) hinv1 hinv1
  have hinv3 : 1 / u ^ 3 ≤ (mulHiN (mulHiN (divHiN S18N uLo18) (divHiN S18N uLo18)) (divHiN S18N uLo18) : ℝ) / (S18N : ℝ) := by
    rw [show 1 / u ^ 3 = (1 / u ^ 2) * (1 / u) by ring]
    exact mulHiN_sound (by positivity) (by positivity) hinv2 hinv1
  have ht1 : a1 / u ≤ (mulHiN Ai.a1Hi (divHiN S18N uLo18) : ℝ) / (S18N : ℝ) := by
    rw [div_eq_mul_one_div]; exact mulHiN_sound ha1 (by positivity) hA1 hinv1
  have ht2 : a2 / u ^ 2 ≤ (mulHiN Ai.a2Hi (mulHiN (divHiN S18N uLo18) (divHiN S18N uLo18)) : ℝ) / (S18N : ℝ) := by
    rw [div_eq_mul_one_div]; exact mulHiN_sound ha2 (by positivity) hA2 hinv2
  have ht3 : a3 / u ^ 3 ≤ (mulHiN Ai.a3Hi (mulHiN (mulHiN (divHiN S18N uLo18) (divHiN S18N uLo18)) (divHiN S18N uLo18)) : ℝ) / (S18N : ℝ) := by
    rw [div_eq_mul_one_div]; exact mulHiN_sound ha3 (by positivity) hA3 hinv3
  cases isLin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hinv4 : 1 / u ^ 4 ≤
        (mulHiN (mulHiN (divHiN S18N uLo18) (divHiN S18N uLo18))
                (mulHiN (divHiN S18N uLo18) (divHiN S18N uLo18)) : ℝ) / (S18N : ℝ) := by
      rw [show 1 / u ^ 4 = (1 / u ^ 2) * (1 / u ^ 2) by ring]
      exact mulHiN_sound (by positivity) (by positivity) hinv2 hinv2
    have ht4 : a4 / u ^ 4 ≤
        (mulHiN Ai.a4Hi (mulHiN (mulHiN (divHiN S18N uLo18) (divHiN S18N uLo18))
                                (mulHiN (divHiN S18N uLo18) (divHiN S18N uLo18))) : ℝ) / (S18N : ℝ) := by
      rw [div_eq_mul_one_div]; exact mulHiN_sound ha4 (by positivity) hA4 hinv4
    push_cast; simp only [add_div]; linarith
  · simp only [↓reduceIte, add_zero]
    push_cast; simp only [add_div]; linarith

/-- All 4 branches of `(p1Eff, p2Eff)` in `stepRRowQuad`:
    for every `0 ≤ x ≤ y ≤ 1`, `(p1Eff/S) * x² - (p2Eff/S) * x³ ≤ max 0 ((p1/S) * y² - (p2/S) * y³)`! -/
def quadRemEffPair (p1 p2 : ℕ) : ℕ × ℕ :=
  if 3 * p2 ≤ 2 * p1 then (p1, p2)
  else if 19 * p2 ≤ 15 * p1 && 0 < p2 then
    let d := 3 * p2 - 2 * p1
    let dip := ceilDivN (d * d * (3 * p2 + p1)) (27 * p2 * p2)
    (p1 - ceilDivN (9 * dip) 4, p2)
  else if p2 ≤ p1 then (3 * (p1 - p2), 2 * (p1 - p2))
  else (0, 0)

theorem quad_rem_eff_lower (p1 p2 : ℕ) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    let e := quadRemEffPair p1 p2
    ((e.1 : ℝ) * x ^ 2 - (e.2 : ℝ) * x ^ 3) ≤ max 0 ((p1 : ℝ) * y ^ 2 - (p2 : ℝ) * y ^ 3) := by
  intro e
  dsimp [e, quadRemEffPair]
  have hy0 : 0 ≤ y := hx0.trans hxy
  by_cases h1 : 3 * p2 ≤ 2 * p1
  · simp only [h1, ↓reduceIte]
    have h1R : 3 * (p2 : ℝ) ≤ 2 * (p1 : ℝ) := by exact_mod_cast h1
    have hdiff : ((p1 : ℝ) * y ^ 2 - (p2 : ℝ) * y ^ 3) - ((p1 : ℝ) * x ^ 2 - (p2 : ℝ) * x ^ 3) =
        (y - x) * ((p1 : ℝ) * (y + x) - (p2 : ℝ) * (y ^ 2 + y * x + x ^ 2)) := by ring
    have hinner : 0 ≤ (p1 : ℝ) * (y + x) - (p2 : ℝ) * (y ^ 2 + y * x + x ^ 2) := by
      have hsq : y ^ 2 + y * x + x ^ 2 ≤ (3 / 2 : ℝ) * (y + x) := by
        nlinarith [sq_nonneg (y - x), mul_nonneg (show 0 ≤ 1 - y by linarith) hy0,
                   mul_nonneg (show 0 ≤ 1 - x by linarith) hx0]
      nlinarith [Nat.cast_nonneg (α := ℝ) p2]
    exact (show (p1 : ℝ) * x ^ 2 - (p2 : ℝ) * x ^ 3 ≤ (p1 : ℝ) * y ^ 2 - (p2 : ℝ) * y ^ 3 by nlinarith).trans (le_max_right _ _)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 19 * p2 ≤ 15 * p1 ∧ 0 < p2
    · have hb2 : (decide (19 * p2 ≤ 15 * p1) && decide (0 < p2)) = true := by simp [h2.1, h2.2]
      simp only [hb2, ↓reduceIte]
      set d := 3 * p2 - 2 * p1
      set dip := ceilDivN (d * d * (3 * p2 + p1)) (27 * p2 * p2)
      set c := ceilDivN (9 * dip) 4
      have hp1R : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (show 0 < p1 by lia)
      have hp2R : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast h2.2
      have h32 : 2 * (p1 : ℝ) < 3 * (p2 : ℝ) := by exact_mod_cast (show 2 * p1 < 3 * p2 by lia)
      have h19 : 19 * (p2 : ℝ) ≤ 15 * (p1 : ℝ) := by exact_mod_cast h2.1
      have hd_eq : (d : ℝ) = 3 * (p2 : ℝ) - 2 * (p1 : ℝ) := by
        dsimp [d]; rw [Nat.cast_sub (by lia)]; push_cast; ring
      have hdip_ge : (d : ℝ) ^ 2 * (3 * (p2 : ℝ) + (p1 : ℝ)) / (27 * (p2 : ℝ) ^ 2) ≤ (dip : ℝ) := by
        have h := le_ceilDivN (d * d * (3 * p2 + p1)) (show 0 < 27 * p2 * p2 by nlinarith [h2.2])
        push_cast at h
        have heq : (d : ℝ) ^ 2 * (3 * (p2 : ℝ) + (p1 : ℝ)) / (27 * (p2 : ℝ) ^ 2) =
            ((d : ℝ) * (d : ℝ) * (3 * (p2 : ℝ) + (p1 : ℝ))) / (27 * (p2 : ℝ) * (p2 : ℝ)) := by ring
        rw [heq]; exact h
      have hc_ge : (9 / 4 : ℝ) * (dip : ℝ) ≤ (c : ℝ) := by
        have h := le_ceilDivN (9 * dip) (by decide : 0 < 4); push_cast at h; linarith
      have hc_le_p1 : c ≤ p1 := by
        have h2p1 : 2 * p1 ≤ 3 * p2 := by lia
        have hd_le : 19 * d ≤ 7 * p1 := by lia
        have hnum : d * d * (3 * p2 + p1) ≤ 3 * p2 * p2 * p1 := by
          have hsq : 361 * (d * d) ≤ 49 * (p1 * p1) := by nlinarith only [hd_le]
          have h4 : 4 * (p1 * (3 * p2 + p1)) ≤ 27 * (p2 * p2) := by nlinarith only [h2p1]
          have hmul1 : 4 * 361 * (d * d * (3 * p2 + p1)) ≤ 4 * 49 * (p1 * p1 * (3 * p2 + p1)) := by
            have := Nat.mul_le_mul_right (4 * (3 * p2 + p1)) hsq
            linarith only [this]
          have hmul2 : 4 * 49 * (p1 * p1 * (3 * p2 + p1)) ≤ 49 * 27 * (p2 * p2 * p1) := by
            have := Nat.mul_le_mul_right (49 * p1) h4
            linarith only [this]
          have : 4 * 361 * (d * d * (3 * p2 + p1)) ≤ 4 * 361 * (3 * p2 * p2 * p1) := by
            nlinarith only [hmul1, hmul2]
          lia
        have hdip_le : dip ≤ p1 / 9 + 1 := by
          dsimp [dip]; unfold ceilDivN
          have hden : 0 < 27 * p2 * p2 := by nlinarith [h2.2]
          have hdiv : p1 ≤ 9 * (p1 / 9 + 1) := by lia
          have h3p : 3 * p2 * p2 * p1 ≤ (p1 / 9 + 1) * (27 * p2 * p2) := by
            have := Nat.mul_le_mul_left (3 * p2 * p2) hdiv
            linarith only [this]
          have hsum : d * d * (3 * p2 + p1) + 27 * p2 * p2 ≤ (p1 / 9 + 2) * (27 * p2 * p2) := by
            nlinarith only [hnum, h3p]
          have h1 : d * d * (3 * p2 + p1) + 27 * p2 * p2 - 1 < (p1 / 9 + 2) * (27 * p2 * p2) := by lia
          exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
        dsimp [c]; unfold ceilDivN
        have h9 : 9 * dip + 4 - 1 < (p1 + 1) * 4 := by
          have : 9 * (p1 / 9) ≤ p1 := Nat.mul_div_le p1 9
          lia
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
      rw [Nat.cast_sub hc_le_p1]
      have hmin_le_y : min ((p1 : ℝ) * x ^ 2 - (p2 : ℝ) * x ^ 3) ((p1 : ℝ) - (p2 : ℝ)) ≤
          (p1 : ℝ) * y ^ 2 - (p2 : ℝ) * y ^ 3 := by
        have h := cubic_min_at_endpoints hp1R.le hp2R.le hx0 hxy hy1
        simpa [one_pow, mul_one] using h
      refine le_trans ?_ (hmin_le_y.trans (le_max_right _ _))
      refine le_min ?_ ?_
      · nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) c]
      · by_cases hx23 : x ≤ 2 / 3
        · have hdiff : ((p1 : ℝ) - (p2 : ℝ)) - ((p1 : ℝ) * x ^ 2 - (p2 : ℝ) * x ^ 3) =
              (1 - x) * ((p1 : ℝ) * (1 + x) - (p2 : ℝ) * (1 + x + x ^ 2)) := by ring
          have h1 : 0 ≤ (p1 : ℝ) * (1 + x) - (p2 : ℝ) * (1 + x + x ^ 2) := by
            have hfac : (19 / 15 : ℝ) * (1 + x) - (1 + x + x ^ 2) = (2 / 3 - x) * (x + 2 / 5) := by ring
            have hpos : 0 ≤ (2 / 3 - x) * (x + 2 / 5) := mul_nonneg (by linarith) (by linarith)
            nlinarith
          nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) c]
        · push Not at hx23
          have hpeak : ((p1 : ℝ) * x ^ 2 - (p2 : ℝ) * x ^ 3) - ((p1 : ℝ) - (p2 : ℝ)) ≤
              (d : ℝ) ^ 2 * (3 * (p2 : ℝ) + (p1 : ℝ)) / (27 * (p2 : ℝ) ^ 2) := by
            have hid : (d : ℝ) ^ 2 * (3 * (p2 : ℝ) + (p1 : ℝ)) / (27 * (p2 : ℝ) ^ 2) -
                (((p1 : ℝ) * x ^ 2 - (p2 : ℝ) * x ^ 3) - ((p1 : ℝ) - (p2 : ℝ))) =
                (3 * (p2 : ℝ) * x - 2 * (p1 : ℝ)) ^ 2 * (3 * (p2 : ℝ) * x + (p1 : ℝ)) / (27 * (p2 : ℝ) ^ 2) := by
              rw [hd_eq]; field_simp [hp2R.ne']; ring
            have hnn : 0 ≤ (3 * (p2 : ℝ) * x - 2 * (p1 : ℝ)) ^ 2 * (3 * (p2 : ℝ) * x + (p1 : ℝ)) / (27 * (p2 : ℝ) ^ 2) := by
              positivity
            linarith
          have hxsq : (4 / 9 : ℝ) ≤ x ^ 2 := by nlinarith
          have hcx : (dip : ℝ) ≤ (c : ℝ) * x ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) dip]
          linarith
    · have hb2 : (decide (19 * p2 ≤ 15 * p1) && decide (0 < p2)) = false := by
        cases hc1 : decide (19 * p2 ≤ 15 * p1) <;> cases hc2 : decide (0 < p2) <;> simp_all
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : p2 ≤ p1
      · simp only [h3, ↓reduceIte]
        have hsub : ((p1 - p2 : ℕ) : ℝ) = (p1 : ℝ) - (p2 : ℝ) := Nat.cast_sub h3
        push_cast; rw [hsub]
        have hmono : (3 * x ^ 2 - 2 * x ^ 3) ≤ (3 * y ^ 2 - 2 * y ^ 3) := by
          have hid : (3 * y ^ 2 - 2 * y ^ 3) - (3 * x ^ 2 - 2 * x ^ 3) =
              (y - x) * (3 * (y + x) - 2 * (y ^ 2 + y * x + x ^ 2)) := by ring
          have hnn : 0 ≤ 3 * (y + x) - 2 * (y ^ 2 + y * x + x ^ 2) := by
            nlinarith [sq_nonneg (y - x), mul_nonneg (show 0 ≤ 1 - y by linarith) hy0,
                       mul_nonneg (show 0 ≤ 1 - x by linarith) hx0]
          nlinarith
        have hdom : ((p1 : ℝ) - (p2 : ℝ)) * (3 * y ^ 2 - 2 * y ^ 3) ≤ (p1 : ℝ) * y ^ 2 - (p2 : ℝ) * y ^ 3 := by
          have hid : ((p1 : ℝ) * y ^ 2 - (p2 : ℝ) * y ^ 3) - ((p1 : ℝ) - (p2 : ℝ)) * (3 * y ^ 2 - 2 * y ^ 3) =
              (3 * (p2 : ℝ) - 2 * (p1 : ℝ)) * y ^ 2 * (1 - y) := by ring
          have h32 : 0 ≤ 3 * (p2 : ℝ) - 2 * (p1 : ℝ) := by
            have : 2 * p1 < 3 * p2 := by lia
            have : 2 * (p1 : ℝ) < 3 * (p2 : ℝ) := by exact_mod_cast this
            linarith
          nlinarith only [hid, mul_nonneg (mul_nonneg h32 (sq_nonneg y)) (show 0 ≤ 1 - y by linarith)]
        have hp12 : 0 ≤ (p1 : ℝ) - (p2 : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr h3)
        exact (show 3 * ((p1 : ℝ) - (p2 : ℝ)) * x ^ 2 - 2 * ((p1 : ℝ) - (p2 : ℝ)) * x ^ 3 ≤
          (p1 : ℝ) * y ^ 2 - (p2 : ℝ) * y ^ 3 by nlinarith).trans (le_max_right _ _)
      · simp only [h3, ↓reduceIte, Nat.cast_zero, zero_mul, sub_self]
        exact le_max_left _ _

private lemma exp_neg_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let f : ℝ → ℝ := fun t => Real.exp t * (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hdf : ∀ t : ℝ, HasDerivAt f (-(Real.exp t * t ^ 3 / 6)) t := by
    intro t
    have h1 : HasDerivAt (fun s => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + t - t ^ 2 / 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t); convert this using 1; ring
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const 2; convert this using 1; ring
      have hc : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
        have := (hasDerivAt_pow 3 t).div_const 6; convert this using 1; ring
      exact (ha.add hb).sub hc
    convert (Real.hasDerivAt_exp t).mul h1 using 1; ring
  have hanti : AntitoneOn f (Set.Icc 0 x) := antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    (fun t _ => (hdf t).continuousAt.continuousWithinAt)
    (fun t _ => (hdf t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hdf t).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have : 0 ≤ Real.exp t * t ^ 3 / 6 := by positivity
      linarith)
  have hle := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp [f] at hle
  simp only [Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, mul_one] at hle
  rw [mul_comm] at hle; rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos x)]; exact hle

private lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have htb := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by decide)
  have h1 := (le_abs_self _).trans htb
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, abs_of_nonneg hx0] at h1
  simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h1
  push_cast at h1; norm_num at h1; nlinarith only [h1, sq_nonneg x]

private lemma rem_quad_hcube_dec {r r0 : ℝ} (hr0 : 6 ≤ r0) (hrr : r0 ≤ r) :
    r ^ 3 * Real.exp (-r / 2) ≤ r0 ^ 3 * Real.exp (-r0 / 2) := by
  have hr0_pos : 0 < r0 := by linarith
  have hr_pos : 0 < r := by linarith
  have h1 : r / r0 ≤ Real.exp ((r - r0) / 6) := by
    have h2 : r / r0 ≤ 1 + (r - r0) / 6 := by
      rw [div_le_iff₀ hr0_pos]; nlinarith only [hr0, hrr]
    exact h2.trans (by linarith only [Real.add_one_le_exp ((r - r0) / 6)])
  have h3 : (r / r0) ^ 3 ≤ (Real.exp ((r - r0) / 6)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  rw [div_pow, ← Real.exp_nat_mul] at h3
  rw [div_le_iff₀ (by positivity)] at h3
  have hsplit : Real.exp (-r0 / 2) = Real.exp (-r / 2) * Real.exp ((3 : ℕ) * ((r - r0) / 6)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h4 : r ^ 3 * Real.exp (-r / 2) ≤ r0 ^ 3 * (Real.exp (-r / 2) * Real.exp ((3 : ℕ) * ((r - r0) / 6))) := by
    nlinarith only [h3, Real.exp_pos (-r / 2)]
  rwa [← hsplit] at h4

private lemma rem_quad_he22 : Real.exp (-22 : ℝ) ≤ 1 / (10 : ℝ) ^ 9 := by
  have hx := expNegHi18_sound 22 (den := 1) (by decide +kernel)
  have hv : expNegHi18 22 1 * 10 ^ 9 ≤ SW18 := by decide +kernel
  have hvR : (expNegHi18 22 1 : ℝ) * (10 : ℝ) ^ 9 ≤ (SW18 : ℝ) := by exact_mod_cast hv
  have h3 : (expNegHi18 22 1 : ℝ) / (SW18 : ℝ) ≤ 1 / (10 : ℝ) ^ 9 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith only [hvR]
  have hx' : Real.exp (-22 : ℝ) ≤ (expNegHi18 22 1 : ℝ) / (SW18 : ℝ) := by simpa using hx
  exact hx'.trans h3

private lemma rem_quad_he33 : Real.exp (-33 : ℝ) ≤ 1 / (10 : ℝ) ^ 12 := by
  have hx := expNegHi18_sound 33 (den := 1) (by decide +kernel)
  have hv : expNegHi18 33 1 * 10 ^ 12 ≤ SW18 := by decide +kernel
  have hvR : (expNegHi18 33 1 : ℝ) * (10 : ℝ) ^ 12 ≤ (SW18 : ℝ) := by exact_mod_cast hv
  have h3 : (expNegHi18 33 1 : ℝ) / (SW18 : ℝ) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith only [hvR]
  have hx' : Real.exp (-33 : ℝ) ≤ (expNegHi18 33 1 : ℝ) / (SW18 : ℝ) := by simpa using hx
  exact hx'.trans h3

private lemma rem_quad_he34 : Real.exp (-34 : ℝ) ≤ 1 / (10 : ℝ) ^ 14 := by
  have hx := expNegHi18_sound 34 (den := 1) (by decide +kernel)
  have hv : expNegHi18 34 1 * 10 ^ 14 ≤ SW18 := by decide +kernel
  have hvR : (expNegHi18 34 1 : ℝ) * (10 : ℝ) ^ 14 ≤ (SW18 : ℝ) := by exact_mod_cast hv
  have h3 : (expNegHi18 34 1 : ℝ) / (SW18 : ℝ) ≤ 1 / (10 : ℝ) ^ 14 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith only [hvR]
  have hx' : Real.exp (-34 : ℝ) ≤ (expNegHi18 34 1 : ℝ) / (SW18 : ℝ) := by simpa using hx
  exact hx'.trans h3

private lemma rem_quad_branch1_exact {r : ℝ} (hr19 : 19 ≤ r) (hr10k : r ≤ 10000) :
    (1 / (10 : ℝ) ^ 9) < 2 * (nppMainLo 1 r - nppErr 1 r) - 3 * (nppMainHi 2 r + nppErr 2 r) := by
  have hcube_dec : ∀ {r r0 : ℝ}, 6 ≤ r0 → r0 ≤ r → r ^ 3 * Real.exp (-r / 2) ≤ r0 ^ 3 * Real.exp (-r0 / 2) :=
    fun h1 h2 => rem_quad_hcube_dec h1 h2
  have he22 := rem_quad_he22
  have he33 := rem_quad_he33
  have he34 := rem_quad_he34
  have hr0 : 0 < r := by linarith
  have hmain : 2 * nppMainLo 1 r - 3 * nppMainHi 2 r =
      (1 / 6 : ℝ) / r ^ 2 + (5 / 18 : ℝ) / r ^ 3 + (49 / 108 : ℝ) / r ^ 4 := by
    unfold nppMainLo nppMainHi; push_cast; field_simp [hr0.ne']; ring
  have herr_eq : 2 * nppErr 1 r + 3 * nppErr 2 r =
      (131 / 375 : ℝ) * r * Real.exp (-r / 2) +
      4 * Real.exp (-(2 * (r - 8))) + 6 * Real.exp (-(3 * (r - 8))) := by
    unfold nppErr; push_cast; ring
  have h_e22 : Real.exp (-(2 * (r - 8))) ≤ 1 / (10 : ℝ) ^ 9 :=
    (Real.exp_le_exp.mpr (by linarith)).trans he22
  have h_e33 : Real.exp (-(3 * (r - 8))) ≤ 1 / (10 : ℝ) ^ 12 :=
    (Real.exp_le_exp.mpr (by linarith)).trans he33
  by_cases hr20 : r ≤ 20
  · have he95 : Real.exp (-(19 / 2 : ℝ)) ≤ 74852 / (10 : ℝ) ^ 9 := by
      have hx := expNegHi18_sound 19 (den := 2) (by decide +kernel)
      have hv : expNegHi18 19 2 * 10 ^ 9 ≤ 74852 * SW18 := by decide +kernel
      have hvR : (expNegHi18 19 2 : ℝ) * (10 : ℝ) ^ 9 ≤ 74852 * (SW18 : ℝ) := by exact_mod_cast hv
      have h3 : (expNegHi18 19 2 : ℝ) / (SW18 : ℝ) ≤ 74852 / (10 : ℝ) ^ 9 := by
        rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith only [hvR]
      have hx' : Real.exp (-(19 / 2 : ℝ)) ≤ (expNegHi18 19 2 : ℝ) / (SW18 : ℝ) := by simpa using hx
      exact hx'.trans h3
    have hc : r ^ 3 * Real.exp (-r / 2) ≤ 19 ^ 3 * (74852 / (10 : ℝ) ^ 9) :=
      (hcube_dec (by norm_num) hr19).trans (by
        rw [show -(19 : ℝ) / 2 = -(19 / 2 : ℝ) by ring]; exact mul_le_mul_of_nonneg_left he95 (by norm_num))
    have h1 : (131 / 375 : ℝ) * r * Real.exp (-r / 2) ≤ (131 / 375 : ℝ) * (19 ^ 3 * (74852 / (10 : ℝ) ^ 9)) / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr0)]
      have hrew : (131 / 375 : ℝ) * r * Real.exp (-r / 2) * r ^ 2 = (131 / 375 : ℝ) * (r ^ 3 * Real.exp (-r / 2)) := by ring
      rw [hrew]; linarith only [hc]
    have h2 : (5 / 18 : ℝ) / (20 * r ^ 2) ≤ (5 / 18 : ℝ) / r ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hr3 : r ^ 3 ≤ 20 * r ^ 2 := by
        have : r ^ 3 = r * r ^ 2 := by ring
        nlinarith only [this, hr20, sq_nonneg r]
      linarith only [hr3]
    have h3 : (1 / 1000 : ℝ) / 400 ≤ (1 / 6 : ℝ) / r ^ 2 + (5 / 18 : ℝ) / (20 * r ^ 2) -
        (131 / 375 : ℝ) * (19 ^ 3 * (74852 / (10 : ℝ) ^ 9)) / r ^ 2 := by
      have hcoef : (1 / 1000 : ℝ) ≤ (1 / 6 : ℝ) + 5 / (18 * 20) - (131 / 375 : ℝ) * (19 ^ 3 * (74852 / (10 : ℝ) ^ 9)) := by norm_num
      have hle1 : (1 / 1000 : ℝ) / 400 ≤ (1 / 1000 : ℝ) / r ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hr0) (by nlinarith only [hr0, hr20])
      have hle2 := div_le_div_of_nonneg_right hcoef (sq_nonneg r)
      have heq : ((1 / 6 : ℝ) + 5 / (18 * 20) - (131 / 375 : ℝ) * (19 ^ 3 * (74852 / (10 : ℝ) ^ 9))) / r ^ 2 =
          (1 / 6 : ℝ) / r ^ 2 + (5 / 18 : ℝ) / (20 * r ^ 2) -
          (131 / 375 : ℝ) * (19 ^ 3 * (74852 / (10 : ℝ) ^ 9)) / r ^ 2 := by ring
      rw [heq] at hle2; exact hle1.trans hle2
    have h5 : (0 : ℝ) ≤ (49 / 108 : ℝ) / r ^ 4 := by positivity
    linarith only [hmain, herr_eq, h_e22, h_e33, h1, h2, h3, h5]
  · push Not at hr20
    by_cases hr25 : r ≤ 25
    · have he10 : Real.exp (-10 : ℝ) ≤ 454 / (10 : ℝ) ^ 7 := by
        have hx := expNegHi18_sound 10 (den := 1) (by decide +kernel)
        have hv : expNegHi18 10 1 * 10 ^ 7 ≤ 454 * SW18 := by decide +kernel
        have hvR : (expNegHi18 10 1 : ℝ) * (10 : ℝ) ^ 7 ≤ 454 * (SW18 : ℝ) := by exact_mod_cast hv
        have h3 : (expNegHi18 10 1 : ℝ) / (SW18 : ℝ) ≤ 454 / (10 : ℝ) ^ 7 := by
          rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith only [hvR]
        have hx' : Real.exp (-10 : ℝ) ≤ (expNegHi18 10 1 : ℝ) / (SW18 : ℝ) := by simpa using hx
        exact hx'.trans h3
      have hc : r ^ 3 * Real.exp (-r / 2) ≤ 20 ^ 3 * (454 / (10 : ℝ) ^ 7) :=
        (hcube_dec (by norm_num) hr20.le).trans (by
          rw [show -(20 : ℝ) / 2 = -10 by ring]; exact mul_le_mul_of_nonneg_left he10 (by norm_num))
      have h1 : (131 / 375 : ℝ) * r * Real.exp (-r / 2) ≤ (131 / 375 : ℝ) * (20 ^ 3 * (454 / (10 : ℝ) ^ 7)) / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr0)]
        have hrew : (131 / 375 : ℝ) * r * Real.exp (-r / 2) * r ^ 2 = (131 / 375 : ℝ) * (r ^ 3 * Real.exp (-r / 2)) := by ring
        rw [hrew]; linarith only [hc]
      have h2 : (3 / 100 : ℝ) / 625 ≤ ((1 / 6 : ℝ) - (131 / 375 : ℝ) * (20 ^ 3 * (454 / (10 : ℝ) ^ 7))) / r ^ 2 :=
        (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hr0) (by nlinarith only [hr0, hr25])).trans
          (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r))
      have h5 : (0 : ℝ) ≤ (5 / 18 : ℝ) / r ^ 3 + (49 / 108 : ℝ) / r ^ 4 := by positivity
      rw [sub_div] at h2; linarith only [hmain, herr_eq, h_e22, h_e33, h1, h2, h5]
    · push Not at hr25
      have he125 : Real.exp (-(25 / 2 : ℝ)) ≤ 4 / (10 : ℝ) ^ 6 := by
        have hx := expNegHi18_sound 25 (den := 2) (by decide +kernel)
        have hv : expNegHi18 25 2 * 10 ^ 6 ≤ 4 * SW18 := by decide +kernel
        have hvR : (expNegHi18 25 2 : ℝ) * (10 : ℝ) ^ 6 ≤ 4 * (SW18 : ℝ) := by exact_mod_cast hv
        have h3 : (expNegHi18 25 2 : ℝ) / (SW18 : ℝ) ≤ 4 / (10 : ℝ) ^ 6 := by
          rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith only [hvR]
        have hx' : Real.exp (-(25 / 2 : ℝ)) ≤ (expNegHi18 25 2 : ℝ) / (SW18 : ℝ) := by simpa using hx
        exact hx'.trans h3
      have h_e34 : Real.exp (-(2 * (r - 8))) ≤ 1 / (10 : ℝ) ^ 14 := (Real.exp_le_exp.mpr (by linarith only [hr25])).trans he34
      have h_e51 : Real.exp (-(3 * (r - 8))) ≤ 1 / (10 : ℝ) ^ 14 := (Real.exp_le_exp.mpr (by linarith only [hr25])).trans h_e34
      have hc : r ^ 3 * Real.exp (-r / 2) ≤ 25 ^ 3 * (4 / (10 : ℝ) ^ 6) :=
        (hcube_dec (by norm_num) hr25.le).trans (by
          rw [show -(25 : ℝ) / 2 = -(25 / 2 : ℝ) by ring]; exact mul_le_mul_of_nonneg_left he125 (by norm_num))
      have h1 : (131 / 375 : ℝ) * r * Real.exp (-r / 2) ≤ (131 / 375 : ℝ) * (25 ^ 3 * (4 / (10 : ℝ) ^ 6)) / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr0)]
        have hrew : (131 / 375 : ℝ) * r * Real.exp (-r / 2) * r ^ 2 = (131 / 375 : ℝ) * (r ^ 3 * Real.exp (-r / 2)) := by ring
        rw [hrew]; linarith only [hc]
      have h2 : (14 / 100 : ℝ) / 10000 ^ 2 ≤ ((1 / 6 : ℝ) - (131 / 375 : ℝ) * (25 ^ 3 * (4 / (10 : ℝ) ^ 6))) / r ^ 2 :=
        (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hr0) (by nlinarith only [hr0, hr10k])).trans
          (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r))
      have h5 : (0 : ℝ) ≤ (5 / 18 : ℝ) / r ^ 3 + (49 / 108 : ℝ) / r ^ 4 := by positivity
      rw [sub_div] at h2; linarith only [hmain, herr_eq, h_e34, h_e51, h1, h2, h5]

private lemma rem_quad_err_helpers {r1 r2 h : ℝ} (hr1R19 : 19 ≤ r1) (hr1R10k : r1 ≤ 10000)
    (hr2_eq : r2 = r1 + h) (hh_lo : (1 / 128 : ℝ) ≤ h) :
    (∀ k : ℕ, nppErr k r2 ≤ nppErr k r1) ∧
    r1 * (nppErr 1 r1 + nppErr 2 r1) ≤ 4 / 1000 ∧
    1 + 4 * h + 8 * h ^ 2 ≤ Real.exp (4 * h) ∧
    1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3 ≤ Real.exp (-(2 * h)) := by
  have he22 := rem_quad_he22
  have he33 := rem_quad_he33
  have hr1_pos : 0 < r1 := by linarith only [hr1R19]
  -- Common error monotonicity and bounds
  have herr_dec : ∀ k : ℕ, nppErr k r2 ≤ nppErr k r1 := by
    intro k; unfold nppErr
    have hdec := mul_exp_neg_le_of_ge (r := r2) (r0 := r1) (c := 1 / 2) (by norm_num) (by linarith) (by linarith)
    have he1 : r2 * Real.exp (-r2 / 2) ≤ r1 * Real.exp (-r1 / 2) := by
      rw [show -(1 / 2 * r2) = -r2 / 2 by ring, show -(1 / 2 * r1) = -r1 / 2 by ring] at hdec; exact hdec
    have he2 : Real.exp (-(((k + 1 : ℕ) : ℝ) * (r2 - 8))) ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) * (r1 - 8))) :=
      Real.exp_le_exp.mpr (by nlinarith only [hr2_eq, hh_lo, Nat.cast_nonneg (α := ℝ) (k + 1)])
    have hmul := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ ((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ))
    linarith only [hmul, he2, mul_assoc (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) r2 (Real.exp (-r2 / 2)),
                   mul_assoc (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) r1 (Real.exp (-r1 / 2))]
  have hr_err12 : r1 * (nppErr 1 r1 + nppErr 2 r1) ≤ 4 / 1000 := by
    unfold nppErr
    have he2_1 : Real.exp (-(((1 + 1 : ℕ) : ℝ) * (r1 - 8))) ≤ 1 / (10 : ℝ) ^ 9 :=
      (Real.exp_le_exp.mpr (by push_cast; linarith)).trans he22
    have he2_2 : Real.exp (-(((2 + 1 : ℕ) : ℝ) * (r1 - 8))) ≤ 1 / (10 : ℝ) ^ 12 :=
      (Real.exp_le_exp.mpr (by push_cast; linarith)).trans he33
    have hsq_dec : r1 ^ 2 * Real.exp (-r1 / 2) ≤ 19 ^ 2 * (75 / 1000000 : ℝ) := by
      have h1 : r1 / 19 ≤ Real.exp ((r1 - 19) / 4) := by linarith only [hr1R19, Real.add_one_le_exp ((r1 - 19) / 4)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, ← Real.exp_nat_mul] at h2
      rw [div_le_iff₀ (by norm_num)] at h2
      have hsplit : Real.exp (-(19 / 2 : ℝ)) = Real.exp (-r1 / 2) * Real.exp ((2 : ℕ) * ((r1 - 19) / 4)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h3 : r1 ^ 2 * Real.exp (-r1 / 2) ≤ 19 ^ 2 * (Real.exp (-r1 / 2) * Real.exp ((2 : ℕ) * ((r1 - 19) / 4))) := by
        nlinarith only [h2, Real.exp_pos (-r1 / 2)]
      rw [← hsplit] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left exp_neg_half_19_le (by norm_num))
    have hrew : r1 * ((((4 * 1 + 1 : ℕ) : ℝ) / ((25 * (2 * 1 + 1) : ℕ) : ℝ)) * r1 * Real.exp (-r1 / 2) +
        (((4 * 2 + 1 : ℕ) : ℝ) / ((25 * (2 * 2 + 1) : ℕ) : ℝ)) * r1 * Real.exp (-r1 / 2)) =
        (52 / 375 : ℝ) * (r1 ^ 2 * Real.exp (-r1 / 2)) := by norm_num; ring
    nlinarith
  have hexp4h : 1 + 4 * h + 8 * h ^ 2 ≤ Real.exp (4 * h) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 4 * h by positivity) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    simp only [Nat.factorial] at hsum; norm_num at hsum; linarith
  have hexp_m2h : 1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3 ≤ Real.exp (-(2 * h)) := by
    simpa [show (2 * h) ^ 2 / 2 = 2 * h ^ 2 by ring, show (2 * h) ^ 3 / 6 = (4 / 3 : ℝ) * h ^ 3 by ring] using
      exp_neg_ge_taylor3 (show 0 ≤ 2 * h by positivity)
  exact ⟨herr_dec, hr_err12, hexp4h, hexp_m2h⟩

private lemma rem_quad_analytic_part3 {r1 r2 h : ℝ} (hr1R19 : 19 ≤ r1) (hr1R10k : r1 ≤ 10000)
    (hr2R20 : 20 ≤ r2) (hr2R10k : r2 ≤ 10000) (hr2_eq : r2 = r1 + h)
    (hh_lo : (1 / 128 : ℝ) ≤ h) (hh_hi : h ≤ 1) :
    nppMainLo 1 r1 - nppErr 1 r1 ≤
      Real.exp (4 * h) * (nppMainLo 1 r2 - nppErr 1 r2 - 1 / (10 : ℝ) ^ 10) := by
  have hr1_pos : 0 < r1 := by linarith only [hr1R19]
  have hr2_pos : 0 < r2 := by linarith only [hr2R20]
  have hbranch1_exact : ∀ r : ℝ, 19 ≤ r → r ≤ 10000 →
      (1 / (10 : ℝ) ^ 9) < 2 * (nppMainLo 1 r - nppErr 1 r) - 3 * (nppMainHi 2 r + nppErr 2 r) :=
    fun _ h1 h2 => rem_quad_branch1_exact h1 h2
  obtain ⟨herr_dec, hr_err12, hexp4h, _⟩ := rem_quad_err_helpers hr1R19 hr1R10k hr2_eq hh_lo
  have hp1_2_nn : 0 ≤ nppMainLo 1 r2 - nppErr 1 r2 - 1 / (10 : ℝ) ^ 10 := by
    have hbr := hbranch1_exact r2 (by linarith) hr2R10k
    have h2pos : 0 ≤ nppMainHi 2 r2 + nppErr 2 r2 := by unfold nppMainHi nppErr; positivity
    linarith
  have hm_diff : (1 + 4 * h) * nppMainLo 1 r2 - nppMainLo 1 r1 ≥ h / r1 := by
    unfold nppMainLo
    have h1 : (1 + 4 * h) * (1 / (((1 + 1 : ℕ) : ℝ) * r2)) - 1 / (((1 + 1 : ℕ) : ℝ) * r1) ≥ h / r1 := by
      rw [hr2_eq, ge_iff_le]
      have : (1 + 4 * h) * (1 / (((1 + 1 : ℕ) : ℝ) * (r1 + h))) - 1 / (((1 + 1 : ℕ) : ℝ) * r1) - h / r1 =
          h * (2 * r1 - 2 * h - 1) / (2 * r1 * (r1 + h)) := by
        push_cast; field_simp [hr1_pos.ne', (show r1 + h ≠ 0 by linarith)]; ring
      have hnn : 0 ≤ h * (2 * r1 - 2 * h - 1) / (2 * r1 * (r1 + h)) := div_nonneg (by nlinarith) (by positivity)
      linarith
    have h2 : (1 + 4 * h) * (1 / (((1 + 1 : ℕ) : ℝ) * r2) ^ 2) - 1 / (((1 + 1 : ℕ) : ℝ) * r1) ^ 2 ≥ 0 := by
      rw [hr2_eq, ge_iff_le, sub_nonneg, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have hid : (1 + 4 * h) * (2 * r1) ^ 2 - 1 * (2 * (r1 + h)) ^ 2 = 4 * h * (4 * r1 ^ 2 - 2 * r1 - h) := by ring
      have hpos : 0 ≤ 4 * h * (4 * r1 ^ 2 - 2 * r1 - h) :=
        mul_nonneg (by linarith only [hh_lo]) (by nlinarith only [hr1R19, hh_hi])
      linarith only [hid, hpos]
    have h3 : (1 + 4 * h) * (2 / (((1 + 1 : ℕ) : ℝ) * r2) ^ 3) - 2 / (((1 + 1 : ℕ) : ℝ) * r1) ^ 3 ≥ 0 := by
      rw [hr2_eq, ge_iff_le, sub_nonneg, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have hid : (1 + 4 * h) * 2 * (2 * r1) ^ 3 - 2 * (2 * (r1 + h)) ^ 3 =
          16 * h * (4 * r1 ^ 3 - 3 * r1 ^ 2 - 3 * r1 * h - h ^ 2) := by ring
      have hr2_ge : 361 ≤ r1 ^ 2 := by nlinarith only [hr1R19]
      have hinner : 0 ≤ 4 * r1 ^ 3 - 3 * r1 ^ 2 - 3 * r1 * h - h ^ 2 := by
        have hr3 : r1 ^ 3 = r1 * r1 ^ 2 := by ring
        nlinarith only [hr3, hr1R19, hr2_ge, hh_lo, hh_hi]
      have hpos : 0 ≤ 16 * h * (4 * r1 ^ 3 - 3 * r1 ^ 2 - 3 * r1 * h - h ^ 2) :=
        mul_nonneg (by linarith only [hh_lo]) hinner
      linarith only [hid, hpos]
    have h4 : (1 + 4 * h) * (6 / (((1 + 1 : ℕ) : ℝ) * r2) ^ 4) - 6 / (((1 + 1 : ℕ) : ℝ) * r1) ^ 4 ≥ 0 := by
      rw [hr2_eq, ge_iff_le, sub_nonneg, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have hid : (1 + 4 * h) * 6 * (2 * r1) ^ 4 - 6 * (2 * (r1 + h)) ^ 4 =
          96 * h * (4 * r1 ^ 4 - 4 * r1 ^ 3 - 6 * r1 ^ 2 * h - 4 * r1 * h ^ 2 - h ^ 3) := by ring
      have hr2_ge : 361 ≤ r1 ^ 2 := by nlinarith only [hr1R19]
      have hr3_ge : 19 * 361 ≤ r1 ^ 3 := by
        have hr3 : r1 ^ 3 = r1 * r1 ^ 2 := by ring
        nlinarith only [hr3, hr1R19, hr2_ge]
      have hr4 : r1 ^ 4 = r1 * r1 ^ 3 := by ring
      have hinner : 0 ≤ 4 * r1 ^ 4 - 4 * r1 ^ 3 - 6 * r1 ^ 2 * h - 4 * r1 * h ^ 2 - h ^ 3 := by
        have h3a : h ^ 3 ≤ h := by
          have : h ^ 3 = h * h ^ 2 := by ring
          nlinarith only [this, hh_lo, hh_hi]
        have h2h : 6 * r1 ^ 2 * h ≤ 6 * r1 ^ 2 := by nlinarith only [hh_hi, sq_nonneg r1]
        have hh2 : h ^ 2 ≤ 1 := by nlinarith only [hh_lo, hh_hi]
        have h1h : 4 * r1 * h ^ 2 ≤ 4 * r1 := by nlinarith only [hh2, hr1_pos]
        have hr3 : r1 ^ 3 = r1 * r1 ^ 2 := by ring
        nlinarith only [hr4, hr3, hr1R19, hr2_ge, hr3_ge, h2h, h1h, h3a, hh_hi]
      have hpos : 0 ≤ 96 * h * (4 * r1 ^ 4 - 4 * r1 ^ 3 - 6 * r1 ^ 2 * h - 4 * r1 * h ^ 2 - h ^ 3) :=
        mul_nonneg (by linarith only [hh_lo]) hinner
      linarith only [hid, hpos]
    linarith
  have h4err : 4 * h * nppErr 1 r2 ≤ (2 / 100 : ℝ) * (h / r1) := by
    have hnn2 : 0 ≤ nppErr 2 r1 := by unfold nppErr; positivity
    have h1 : nppErr 1 r2 ≤ (4 / 1000 : ℝ) / r1 := (herr_dec 1).trans ((le_div_iff₀ hr1_pos).mpr (by nlinarith))
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * h)
    have hrew : 4 * h * ((4 / 1000 : ℝ) / r1) = (16 / 1000 : ℝ) * (h / r1) := by ring
    have hhr_nn : 0 ≤ h / r1 := by positivity
    linarith only [hmul, hrew, hhr_nn]
  have h10 : (1 + 4 * h) * (1 / (10 : ℝ) ^ 10) ≤ (1 / 2 : ℝ) * (h / r1) := by
    have hhr : (1 / 128 : ℝ) / 10000 ≤ h / r1 := div_le_div₀ (by positivity) hh_lo hr1_pos hr1R10k
    linarith
  have hstep1 : nppMainLo 1 r1 - nppErr 1 r1 ≤
      Real.exp (4 * h) * (nppMainLo 1 r2 - nppErr 1 r2 - 1 / (10 : ℝ) ^ 10) := by
    have h1_4h : 1 + 4 * h ≤ Real.exp (4 * h) := by linarith [sq_nonneg h]
    calc nppMainLo 1 r1 - nppErr 1 r1
        ≤ (1 + 4 * h) * (nppMainLo 1 r2 - nppErr 1 r2 - 1 / (10 : ℝ) ^ 10) := by nlinarith [herr_dec 1]
      _ ≤ Real.exp (4 * h) * (nppMainLo 1 r2 - nppErr 1 r2 - 1 / (10 : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_right h1_4h hp1_2_nn
  exact hstep1

private lemma rem_quad_part4_gains {r1 r2 h : ℝ} (hr1_1975 : (79 / 4 : ℝ) ≤ r1)
    (hr2_eq : r2 = r1 + h) (hh_lo : (1 / 128 : ℝ) ≤ h) (hh14 : h ≤ 1 / 4) :
    ((1 / (2 * r1) - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) / (3 * r1)) + h ^ 2 / (2 * r1) ≤
      (1 + 4 * h + 8 * h ^ 2) * (1 / (6 * r2))) ∧
    ((1 / (4 * r1 ^ 2) - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) / (9 * r1 ^ 2)) + (3 / 10 : ℝ) * h / r1 ^ 2 ≤
      (1 + 4 * h + 8 * h ^ 2) * ((5 / 36 : ℝ) / r2 ^ 2)) ∧
    ((1 / (4 * r1 ^ 3) - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) * 2 / (27 * r1 ^ 3)) ≤
      (1 + 4 * h + 8 * h ^ 2) * ((19 / 108 : ℝ) / r2 ^ 3)) ∧
    ((3 / (8 * r1 ^ 4) - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) * 8 / (81 * r1 ^ 4)) ≤
      (1 + 4 * h + 8 * h ^ 2) * ((179 / 648 : ℝ) / r2 ^ 4)) := by
  have hr1_pos : 0 < r1 := by linarith only [hr1_1975]
  have hr2_pos : 0 < r2 := by linarith only [hr2_eq, hr1_pos, hh_lo]
  have hh_pos : 0 < h := by linarith only [hh_lo]
  have hpos_h : 0 ≤ 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3 := by
    have : 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3 = h ^ 2 * (2 - (4 / 3 : ℝ) * h) := by ring
    rw [this]; exact mul_nonneg (sq_nonneg h) (by linarith only [hh14])
  have hr2_ge : (79 / 4 : ℝ) ^ 2 ≤ r1 ^ 2 := by nlinarith only [hr1_1975]
  have hr3_ge : (79 / 4 : ℝ) ^ 3 ≤ r1 ^ 3 := by
    have : r1 ^ 3 = r1 * r1 ^ 2 := by ring
    nlinarith only [this, hr1_1975, hr2_ge]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Main `1/r` gain: `≥ h^2 / (2 r1)`
    rw [hr2_eq, ← sub_nonneg]
    have hid : (1 + 4 * h + 8 * h ^ 2) * (1 / (6 * (r1 + h))) -
        (1 / (2 * r1) - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) / (3 * r1) + h ^ 2 / (2 * r1)) =
        h * (r1 * (9 * h - (8 / 3 : ℝ) * h ^ 2) - (1 + 4 * h - h ^ 2 + (8 / 3 : ℝ) * h ^ 3)) /
          (6 * r1 * (r1 + h)) := by
      field_simp [hr1_pos.ne', (show r1 + h ≠ 0 by linarith only [hr1_pos, hh_pos])]; ring
    rw [hid]
    refine div_nonneg (mul_nonneg hh_pos.le ?_) (by positivity)
    have h9 : 0 ≤ 9 * h - (8 / 3 : ℝ) * h ^ 2 := by
      have : 9 * h - (8 / 3 : ℝ) * h ^ 2 = h * (9 - (8 / 3 : ℝ) * h) := by ring
      rw [this]; exact mul_nonneg hh_pos.le (by linarith only [hh14])
    have hquad : h ^ 2 ≤ (33 / 128 : ℝ) * h - 1 / 512 := by
      nlinarith only [mul_nonneg (show 0 ≤ h - 1 / 128 by linarith only [hh_lo]) (show 0 ≤ 1 / 4 - h by linarith only [hh14])]
    have hcube : h ^ 3 ≤ (1 / 4 : ℝ) * h ^ 2 := by
      have : h ^ 3 = h * h ^ 2 := by ring
      nlinarith only [this, hh14, sq_nonneg h]
    nlinarith only [hr1_1975, h9, hquad, hcube, hh_lo, hh14]
  · -- 2. Main `1/r^2` gain: `≥ (3 / 10) * h / r1^2`
    have h1 : (1 / (4 * r1 ^ 2) - (1 - 2 * h) / (9 * r1 ^ 2)) + (3 / 10 : ℝ) * h / r1 ^ 2 ≤
        (1 + 4 * h) * ((5 / 36 : ℝ) / r2 ^ 2) := by
      rw [hr2_eq, ← sub_nonneg]
      have hid : (1 + 4 * h) * ((5 / 36 : ℝ) / (r1 + h) ^ 2) -
          ((1 / (4 * r1 ^ 2) - (1 - 2 * h) / (9 * r1 ^ 2)) + (3 / 10 : ℝ) * h / r1 ^ 2) =
          h * (6 * r1 ^ 2 - (50 + 188 * h) * r1 - (25 + 94 * h) * h) / (180 * r1 ^ 2 * (r1 + h) ^ 2) := by
        field_simp [hr1_pos.ne', (show r1 + h ≠ 0 by linarith only [hr1_pos, hh_pos])]; ring
      rw [hid]
      refine div_nonneg (mul_nonneg hh_pos.le ?_) (by positivity)
      have ha : (50 + 188 * h) * r1 ≤ 97 * r1 := by nlinarith only [hh14, hr1_pos]
      have hb : (25 + 94 * h) * h ≤ 13 := by nlinarith only [hh_pos, hh14]
      nlinarith only [ha, hb, hr1_1975]
    have h2 : (1 + 4 * h) * ((5 / 36 : ℝ) / r2 ^ 2) ≤ (1 + 4 * h + 8 * h ^ 2) * ((5 / 36 : ℝ) / r2 ^ 2) := by
      nlinarith only [show 0 ≤ (5 / 36 : ℝ) / r2 ^ 2 by positivity, sq_nonneg h]
    have h3 : (1 / (4 * r1 ^ 2) - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) / (9 * r1 ^ 2)) ≤
        1 / (4 * r1 ^ 2) - (1 - 2 * h) / (9 * r1 ^ 2) := by
      have := div_le_div_of_nonneg_right (by linarith only [hpos_h] : 1 - 2 * h ≤ 1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3)
        (by positivity : 0 ≤ 9 * r1 ^ 2)
      linarith only [this]
    linarith only [h1, h2, h3]
  · -- 3. Main `1/r^3` gain: `≥ 0`
    have h1 : (1 / (4 * r1 ^ 3) - (1 - 2 * h) * 2 / (27 * r1 ^ 3)) ≤ (1 + 4 * h) * ((19 / 108 : ℝ) / r2 ^ 3) := by
      rw [hr2_eq, ← sub_nonneg]
      have hid : (1 + 4 * h) * ((19 / 108 : ℝ) / (r1 + h) ^ 3) -
          (1 / (4 * r1 ^ 3) - (1 - 2 * h) * 2 / (27 * r1 ^ 3)) =
          h * (60 * r1 ^ 3 - (57 + 48 * h) * r1 ^ 2 - (57 + 48 * h) * r1 * h - (19 + 16 * h) * h ^ 2) /
            (108 * r1 ^ 3 * (r1 + h) ^ 3) := by
        field_simp [hr1_pos.ne', (show r1 + h ≠ 0 by linarith only [hr1_pos, hh_pos])]; ring
      rw [hid]
      refine div_nonneg (mul_nonneg hh_pos.le ?_) (by positivity)
      have hc : 57 + 48 * h ≤ 69 := by linarith only [hh14]
      have h1a : (57 + 48 * h) * r1 ^ 2 ≤ 69 * r1 ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg r1)
      have h1b : (57 + 48 * h) * r1 * h ≤ 18 * r1 := by
        have hch : (57 + 48 * h) * h ≤ 18 := by nlinarith only [hc, hh_pos, hh14]
        have hmul := mul_le_mul_of_nonneg_right hch hr1_pos.le
        linarith only [hmul, show (57 + 48 * h) * r1 * h = ((57 + 48 * h) * h) * r1 by ring]
      have h1c : (19 + 16 * h) * h ^ 2 ≤ 2 := by nlinarith only [hh_pos, hh14]
      have hr3 : r1 ^ 3 = r1 * r1 ^ 2 := by ring
      nlinarith only [hr3, hr1_1975, hr2_ge, h1a, h1b, h1c]
    have h2 : (1 + 4 * h) * ((19 / 108 : ℝ) / r2 ^ 3) ≤ (1 + 4 * h + 8 * h ^ 2) * ((19 / 108 : ℝ) / r2 ^ 3) := by
      nlinarith only [show 0 ≤ (19 / 108 : ℝ) / r2 ^ 3 by positivity, sq_nonneg h]
    have h3 : 1 / (4 * r1 ^ 3) - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) * 2 / (27 * r1 ^ 3) ≤
        1 / (4 * r1 ^ 3) - (1 - 2 * h) * 2 / (27 * r1 ^ 3) := by
      have := div_le_div_of_nonneg_right (by linarith only [hpos_h] : (1 - 2 * h) * 2 ≤ (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) * 2)
        (by positivity : 0 ≤ 27 * r1 ^ 3)
      linarith only [this]
    linarith only [h1, h2, h3]
  · -- 4. Main `1/r^4` gain: `≥ 0`
    have h1 : (3 / (8 * r1 ^ 4) - (1 - 2 * h) * 8 / (81 * r1 ^ 4)) ≤ (1 + 4 * h) * ((179 / 648 : ℝ) / r2 ^ 4) := by
      rw [hr2_eq, ← sub_nonneg]
      have hid : (1 + 4 * h) * ((179 / 648 : ℝ) / (r1 + h) ^ 4) -
          (3 / (8 * r1 ^ 4) - (1 - 2 * h) * 8 / (81 * r1 ^ 4)) =
          h * (588 * r1 ^ 4 - 4 * (179 + 128 * h) * r1 ^ 3 - 6 * (179 + 128 * h) * r1 ^ 2 * h -
               4 * (179 + 128 * h) * r1 * h ^ 2 - (179 + 128 * h) * h ^ 3) /
            (648 * r1 ^ 4 * (r1 + h) ^ 4) := by
        field_simp [hr1_pos.ne', (show r1 + h ≠ 0 by linarith only [hr1_pos, hh_pos])]; ring
      rw [hid]
      refine div_nonneg (mul_nonneg hh_pos.le ?_) (by positivity)
      have hc : 179 + 128 * h ≤ 211 := by linarith only [hh14]
      have h1a : 4 * (179 + 128 * h) * r1 ^ 3 ≤ 844 * r1 ^ 3 := by
        have := mul_le_mul_of_nonneg_right hc (pow_nonneg hr1_pos.le 3); linarith only [this]
      have h1b : 6 * (179 + 128 * h) * r1 ^ 2 * h ≤ 317 * r1 ^ 2 := by
        have hch : 6 * (179 + 128 * h) * h ≤ 317 := by nlinarith only [hc, hh_pos, hh14]
        have := mul_le_mul_of_nonneg_right hch (sq_nonneg r1)
        linarith only [this, show 6 * (179 + 128 * h) * r1 ^ 2 * h = (6 * (179 + 128 * h) * h) * r1 ^ 2 by ring]
      have h1c : 4 * (179 + 128 * h) * r1 * h ^ 2 ≤ 53 * r1 := by
        have hch2 : 4 * (179 + 128 * h) * h ^ 2 ≤ 53 := by nlinarith only [hc, hh_pos, hh14]
        have := mul_le_mul_of_nonneg_right hch2 hr1_pos.le
        linarith only [this, show 4 * (179 + 128 * h) * r1 * h ^ 2 = (4 * (179 + 128 * h) * h ^ 2) * r1 by ring]
      have h1d : (179 + 128 * h) * h ^ 3 ≤ 4 := by
        have hh3 : h ^ 3 ≤ 1 / 64 := by
          have : h ^ 3 = h * h ^ 2 := by ring
          nlinarith only [this, hh_pos, hh14]
        nlinarith only [hc, hh3, hh_pos]
      have hr4 : r1 ^ 4 = r1 * r1 ^ 3 := by ring
      have hr3 : r1 ^ 3 = r1 * r1 ^ 2 := by ring
      nlinarith only [hr4, hr3, hr1_1975, hr2_ge, hr3_ge, h1a, h1b, h1c, h1d]
    have h2 : (1 + 4 * h) * ((179 / 648 : ℝ) / r2 ^ 4) ≤ (1 + 4 * h + 8 * h ^ 2) * ((179 / 648 : ℝ) / r2 ^ 4) := by
      nlinarith only [show 0 ≤ (179 / 648 : ℝ) / r2 ^ 4 by positivity, sq_nonneg h]
    have h3 : 3 / (8 * r1 ^ 4) - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) * 8 / (81 * r1 ^ 4) ≤
        3 / (8 * r1 ^ 4) - (1 - 2 * h) * 8 / (81 * r1 ^ 4) := by
      have := div_le_div_of_nonneg_right (by linarith only [hpos_h] : (1 - 2 * h) * 8 ≤ (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) * 8)
        (by positivity : 0 ≤ 81 * r1 ^ 4)
      linarith only [this]
    linarith only [h1, h2, h3]

private lemma rem_quad_analytic_part4 {fsiR : ℕ} (hfsi : 0 < fsiR) (hfsi128 : fsiR ≤ 128)
    {r1 r2 : ℝ} (hr1R19 : 19 ≤ r1) (hr1R10k : r1 ≤ 10000)
    (hr2R20 : 20 ≤ r2) (_hr2R10k : r2 ≤ 10000) (hr2_eq : r2 = r1 + 1 / (fsiR : ℝ)) :
    (nppMainLo 1 r1 - nppErr 1 r1) - Real.exp (-(2 * (1 / (fsiR : ℝ)))) * (nppMainHi 2 r1 + nppErr 2 r1) ≤
      Real.exp (4 * (1 / (fsiR : ℝ))) *
        ((nppMainLo 1 r2 - nppErr 1 r2) - (nppMainHi 2 r2 + nppErr 2 r2) - 2 / (10 : ℝ) ^ 10) := by
  set h : ℝ := 1 / (fsiR : ℝ)
  have hfsiR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsi
  have hh_lo : (1 / 128 : ℝ) ≤ h := by dsimp [h]; exact one_div_le_one_div_of_le hfsiR (by exact_mod_cast hfsi128)
  have hh_hi : h ≤ 1 := by dsimp [h]; exact div_le_one_of_le₀ (by exact_mod_cast hfsi) hfsiR.le
  have hr1_pos : 0 < r1 := by linarith only [hr1R19]
  have hr2_pos : 0 < r2 := by linarith only [hr2R20]
  have hcube_dec : ∀ {r r0 : ℝ}, 6 ≤ r0 → r0 ≤ r → r ^ 3 * Real.exp (-r / 2) ≤ r0 ^ 3 * Real.exp (-r0 / 2) :=
    fun h1 h2 => rem_quad_hcube_dec h1 h2
  have he22 := rem_quad_he22
  have he34 := rem_quad_he34
  obtain ⟨herr_dec, hr_err12, hexp4h, hexp_m2h⟩ := rem_quad_err_helpers hr1R19 hr1R10k hr2_eq hh_lo
  have h12 : ∀ r : ℝ, 0 < r → nppMainLo 1 r - nppMainHi 2 r =
      (1 / 6 : ℝ) / r + (5 / 36 : ℝ) / r ^ 2 + (19 / 108 : ℝ) / r ^ 3 + (179 / 648 : ℝ) / r ^ 4 := by
    intro r hr0; unfold nppMainLo nppMainHi; push_cast; field_simp [hr0.ne']; ring
  by_cases hsmall_fsi : fsiR ≤ 3
  · have hM2_ge : 1 / (6 * r2) ≤ nppMainLo 1 r2 - nppMainHi 2 r2 := by
      rw [h12 r2 hr2_pos]
      have hnn : 0 ≤ (5 / 36 : ℝ) / r2 ^ 2 + (19 / 108 : ℝ) / r2 ^ 3 + (179 / 648 : ℝ) / r2 ^ 4 := by positivity
      linarith only [hnn, show (1 / 6 : ℝ) / r2 = 1 / (6 * r2) by ring]
    have hM1_le : nppMainLo 1 r1 ≤ 1 / (2 * r1) + 1 / (3 * r1 ^ 2) := by
      unfold nppMainLo
      have hid : 1 / (((1 + 1 : ℕ) : ℝ) * r1) + 1 / (((1 + 1 : ℕ) : ℝ) * r1) ^ 2 +
          2 / (((1 + 1 : ℕ) : ℝ) * r1) ^ 3 + 6 / (((1 + 1 : ℕ) : ℝ) * r1) ^ 4 -
          (1 / (2 * r1) + 1 / (3 * r1 ^ 2)) = -(2 * r1 ^ 2 - 6 * r1 - 9) / (24 * r1 ^ 4) := by
        push_cast; field_simp [hr1_pos.ne']; ring
      have hneg : -(2 * r1 ^ 2 - 6 * r1 - 9) / (24 * r1 ^ 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hr1R19]) (by positivity)
      linarith only [hid, hneg]
    have hM1_le' : nppMainLo 1 r1 ≤ (52 / 100 : ℝ) / r1 := by
      have h1 : 1 / (3 * r1 ^ 2) ≤ (2 / 100 : ℝ) / r1 := by
        rw [div_le_div_iff₀ (by positivity) hr1_pos]; nlinarith only [hr1R19]
      have hsum : (50 / 100 : ℝ) / r1 + (2 / 100 : ℝ) / r1 = (52 / 100 : ℝ) / r1 := by ring
      linarith only [hM1_le, h1, hsum, show 1 / (2 * r1) = (50 / 100 : ℝ) / r1 by ring]
    have herr_tot : nppErr 1 r2 + nppErr 2 r2 + 2 / (10 : ℝ) ^ 10 ≤ (5 / 1000 : ℝ) / r1 := by
      have h1 : nppErr 1 r2 + nppErr 2 r2 ≤ (4 / 1000 : ℝ) / r1 := by
        have hle := add_le_add (herr_dec 1) (herr_dec 2)
        have hmul : (nppErr 1 r2 + nppErr 2 r2) * r1 ≤ 4 / 1000 := by
          have := mul_le_mul_of_nonneg_right hle hr1_pos.le
          linarith only [this, hr_err12]
        exact (le_div_iff₀ hr1_pos).mpr hmul
      have h2 : 2 / (10 : ℝ) ^ 10 ≤ (1 / 1000 : ℝ) / r1 := by
        rw [le_div_iff₀ hr1_pos]; linarith only [hr1R10k]
      have hsum : (4 / 1000 : ℝ) / r1 + (1 / 1000 : ℝ) / r1 = (5 / 1000 : ℝ) / r1 := by ring
      linarith only [h1, h2, hsum]
    have hm2_nn : 0 ≤ Real.exp (-(2 * h)) * (nppMainHi 2 r1 + nppErr 2 r1) := by
      unfold nppMainHi nppErr; positivity
    have he1_nn : 0 ≤ nppErr 1 r1 := by unfold nppErr; positivity
    have hcases : fsiR = 1 ∨ fsiR = 2 ∨ fsiR = 3 := by lia
    have hgoal : (52 / 100 : ℝ) / r1 ≤ Real.exp (4 * h) * (1 / (6 * r2) - (5 / 1000 : ℝ) / r1) := by
      rw [hr2_eq]
      have hinner : (15 / 100 : ℝ) / r1 ≤ 1 / (6 * (r1 + h)) - (5 / 1000 : ℝ) / r1 := by
        rw [← sub_nonneg]
        have hid : 1 / (6 * (r1 + h)) - (5 / 1000 : ℝ) / r1 - (15 / 100 : ℝ) / r1 =
            (7 * r1 - 93 * h) / (600 * r1 * (r1 + h)) := by
          field_simp [hr1_pos.ne', (show r1 + h ≠ 0 by linarith only [hr1_pos, hh_lo])]; ring
        rw [hid]; exact div_nonneg (by linarith only [hr1R19, hh_hi]) (by positivity)
      have he4_ge : (37 / 10 : ℝ) ≤ Real.exp (4 * h) := by
        have h1 : (4 / 3 : ℝ) ≤ 4 * h := by
          rcases hcases with rfl | rfl | rfl <;> (dsimp [h]; norm_num)
        have h2 : (37 / 10 : ℝ) ≤ Real.exp (4 / 3 : ℝ) := by
          have := exp_ge_of_lo18 4 3 (by decide) (by decide) (37 / 10 : ℝ) (by
            have hv : (37 : ℤ) * SW18 ≤ expPosLo18 4 3 * 10 := by decide +kernel
            have hvR : (37 : ℝ) * (SW18 : ℝ) ≤ (expPosLo18 4 3 : ℝ) * 10 := by exact_mod_cast hv
            rw [div_le_div_iff₀ (by norm_num) SW18_real_pos]; linarith only [hvR])
          simpa using this
        exact h2.trans (Real.exp_le_exp.mpr h1)
      have hstep := mul_le_mul he4_ge hinner (by positivity) (Real.exp_pos _).le
      have hrew : (37 / 10 : ℝ) * ((15 / 100 : ℝ) / r1) = (555 / 1000 : ℝ) / r1 := by ring
      have h52 : (52 / 100 : ℝ) / r1 ≤ (555 / 1000 : ℝ) / r1 := div_le_div_of_nonneg_right (by norm_num) hr1_pos.le
      linarith only [hstep, hrew, h52]
    have hsub_le : 1 / (6 * r2) - (5 / 1000 : ℝ) / r1 ≤
        (nppMainLo 1 r2 - nppErr 1 r2) - (nppMainHi 2 r2 + nppErr 2 r2) - 2 / (10 : ℝ) ^ 10 := by
      linarith only [hM2_ge, herr_tot]
    exact (show _ ≤ (52 / 100 : ℝ) / r1 by linarith only [hM1_le', hm2_nn, he1_nn]).trans
      (hgoal.trans (mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le))
  · push Not at hsmall_fsi
    have hh14 : h ≤ 1 / 4 := by
      dsimp [h]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hsmall_fsi)
    have hr1_1975 : (79 / 4 : ℝ) ≤ r1 := by linarith only [hr2R20, hr2_eq, hh14]
    have he4h_up : Real.exp (4 * h) ≤ 1 + 4 * h + 16 * h ^ 2 := by
      have h0 := exp_le_one_add_add_sq (x := 4 * h) (by positivity) (by linarith only [hh14])
      have hsq : (4 * h) ^ 2 = 16 * h ^ 2 := by ring
      linarith only [h0, hsq]
    have hem2h_up : 1 - Real.exp (-(2 * h)) ≤ 2 * h := by
      have := Real.add_one_le_exp (-(2 * h)); linarith only [this]
    obtain ⟨hg_r1, hg_r2, hg_r3, hg_r4⟩ := rem_quad_part4_gains hr1_1975 hr2_eq hh_lo hh14
    have hM_tot : (nppMainLo 1 r1 - Real.exp (-(2 * h)) * nppMainHi 2 r1) +
        (h ^ 2 / (2 * r1) + (3 / 10 : ℝ) * h / r1 ^ 2) ≤
        Real.exp (4 * h) * (nppMainLo 1 r2 - nppMainHi 2 r2) := by
      have hM2_nn : 0 ≤ nppMainLo 1 r2 - nppMainHi 2 r2 := by rw [h12 r2 hr2_pos]; positivity
      have hM2_hi : 0 ≤ nppMainHi 2 r1 := by unfold nppMainHi; positivity
      have hsub_e : nppMainLo 1 r1 - Real.exp (-(2 * h)) * nppMainHi 2 r1 ≤
          nppMainLo 1 r1 - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) * nppMainHi 2 r1 := by
        have := mul_le_mul_of_nonneg_right hexp_m2h hM2_hi; linarith only [this]
      have hsum_m : (nppMainLo 1 r1 - (1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3) * nppMainHi 2 r1) +
          (h ^ 2 / (2 * r1) + (3 / 10 : ℝ) * h / r1 ^ 2) ≤
          (1 + 4 * h + 8 * h ^ 2) * (nppMainLo 1 r2 - nppMainHi 2 r2) := by
        rw [h12 r2 hr2_pos]
        have h1eq : nppMainLo 1 r1 = 1 / (2 * r1) + 1 / (4 * r1 ^ 2) + 1 / (4 * r1 ^ 3) + 3 / (8 * r1 ^ 4) := by
          unfold nppMainLo; push_cast; field_simp [hr1_pos.ne']; ring
        have h2eq : nppMainHi 2 r1 = 1 / (3 * r1) + 1 / (9 * r1 ^ 2) + 2 / (27 * r1 ^ 3) + 8 / (81 * r1 ^ 4) := by
          unfold nppMainHi; push_cast; field_simp [hr1_pos.ne']; ring
        rw [h1eq, h2eq]
        set E := 1 - 2 * h + 2 * h ^ 2 - (4 / 3 : ℝ) * h ^ 3
        set P := 1 + 4 * h + 8 * h ^ 2
        have hL : (1 / (2 * r1) + 1 / (4 * r1 ^ 2) + 1 / (4 * r1 ^ 3) + 3 / (8 * r1 ^ 4) -
            E * (1 / (3 * r1) + 1 / (9 * r1 ^ 2) + 2 / (27 * r1 ^ 3) + 8 / (81 * r1 ^ 4))) +
            (h ^ 2 / (2 * r1) + (3 / 10 : ℝ) * h / r1 ^ 2) =
            ((1 / (2 * r1) - E / (3 * r1)) + h ^ 2 / (2 * r1)) +
            ((1 / (4 * r1 ^ 2) - E / (9 * r1 ^ 2)) + (3 / 10 : ℝ) * h / r1 ^ 2) +
            (1 / (4 * r1 ^ 3) - E * 2 / (27 * r1 ^ 3)) +
            (3 / (8 * r1 ^ 4) - E * 8 / (81 * r1 ^ 4)) := by ring
        have hR : P * ((1 / 6 : ℝ) / r2 + (5 / 36 : ℝ) / r2 ^ 2 + (19 / 108 : ℝ) / r2 ^ 3 + (179 / 648 : ℝ) / r2 ^ 4) =
            P * (1 / (6 * r2)) + P * ((5 / 36 : ℝ) / r2 ^ 2) + P * ((19 / 108 : ℝ) / r2 ^ 3) + P * ((179 / 648 : ℝ) / r2 ^ 4) := by ring
        linarith only [hL, hR, hg_r1, hg_r2, hg_r3, hg_r4]
      exact (by linarith only [hsub_e, hsum_m] : _ ≤ (1 + 4 * h + 8 * h ^ 2) * (nppMainLo 1 r2 - nppMainHi 2 r2)).trans
        (mul_le_mul_of_nonneg_right hexp4h hM2_nn)
    have he9875 : Real.exp (-(79 / 8 : ℝ)) ≤ 5146 / (10 : ℝ) ^ 8 := by
      have hx := expNegHi18_sound 79 (den := 8) (by decide +kernel)
      have hv : expNegHi18 79 8 * 10 ^ 8 ≤ 5146 * SW18 := by decide +kernel
      have hvR : (expNegHi18 79 8 : ℝ) * (10 : ℝ) ^ 8 ≤ 5146 * (SW18 : ℝ) := by exact_mod_cast hv
      have h3 : (expNegHi18 79 8 : ℝ) / (SW18 : ℝ) ≤ 5146 / (10 : ℝ) ^ 8 := by
        rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith only [hvR]
      have hx' : Real.exp (-(79 / 8 : ℝ)) ≤ (expNegHi18 79 8 : ℝ) / (SW18 : ℝ) := by simpa using hx
      exact hx'.trans h3
    have hr2_err : r1 ^ 2 * (4 * nppErr 1 r1 + 6 * nppErr 2 r1) ≤ 28 / 100 := by
      unfold nppErr
      have hc : r1 ^ 3 * Real.exp (-r1 / 2) ≤ (79 / 4 : ℝ) ^ 3 * (5146 / (10 : ℝ) ^ 8) :=
        (hcube_dec (r := r1) (r0 := 79 / 4) (by norm_num) hr1_1975).trans (by
          rw [show -(79 / 4 : ℝ) / 2 = -(79 / 8 : ℝ) by ring]; exact mul_le_mul_of_nonneg_left he9875 (by norm_num))
      have he2_r2 : r1 ^ 2 * Real.exp (-(2 * (r1 - 8))) ≤ 1 / 100000 := by
        by_cases hr25 : r1 ≤ 25
        · have h1 : Real.exp (-(2 * (r1 - 8))) ≤ 1 / (10 : ℝ) ^ 9 :=
            (Real.exp_le_exp.mpr (by linarith only [hr1R19])).trans he22
          have hsq : r1 ^ 2 ≤ 625 := by nlinarith only [hr1R19, hr25]
          have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg r1)
          nlinarith only [hmul, hsq]
        · push Not at hr25
          have h1 : Real.exp (-(2 * (r1 - 8))) ≤ 1 / (10 : ℝ) ^ 14 :=
            (Real.exp_le_exp.mpr (by linarith only [hr25])).trans he34
          have hsq : r1 ^ 2 ≤ 10000 ^ 2 := by nlinarith only [hr1R19, hr1R10k]
          have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg r1)
          nlinarith only [hmul, hsq]
      have he3_r2 : r1 ^ 2 * Real.exp (-(3 * (r1 - 8))) ≤ 1 / 100000 := by
        have h1 : Real.exp (-(3 * (r1 - 8))) ≤ Real.exp (-(2 * (r1 - 8))) :=
          Real.exp_le_exp.mpr (by linarith only [hr1R19])
        exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg r1)).trans he2_r2
      have hrew : r1 ^ 2 * (4 * ((((4 * 1 + 1 : ℕ) : ℝ) / ((25 * (2 * 1 + 1) : ℕ) : ℝ)) * r1 * Real.exp (-r1 / 2) +
            2 * Real.exp (-(((1 + 1 : ℕ) : ℝ) * (r1 - 8)))) +
          6 * ((((4 * 2 + 1 : ℕ) : ℝ) / ((25 * (2 * 2 + 1) : ℕ) : ℝ)) * r1 * Real.exp (-r1 / 2) +
            2 * Real.exp (-(((2 + 1 : ℕ) : ℝ) * (r1 - 8))))) =
          (262 / 375 : ℝ) * (r1 ^ 3 * Real.exp (-r1 / 2)) +
          8 * (r1 ^ 2 * Real.exp (-(2 * (r1 - 8)))) + 12 * (r1 ^ 2 * Real.exp (-(3 * (r1 - 8)))) := by
        have he2eq : ((1 + 1 : ℕ) : ℝ) * (r1 - 8) = 2 * (r1 - 8) := by norm_num
        have he3eq : ((2 + 1 : ℕ) : ℝ) * (r1 - 8) = 3 * (r1 - 8) := by norm_num
        rw [he2eq, he3eq]; norm_num; ring
      rw [hrew]; linarith only [hc, he2_r2, he3_r2]
    have herr_cost :
        Real.exp (4 * h) * (nppErr 1 r2 + nppErr 2 r2 + 2 / (10 : ℝ) ^ 10) -
        (nppErr 1 r1 + Real.exp (-(2 * h)) * nppErr 2 r1) ≤
        h ^ 2 / (2 * r1) + (3 / 10 : ℝ) * h / r1 ^ 2 := by
      have he1_nn : 0 ≤ nppErr 1 r1 := by unfold nppErr; positivity
      have he2_nn : 0 ≤ nppErr 2 r1 := by unfold nppErr; positivity
      have hcrude : Real.exp (4 * h) * (nppErr 1 r2 + nppErr 2 r2) -
          (nppErr 1 r1 + Real.exp (-(2 * h)) * nppErr 2 r1) ≤
          (4 * h + 16 * h ^ 2) * nppErr 1 r1 + (6 * h + 16 * h ^ 2) * nppErr 2 r1 := by
        have h1 : Real.exp (4 * h) * (nppErr 1 r2 + nppErr 2 r2) ≤
            (1 + 4 * h + 16 * h ^ 2) * (nppErr 1 r1 + nppErr 2 r1) :=
          mul_le_mul he4h_up (add_le_add (herr_dec 1) (herr_dec 2))
            (by unfold nppErr; positivity) (by positivity)
        have h2 : (1 - 2 * h) * nppErr 2 r1 ≤ Real.exp (-(2 * h)) * nppErr 2 r1 :=
          mul_le_mul_of_nonneg_right (by linarith only [hem2h_up]) he2_nn
        linarith only [h1, h2]
      have hterm_h : h * (4 * nppErr 1 r1 + 6 * nppErr 2 r1) ≤ (28 / 100 : ℝ) * h / r1 ^ 2 := by
        have h1 : 4 * nppErr 1 r1 + 6 * nppErr 2 r1 ≤ (28 / 100 : ℝ) / r1 ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hr1_pos)).mpr (by linarith only [hr2_err, mul_comm (r1 ^ 2) (4 * nppErr 1 r1 + 6 * nppErr 2 r1)])
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ h)
        linarith only [hmul, show h * ((28 / 100 : ℝ) / r1 ^ 2) = (28 / 100 : ℝ) * h / r1 ^ 2 by ring]
      have hterm_h2 : 16 * h ^ 2 * (nppErr 1 r1 + nppErr 2 r1) ≤ (1 / 10 : ℝ) * (h ^ 2 / r1) := by
        have h1 : nppErr 1 r1 + nppErr 2 r1 ≤ (4 / 1000 : ℝ) / r1 :=
          (le_div_iff₀ hr1_pos).mpr (by linarith only [hr_err12, mul_comm r1 (nppErr 1 r1 + nppErr 2 r1)])
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * h ^ 2)
        have hrew : 16 * h ^ 2 * ((4 / 1000 : ℝ) / r1) = (64 / 1000 : ℝ) * (h ^ 2 / r1) := by ring
        have hnn : 0 ≤ h ^ 2 / r1 := by positivity
        linarith only [hmul, hrew, hnn]
      have hterm_rnd : Real.exp (4 * h) * (2 / (10 : ℝ) ^ 10) ≤ (2 / 5 : ℝ) * (h ^ 2 / r1) := by
        have he4_3 : Real.exp (4 * h) ≤ 3 := by nlinarith only [he4h_up, hh14, hh_lo]
        have hh2 : (1 / 128 : ℝ) ^ 2 / 10000 ≤ h ^ 2 / r1 :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hh_lo 2) hr1_pos hr1R10k
        linarith only [he4_3, hh2]
      have hrew : (4 * h + 16 * h ^ 2) * nppErr 1 r1 + (6 * h + 16 * h ^ 2) * nppErr 2 r1 =
          h * (4 * nppErr 1 r1 + 6 * nppErr 2 r1) + 16 * h ^ 2 * (nppErr 1 r1 + nppErr 2 r1) := by ring
      have h310 : (28 / 100 : ℝ) * h / r1 ^ 2 ≤ (3 / 10 : ℝ) * h / r1 ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hh_lo]) (sq_nonneg r1)
      have hhalf : (1 / 10 : ℝ) * (h ^ 2 / r1) + (2 / 5 : ℝ) * (h ^ 2 / r1) = h ^ 2 / (2 * r1) := by ring
      have hexp_dist : Real.exp (4 * h) * (nppErr 1 r2 + nppErr 2 r2 + 2 / (10 : ℝ) ^ 10) =
          Real.exp (4 * h) * (nppErr 1 r2 + nppErr 2 r2) + Real.exp (4 * h) * (2 / (10 : ℝ) ^ 10) := by ring
      linarith only [hcrude, hrew, hterm_h, hterm_h2, hterm_rnd, h310, hhalf, hexp_dist]
    have hdist : Real.exp (4 * h) * ((nppMainLo 1 r2 - nppErr 1 r2) - (nppMainHi 2 r2 + nppErr 2 r2) - 2 / (10 : ℝ) ^ 10) =
        Real.exp (4 * h) * (nppMainLo 1 r2 - nppMainHi 2 r2) -
        Real.exp (4 * h) * (nppErr 1 r2 + nppErr 2 r2 + 2 / (10 : ℝ) ^ 10) := by ring
    have hdistL : (nppMainLo 1 r1 - nppErr 1 r1) - Real.exp (-(2 * h)) * (nppMainHi 2 r1 + nppErr 2 r1) =
        (nppMainLo 1 r1 - Real.exp (-(2 * h)) * nppMainHi 2 r1) -
        (nppErr 1 r1 + Real.exp (-(2 * h)) * nppErr 2 r1) := by ring
    linarith only [hM_tot, herr_cost, hdist, hdistL]

/-- Block-boundary monotonicity for `quad` mode across `r1 = 2 * bIdx - 1 / fsiR → r2 = 2 * bIdx`
    (`bIdx ≥ 10`, `bIdx ≤ 5000`, `0 < fsiR ≤ 128`).
    Directly implies `rem_Nat(blk1End) ≤ rem_Nat(blk1End + 1)` for every `t = exp(2 r2 - v) ∈ [0, 1]`! -/
theorem rem_quad_block_boundary_mono
    {fsiR bIdx : ℕ} (hfsi : 0 < fsiR) (hfsi128 : fsiR ≤ 128)
    (hb10 : 10 ≤ bIdx) (hb5k : bIdx ≤ 5000)
    {eHalf1 eM8_2_1 eM8_3_1 eHalf2 eM8_2_2 eM8_3_2 : ℕ}
    (heH1 : (eHalf1 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13)
    (heM21 : (eM8_2_1 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * (((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ) - 8))) + 1 / (10 : ℝ) ^ 15)
    (heM31 : (eM8_3_1 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(3 * (((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ) - 8))) + 1 / (10 : ℝ) ^ 15)
    (heH2 : (eHalf2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13)
    (heM22 : (eM8_2_2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * (((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ) - 8))) + 1 / (10 : ℝ) ^ 15)
    (heM32 : (eM8_3_2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(3 * (((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ) - 8))) + 1 / (10 : ℝ) ^ 15)
    (heH1_lo : Real.exp (-(((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) ≤ (eHalf1 : ℝ) / (S18N : ℝ))
    (heM21_lo : Real.exp (-(2 * (((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ) - 8))) ≤ (eM8_2_1 : ℝ) / (S18N : ℝ))
    (heM31_lo : Real.exp (-(3 * (((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ) - 8))) ≤ (eM8_3_1 : ℝ) / (S18N : ℝ)) :
    let rN1 := 2 * bIdx * fsiR - 1
    let rN2 := 2 * bIdx * fsiR
    let h : ℝ := 1 / (fsiR : ℝ)
    let p1_1 := (normPrimePowerNat18 rN1 fsiR 1 eHalf1 eM8_2_1).1
    let p2_1 := (normPrimePowerNat18 rN1 fsiR 2 eHalf1 eM8_3_1).2
    let p1_2 := (normPrimePowerNat18 rN2 fsiR 1 eHalf2 eM8_2_2).1
    let p2_2 := (normPrimePowerNat18 rN2 fsiR 2 eHalf2 eM8_3_2).2
    3 * p2_1 ≤ 2 * p1_1 ∧ 3 * p2_2 ≤ 2 * p1_2 ∧
    (p1_1 : ℝ) / (S18N : ℝ) ≤ Real.exp (4 * h) * ((p1_2 : ℝ) / (S18N : ℝ)) ∧
    (p1_1 : ℝ) / (S18N : ℝ) - Real.exp (-(2 * h)) * ((p2_1 : ℝ) / (S18N : ℝ)) ≤
      Real.exp (4 * h) * ((p1_2 : ℝ) / (S18N : ℝ) - (p2_2 : ℝ) / (S18N : ℝ)) := by
  intro rN1 rN2 h p1_1 p2_1 p1_2 p2_2
  set r1 : ℝ := (rN1 : ℝ) / (fsiR : ℝ)
  set r2 : ℝ := (rN2 : ℝ) / (fsiR : ℝ)
  have hfsiR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsi
  have h20f : 20 * fsiR ≤ 2 * bIdx * fsiR := by nlinarith only [hb10, hfsi]
  have h10kf : 2 * bIdx * fsiR ≤ 10000 * fsiR := by nlinarith only [hb5k, hfsi]
  have hr1_ge19 : 19 * fsiR ≤ rN1 := by dsimp [rN1]; lia
  have hr1_le10k : rN1 ≤ 10000 * fsiR := by dsimp [rN1]; lia
  have hr2_ge19 : 19 * fsiR ≤ rN2 := by dsimp [rN2]; lia
  have hr2_le10k : rN2 ≤ 10000 * fsiR := by dsimp [rN2]; lia
  have hr1R19 : (19 : ℝ) ≤ r1 := by dsimp [r1]; rw [le_div_iff₀ hfsiR]; exact_mod_cast hr1_ge19
  have hr1R10k : r1 ≤ 10000 := by dsimp [r1]; rw [div_le_iff₀ hfsiR]; exact_mod_cast hr1_le10k
  have hr2R20 : (20 : ℝ) ≤ r2 := by
    dsimp [r2, rN2]; rw [le_div_iff₀ hfsiR]; exact_mod_cast (show 20 * fsiR ≤ 2 * bIdx * fsiR by nlinarith)
  have hr2R10k : r2 ≤ 10000 := by dsimp [r2]; rw [div_le_iff₀ hfsiR]; exact_mod_cast hr2_le10k
  have hr2_eq : r2 = r1 + h := by
    dsimp [r1, r2, rN1, rN2, h]
    rw [Nat.cast_sub (show 1 ≤ 2 * bIdx * fsiR by nlinarith)]; push_cast; field_simp [hfsiR.ne']; ring
  have hh_lo : (1 / 128 : ℝ) ≤ h := by dsimp [h]; exact one_div_le_one_div_of_le hfsiR (by exact_mod_cast hfsi128)
  have hh_hi : h ≤ 1 := by dsimp [h]; exact div_le_one_of_le₀ (by exact_mod_cast hfsi) hfsiR.le
  have hr1_pos : 0 < r1 := by linarith
  have hr2_pos : 0 < r2 := by linarith
  have g11 := (normPrimePowerNat18_gap hfsi (Or.inl rfl) hr1_ge19 hr1_le10k heH1 (by simpa using heM21)).1
  have g21 := (normPrimePowerNat18_gap hfsi (Or.inr rfl) hr1_ge19 hr1_le10k heH1 (by simpa using heM31)).2
  have g12 := (normPrimePowerNat18_gap hfsi (Or.inl rfl) hr2_ge19 hr2_le10k heH2 (by simpa using heM22)).1
  have g22 := (normPrimePowerNat18_gap hfsi (Or.inr rfl) hr2_ge19 hr2_le10k heH2 (by simpa using heM32)).2
  have hcube_dec : ∀ {r r0 : ℝ}, 6 ≤ r0 → r0 ≤ r → r ^ 3 * Real.exp (-r / 2) ≤ r0 ^ 3 * Real.exp (-r0 / 2) :=
    fun h1 h2 => rem_quad_hcube_dec h1 h2
  have he22 := rem_quad_he22
  have he33 := rem_quad_he33
  have he34 := rem_quad_he34
  have hbranch1_exact : ∀ r : ℝ, 19 ≤ r → r ≤ 10000 →
      (1 / (10 : ℝ) ^ 9) < 2 * (nppMainLo 1 r - nppErr 1 r) - 3 * (nppMainHi 2 r + nppErr 2 r) :=
    fun _ h1 h2 => rem_quad_branch1_exact h1 h2
  have hb1 : 3 * p2_1 ≤ 2 * p1_1 := by
    have h := hbranch1_exact r1 hr1R19 hr1R10k
    have hR : 3 * ((p2_1 : ℝ) / (S18N : ℝ)) ≤ 2 * ((p1_1 : ℝ) / (S18N : ℝ)) := by linarith
    have hR2 : (3 * p2_1 : ℝ) ≤ (2 * p1_1 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hR S18N_real_pos.le
      simp only [mul_div_assoc', div_mul_cancel₀ _ S18N_real_pos.ne'] at this; exact this
    exact_mod_cast hR2
  have hb2 : 3 * p2_2 ≤ 2 * p1_2 := by
    have h := hbranch1_exact r2 (by linarith) hr2R10k
    have hR : 3 * ((p2_2 : ℝ) / (S18N : ℝ)) ≤ 2 * ((p1_2 : ℝ) / (S18N : ℝ)) := by linarith
    have hR2 : (3 * p2_2 : ℝ) ≤ (2 * p1_2 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hR S18N_real_pos.le
      simp only [mul_div_assoc', div_mul_cancel₀ _ S18N_real_pos.ne'] at this; exact this
    exact_mod_cast hR2
  -- Outward bounds on `p1_1` and `p2_1`
  have hp1_1_le : (p1_1 : ℝ) / (S18N : ℝ) ≤ nppMainLo 1 r1 - nppErr 1 r1 := by
    have hd_pos : 0 < 2 * rN1 := by lia
    set dNum := 2 * rN1
    set invDLo := (fsiR * S18N) / dNum
    set invD : ℝ := 1 / (2 * r1)
    have h1Lo : (invDLo : ℝ) / (S18N : ℝ) ≤ invD := by
      rw [div_le_iff₀ S18N_real_pos]
      have h := floorDivN_le (fsiR * S18N) hd_pos
      have heq : invD * (S18N : ℝ) = ((fsiR * S18N : ℕ) : ℝ) / (dNum : ℝ) := by
        dsimp [invD, r1, dNum]; push_cast
        field_simp [hfsiR.ne', (show (0 : ℝ) < (rN1 : ℝ) by exact_mod_cast (show 0 < rN1 by lia)).ne']
      rw [heq]; exact h
    have h2Lo : (mulLoN invDLo invDLo : ℝ) / (S18N : ℝ) ≤ invD ^ 2 := by rw [sq]; exact mulLoN_sound h1Lo h1Lo
    have h3Lo : (mulLoN (mulLoN invDLo invDLo) invDLo : ℝ) / (S18N : ℝ) ≤ invD ^ 3 := by
      rw [show invD ^ 3 = invD ^ 2 * invD by ring]; exact mulLoN_sound h2Lo h1Lo
    have h4Lo : (mulLoN (mulLoN invDLo invDLo) (mulLoN invDLo invDLo) : ℝ) / (S18N : ℝ) ≤ invD ^ 4 := by
      rw [show invD ^ 4 = invD ^ 2 * invD ^ 2 by ring]; exact mulLoN_sound h2Lo h2Lo
    have hfac_ge : (1 / 15 : ℝ) * r1 ≤ (ceilDivN (5 * rN1 * S18N) (75 * fsiR) : ℝ) / (S18N : ℝ) := by
      have hc := le_ceilDivN (5 * rN1 * S18N) (show 0 < 75 * fsiR by lia)
      rw [le_div_iff₀ S18N_real_pos]; refine le_trans (le_of_eq ?_) hc
      dsimp [r1]; push_cast; field_simp [hfsiR.ne']; ring
    have herr_ge : nppErr 1 r1 ≤ ((mulHiN (ceilDivN (5 * rN1 * S18N) (75 * fsiR)) eHalf1 + 2 * eM8_2_1 : ℕ) : ℝ) / (S18N : ℝ) := by
      unfold nppErr
      have hm := mulHiN_sound (by positivity) (Real.exp_pos _).le hfac_ge heH1_lo
      push_cast; rw [add_div, mul_div_assoc]
      have heM : Real.exp (-(2 * (r1 - 8))) ≤ (eM8_2_1 : ℝ) / (S18N : ℝ) := by simpa [r1, rN1] using heM21_lo
      have h575 : (5 : ℝ) / 75 * r1 * Real.exp (-r1 / 2) = (1 / 15 : ℝ) * r1 * Real.exp (-r1 / 2) := by ring
      linarith only [hm, heM, h575]
    have hm_le : ((invDLo + mulLoN invDLo invDLo + 2 * mulLoN (mulLoN invDLo invDLo) invDLo +
        6 * mulLoN (mulLoN invDLo invDLo) (mulLoN invDLo invDLo) : ℕ) : ℝ) / (S18N : ℝ) ≤ nppMainLo 1 r1 := by
      have hnpp : nppMainLo 1 r1 = invD + invD ^ 2 + 2 * invD ^ 3 + 6 * invD ^ 4 := by
        unfold nppMainLo; dsimp [invD]; field_simp [hr1_pos.ne']
      rw [hnpp]; push_cast; simp only [add_div, mul_div_assoc]; linarith only [h1Lo, h2Lo, h3Lo, h4Lo]
    have hpos_m : 0 < nppMainLo 1 r1 - nppErr 1 r1 := by
      have hbr := hbranch1_exact r1 hr1R19 hr1R10k
      have h2pos : 0 ≤ nppMainHi 2 r1 + nppErr 2 r1 := by unfold nppMainHi nppErr; positivity
      linarith
    dsimp [p1_1, normPrimePowerNat18]
    set mL := invDLo + mulLoN invDLo invDLo + 2 * mulLoN (mulLoN invDLo invDLo) invDLo +
      6 * mulLoN (mulLoN invDLo invDLo) (mulLoN invDLo invDLo)
    set eN := mulHiN (ceilDivN (5 * rN1 * S18N) (75 * fsiR)) eHalf1 + 2 * eM8_2_1
    by_cases hle : eN ≤ mL
    · rw [Nat.cast_sub hle, sub_div]; linarith
    · rw [Nat.sub_eq_zero_of_le (by lia), Nat.cast_zero, zero_div]; linarith
  have hp2_1_ge : nppMainHi 2 r1 + nppErr 2 r1 ≤ (p2_1 : ℝ) / (S18N : ℝ) := by
    have hd_pos : 0 < 3 * rN1 := by lia
    set dNum := 3 * rN1
    set invDHi := ceilDivN (fsiR * S18N) dNum
    set invD : ℝ := 1 / (3 * r1)
    have h1Hi : invD ≤ (invDHi : ℝ) / (S18N : ℝ) := by
      rw [le_div_iff₀ S18N_real_pos]
      have h := le_ceilDivN (fsiR * S18N) hd_pos
      have heq : invD * (S18N : ℝ) = ((fsiR * S18N : ℕ) : ℝ) / (dNum : ℝ) := by
        dsimp [invD, r1, dNum]; push_cast
        field_simp [hfsiR.ne', (show (0 : ℝ) < (rN1 : ℝ) by exact_mod_cast (show 0 < rN1 by lia)).ne']
      rw [heq]; exact h
    have hinv_nn : 0 ≤ invD := by dsimp [invD]; positivity
    have h2Hi : invD ^ 2 ≤ (mulHiN invDHi invDHi : ℝ) / (S18N : ℝ) := by rw [sq]; exact mulHiN_sound hinv_nn hinv_nn h1Hi h1Hi
    have h3Hi : invD ^ 3 ≤ (mulHiN (mulHiN invDHi invDHi) invDHi : ℝ) / (S18N : ℝ) := by
      rw [show invD ^ 3 = invD ^ 2 * invD by ring]; exact mulHiN_sound (sq_nonneg _) hinv_nn h2Hi h1Hi
    have h4Hi : invD ^ 4 ≤ (mulHiN (mulHiN invDHi invDHi) (mulHiN invDHi invDHi) : ℝ) / (S18N : ℝ) := by
      rw [show invD ^ 4 = invD ^ 2 * invD ^ 2 by ring]; exact mulHiN_sound (sq_nonneg _) (sq_nonneg _) h2Hi h2Hi
    have hfac_ge : (9 / 125 : ℝ) * r1 ≤ (ceilDivN (9 * rN1 * S18N) (125 * fsiR) : ℝ) / (S18N : ℝ) := by
      have hc := le_ceilDivN (9 * rN1 * S18N) (show 0 < 125 * fsiR by lia)
      rw [le_div_iff₀ S18N_real_pos]; refine le_trans (le_of_eq ?_) hc
      dsimp [r1]; push_cast; field_simp [hfsiR.ne']
    have herr_ge : nppErr 2 r1 ≤ ((mulHiN (ceilDivN (9 * rN1 * S18N) (125 * fsiR)) eHalf1 + 2 * eM8_3_1 : ℕ) : ℝ) / (S18N : ℝ) := by
      unfold nppErr
      have hm := mulHiN_sound (by positivity) (Real.exp_pos _).le hfac_ge heH1_lo
      push_cast; rw [add_div, mul_div_assoc]
      have heM : Real.exp (-(3 * (r1 - 8))) ≤ (eM8_3_1 : ℝ) / (S18N : ℝ) := by simpa [r1, rN1] using heM31_lo
      linarith only [hm, heM]
    have hm_ge : nppMainHi 2 r1 ≤ ((invDHi + mulHiN invDHi invDHi + 2 * mulHiN (mulHiN invDHi invDHi) invDHi +
        8 * mulHiN (mulHiN invDHi invDHi) (mulHiN invDHi invDHi) : ℕ) : ℝ) / (S18N : ℝ) := by
      have hnpp : nppMainHi 2 r1 = invD + invD ^ 2 + 2 * invD ^ 3 + 8 * invD ^ 4 := by
        unfold nppMainHi; dsimp [invD]; field_simp [hr1_pos.ne']
      rw [hnpp]; push_cast; simp only [add_div, mul_div_assoc]; linarith only [h1Hi, h2Hi, h3Hi, h4Hi]
    have hp2_eq : p2_1 = (invDHi + mulHiN invDHi invDHi + 2 * mulHiN (mulHiN invDHi invDHi) invDHi +
        8 * mulHiN (mulHiN invDHi invDHi) (mulHiN invDHi invDHi)) +
        (mulHiN (ceilDivN (9 * rN1 * S18N) (125 * fsiR)) eHalf1 + 2 * eM8_3_1) := rfl
    rw [hp2_eq, Nat.cast_add, add_div]; linarith only [hm_ge, herr_ge]
  refine ⟨hb1, hb2, ?_, ?_⟩
  · have hstep1 := rem_quad_analytic_part3 hr1R19 hr1R10k hr2R20 hr2R10k hr2_eq hh_lo hh_hi
    exact (hp1_1_le.trans hstep1).trans (mul_le_mul_of_nonneg_left g12 (Real.exp_pos _).le)
  · have hdiff2_ge : (nppMainLo 1 r2 - nppErr 1 r2) - (nppMainHi 2 r2 + nppErr 2 r2) - 2 / (10 : ℝ) ^ 10 ≤
        (p1_2 : ℝ) / (S18N : ℝ) - (p2_2 : ℝ) / (S18N : ℝ) := by linarith only [g12, g22]
    have hstep2 := rem_quad_analytic_part4 hfsi hfsi128 hr1R19 hr1R10k hr2R20 hr2R10k hr2_eq
    have hlhs_le : (p1_1 : ℝ) / (S18N : ℝ) - Real.exp (-(2 * h)) * ((p2_1 : ℝ) / (S18N : ℝ)) ≤
        (nppMainLo 1 r1 - nppErr 1 r1) - Real.exp (-(2 * h)) * (nppMainHi 2 r1 + nppErr 2 r1) := by
      have hmul := mul_le_mul_of_nonneg_left hp2_1_ge (Real.exp_pos (-(2 * h))).le
      linarith only [hp1_1_le, hmul]
    exact (hlhs_le.trans hstep2).trans (mul_le_mul_of_nonneg_left hdiff2_ge (Real.exp_pos _).le)

private lemma rem_lin_he38 : Real.exp (-38 : ℝ) ≤ 1 / (10 : ℝ) ^ 15 := by
  have hx := expNegHi18_sound 38 (den := 1) (by decide +kernel)
  have hv : expNegHi18 38 1 * 10 ^ 15 ≤ SW18 := by decide +kernel
  have hvR : (expNegHi18 38 1 : ℝ) * (10 : ℝ) ^ 15 ≤ (SW18 : ℝ) := by exact_mod_cast hv
  have h3 : (expNegHi18 38 1 : ℝ) / (SW18 : ℝ) ≤ 1 / (10 : ℝ) ^ 15 := by
    rw [div_le_div_iff₀ SW18_real_pos (by norm_num)]; linarith only [hvR]
  have hx' : Real.exp (-38 : ℝ) ≤ (expNegHi18 38 1 : ℝ) / (SW18 : ℝ) := by simpa using hx
  exact hx'.trans h3

private lemma rem_lin_hsq_dec {r : ℝ} (hr19 : 19 ≤ r) :
    r ^ 2 * Real.exp (-r / 2) ≤ 19 ^ 2 * (75 / 1000000 : ℝ) := by
  have hr0 : 0 < r := by linarith only [hr19]
  have ha : r / 19 ≤ Real.exp ((r - 19) / 4) := by linarith only [hr19, Real.add_one_le_exp ((r - 19) / 4)]
  have hb := pow_le_pow_left₀ (by positivity) ha 2
  rw [div_pow, ← Real.exp_nat_mul] at hb
  rw [div_le_iff₀ (by norm_num)] at hb
  have hsplit : Real.exp (-(19 / 2 : ℝ)) = Real.exp (-r / 2) * Real.exp ((2 : ℕ) * ((r - 19) / 4)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hmul : r ^ 2 * Real.exp (-r / 2) ≤ 19 ^ 2 * (Real.exp (-r / 2) * Real.exp ((2 : ℕ) * ((r - 19) / 4))) := by
    nlinarith only [hb, Real.exp_pos (-r / 2)]
  rw [← hsplit] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_left exp_neg_half_19_le (by norm_num))

private lemma rem_lin_analytic_step {r1 r2 h : ℝ} (hr1R19 : 19 ≤ r1) (hr1R10k : r1 ≤ 10000)
    (hr2R20 : 20 ≤ r2) (hr2R10k : r2 ≤ 10000) (hr2_eq : r2 = r1 + h)
    (hh_lo : (1 / 128 : ℝ) ≤ h) (hh_hi : h ≤ 1) :
    flExact r1 ≤ Real.exp (4 * h) * (flExact r2 - 2 / (10 : ℝ) ^ 7) := by
  have hr1_pos : 0 < r1 := by linarith only [hr1R19]
  have hr2_pos : 0 < r2 := by linarith only [hr2R20]
  have he38 := rem_lin_he38
  have hsq_dec : ∀ r : ℝ, 19 ≤ r → r ^ 2 * Real.exp (-r / 2) ≤ 19 ^ 2 * (75 / 1000000 : ℝ) :=
    fun _ h1 => rem_lin_hsq_dec h1
  have hfl2_sub_nn : 0 ≤ flExact r2 - 2 / (10 : ℝ) ^ 7 := by
    unfold flExact
    have hsq := hsq_dec r2 (by linarith only [hr2R20])
    have h1 : (r2 / 15) * Real.exp (-r2 / 2) ≤ (1 / 100 : ℝ) / r2 := by
      rw [le_div_iff₀ hr2_pos]
      have hrew : (r2 / 15) * Real.exp (-r2 / 2) * r2 = (1 / 15 : ℝ) * (r2 ^ 2 * Real.exp (-r2 / 2)) := by ring
      rw [hrew]; linarith only [hsq]
    have h2 : 8000000 * Real.exp (-(2 * r2)) ≤ (1 / 10000 : ℝ) / r2 := by
      have h := (Real.exp_le_exp.mpr (by linarith only [hr2R20] : -(2 * r2) ≤ -38)).trans he38
      rw [le_div_iff₀ hr2_pos]; nlinarith only [h, hr2_pos, hr2R10k]
    have h3 : 2 / (10 : ℝ) ^ 7 ≤ (1 / 100 : ℝ) / r2 := by rw [le_div_iff₀ hr2_pos]; linarith only [hr2R10k]
    have hnn : 0 ≤ 1 / (4 * r2 ^ 2) + 1 / (4 * r2 ^ 3) := by positivity
    have h12 : 1 / (2 * r2) = (1 / 2 : ℝ) / r2 := by ring
    have hsum : (1 / 2 : ℝ) / r2 - (1 / 100 : ℝ) / r2 - (1 / 10000 : ℝ) / r2 - (1 / 100 : ℝ) / r2 = (4799 / 10000 : ℝ) / r2 := by ring
    have hpos_r : (0 : ℝ) ≤ (4799 / 10000 : ℝ) / r2 := by positivity
    linarith only [h12, h1, h2, h3, hnn, hsum, hpos_r]
  have hstep_lin : flExact r1 ≤ (1 + 4 * h) * (flExact r2 - 2 / (10 : ℝ) ^ 7) := by
    unfold flExact
    have hm1 : (1 + 4 * h) * (1 / (2 * r2)) - 1 / (2 * r1) ≥ h / r1 := by
      rw [hr2_eq, ge_iff_le]
      have hden : r1 + h ≠ 0 := by linarith only [hr1_pos, hh_lo]
      have hid : (1 + 4 * h) * (1 / (2 * (r1 + h))) - 1 / (2 * r1) - h / r1 =
          h * (2 * r1 - 2 * h - 1) / (2 * r1 * (r1 + h)) := by
        field_simp [hr1_pos.ne', hden]; ring
      have hnn : 0 ≤ h * (2 * r1 - 2 * h - 1) / (2 * r1 * (r1 + h)) :=
        div_nonneg (mul_nonneg (by linarith only [hh_lo]) (by linarith only [hr1R19, hh_hi])) (by positivity)
      linarith only [hid, hnn]
    have hm2 : (1 + 4 * h) * (1 / (4 * r2 ^ 2)) - 1 / (4 * r1 ^ 2) ≥ 0 := by
      rw [hr2_eq, ge_iff_le, sub_nonneg, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hid : (1 + 4 * h) * (4 * r1 ^ 2) - 1 * (4 * (r1 + h) ^ 2) = 4 * h * (4 * r1 ^ 2 - 2 * r1 - h) := by ring
      have hpos : 0 ≤ 4 * h * (4 * r1 ^ 2 - 2 * r1 - h) :=
        mul_nonneg (by linarith only [hh_lo]) (by nlinarith only [hr1R19, hh_hi])
      linarith only [hid, hpos]
    have hm3 : (1 + 4 * h) * (1 / (4 * r2 ^ 3)) - 1 / (4 * r1 ^ 3) ≥ 0 := by
      rw [hr2_eq, ge_iff_le, sub_nonneg, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hid : (1 + 4 * h) * (4 * r1 ^ 3) - 1 * (4 * (r1 + h) ^ 3) =
          4 * h * (4 * r1 ^ 3 - 3 * r1 ^ 2 - 3 * r1 * h - h ^ 2) := by ring
      have hr2_ge : 361 ≤ r1 ^ 2 := by nlinarith only [hr1R19]
      have hinner : 0 ≤ 4 * r1 ^ 3 - 3 * r1 ^ 2 - 3 * r1 * h - h ^ 2 := by
        have hr3 : r1 ^ 3 = r1 * r1 ^ 2 := by ring
        nlinarith only [hr3, hr1R19, hr2_ge, hh_lo, hh_hi]
      have hpos : 0 ≤ 4 * h * (4 * r1 ^ 3 - 3 * r1 ^ 2 - 3 * r1 * h - h ^ 2) :=
        mul_nonneg (by linarith only [hh_lo]) hinner
      linarith only [hid, hpos]
    have herr_dec1 : (r2 / 15) * Real.exp (-r2 / 2) ≤ (r1 / 15) * Real.exp (-r1 / 2) := by
      have hdec := mul_exp_neg_le_of_ge (r := r2) (r0 := r1) (c := 1 / 2) (by norm_num) (by linarith only [hr1R19]) (by linarith only [hr2_eq, hh_lo])
      have he : r2 * Real.exp (-r2 / 2) ≤ r1 * Real.exp (-r1 / 2) := by
        rw [show -(1 / 2 * r2) = -r2 / 2 by ring, show -(1 / 2 * r1) = -r1 / 2 by ring] at hdec; exact hdec
      linarith only [he]
    have herr_dec2 : 8000000 * Real.exp (-(2 * r2)) ≤ 8000000 * Real.exp (-(2 * r1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hr2_eq, hh_lo])) (by norm_num)
    have h4err1 : 4 * h * ((r2 / 15) * Real.exp (-r2 / 2)) ≤ (4 / 100 : ℝ) * (h / r1) := by
      have hsq := hsq_dec r1 hr1R19
      have h1 : (r1 / 15) * Real.exp (-r1 / 2) ≤ (1 / 100 : ℝ) / r1 := by
        rw [le_div_iff₀ hr1_pos]
        have hrew : (r1 / 15) * Real.exp (-r1 / 2) * r1 = (1 / 15 : ℝ) * (r1 ^ 2 * Real.exp (-r1 / 2)) := by ring
        rw [hrew]; linarith only [hsq]
      have hmul := mul_le_mul_of_nonneg_left (herr_dec1.trans h1) (by positivity : 0 ≤ 4 * h)
      have hrew : 4 * h * ((1 / 100 : ℝ) / r1) = (4 / 100 : ℝ) * (h / r1) := by ring
      linarith only [hmul, hrew]
    have h4err2 : 4 * h * (8000000 * Real.exp (-(2 * r2))) ≤ (4 / 10000 : ℝ) * (h / r1) := by
      have h1 : 8000000 * Real.exp (-(2 * r2)) ≤ (1 / 10000 : ℝ) / r1 := by
        have h := (Real.exp_le_exp.mpr (by linarith only [hr2R20] : -(2 * r2) ≤ -38)).trans he38
        rw [le_div_iff₀ hr1_pos]; nlinarith only [h, hr1_pos, hr1R10k]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * h)
      have hrew : 4 * h * ((1 / 10000 : ℝ) / r1) = (4 / 10000 : ℝ) * (h / r1) := by ring
      linarith only [hmul, hrew]
    have h2e7 : (1 + 4 * h) * (2 / (10 : ℝ) ^ 7) ≤ (1 / 2 : ℝ) * (h / r1) := by
      have hhr : (1 / 128 : ℝ) / 10000 ≤ h / r1 := div_le_div₀ (by positivity) hh_lo hr1_pos hr1R10k
      have hh_term : 8 * h / (10 : ℝ) ^ 7 ≤ (8 / 1000 : ℝ) * (h / r1) := by
        have h1 : 1 / (10000 : ℝ) ≤ 1 / r1 := one_div_le_one_div_of_le hr1_pos hr1R10k
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (8 / 1000 : ℝ) * h by linarith only [hh_lo])
        have hL : (8 / 1000 : ℝ) * h * (1 / 10000) = 8 * h / (10 : ℝ) ^ 7 := by ring
        have hR : (8 / 1000 : ℝ) * h * (1 / r1) = (8 / 1000 : ℝ) * (h / r1) := by ring
        linarith only [hmul, hL, hR]
      have hexp : (1 + 4 * h) * (2 / (10 : ℝ) ^ 7) = 2 / (10 : ℝ) ^ 7 + 8 * h / (10 : ℝ) ^ 7 := by ring
      linarith only [hexp, hhr, hh_term]
    have hsplit_all : (1 + 4 * h) * (1 / (2 * r2) + 1 / (4 * r2 ^ 2) + 1 / (4 * r2 ^ 3) -
          (r2 / 15) * Real.exp (-r2 / 2) - 8000000 * Real.exp (-(2 * r2)) - 2 / (10 : ℝ) ^ 7) =
        (1 + 4 * h) * (1 / (2 * r2)) + (1 + 4 * h) * (1 / (4 * r2 ^ 2)) + (1 + 4 * h) * (1 / (4 * r2 ^ 3)) -
        (r2 / 15) * Real.exp (-r2 / 2) - 4 * h * ((r2 / 15) * Real.exp (-r2 / 2)) -
        8000000 * Real.exp (-(2 * r2)) - 4 * h * (8000000 * Real.exp (-(2 * r2))) -
        (1 + 4 * h) * (2 / (10 : ℝ) ^ 7) := by ring
    have hhr_pos : 0 ≤ h / r1 := by positivity
    linarith only [hsplit_all, hm1, hm2, hm3, herr_dec1, herr_dec2, h4err1, h4err2, h2e7, hhr_pos]
  have h1_4h : 1 + 4 * h ≤ Real.exp (4 * h) := by linarith only [Real.add_one_le_exp (4 * h)]
  exact hstep_lin.trans (mul_le_mul_of_nonneg_right h1_4h hfl2_sub_nn)

/-- Block-boundary monotonicity for `linear` mode across `r1 = 2 * bIdx - 1 / fsiR → r2 = 2 * bIdx`
    (`bIdx ≥ 10`, `bIdx ≤ 5000`, `0 < fsiR ≤ 128`). -/
theorem rem_lin_block_boundary_mono
    {fsiR bIdx : ℕ} (hfsi : 0 < fsiR) (hfsi128 : fsiR ≤ 128)
    (hb10 : 10 ≤ bIdx) (hb5k : bIdx ≤ 5000)
    {eHalf1 e2N1 eHalf2 e2N2 : ℕ}
    (heH1_lo : Real.exp (-(((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)) / 2) ≤ (eHalf1 : ℝ) / (S18N : ℝ))
    (he2N1_lo : Real.exp (-(2 * (((2 * bIdx * fsiR - 1 : ℕ) : ℝ) / (fsiR : ℝ)))) ≤ (e2N1 : ℝ) / (S18N : ℝ))
    (heH2 : (eHalf2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13)
    (he2N2 : (e2N2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * (((2 * bIdx * fsiR : ℕ) : ℝ) / (fsiR : ℝ)))) + 1 / (10 : ℝ) ^ 14) :
    let flNat (rNum eHalf e2N : ℕ) : ℕ :=
      let invRLo := (fsiR * S18N) / rNum
      let invR2Lo := mulLoN invRLo invRLo
      let invR3Lo := mulLoN invR2Lo invRLo
      let errL := mulHiN (ceilDivN (rNum * S18N) (15 * fsiR)) eHalf + 8000000 * e2N
      (invRLo / 2 + invR2Lo / 4 + invR3Lo / 4) - errL
    let h : ℝ := 1 / (fsiR : ℝ)
    (flNat (2 * bIdx * fsiR - 1) eHalf1 e2N1 : ℝ) / (S18N : ℝ) ≤
      Real.exp (4 * h) * ((flNat (2 * bIdx * fsiR) eHalf2 e2N2 : ℝ) / (S18N : ℝ)) := by
  intro flNat h
  set rN1 := 2 * bIdx * fsiR - 1
  set rN2 := 2 * bIdx * fsiR
  set r1 : ℝ := (rN1 : ℝ) / (fsiR : ℝ)
  set r2 : ℝ := (rN2 : ℝ) / (fsiR : ℝ)
  have hS := S18N_real_pos
  have hS_eq : (S18N : ℝ) = (10 : ℝ) ^ 18 := by unfold S18N; norm_num
  have hfsiR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsi
  have h20f : 20 * fsiR ≤ 2 * bIdx * fsiR := by nlinarith only [hb10, hfsi]
  have h10kf : 2 * bIdx * fsiR ≤ 10000 * fsiR := by nlinarith only [hb5k, hfsi]
  have hr1_ge19 : 19 * fsiR ≤ rN1 := by dsimp [rN1]; lia
  have hr1_le10k : rN1 ≤ 10000 * fsiR := by dsimp [rN1]; lia
  have hr2_ge20 : 20 * fsiR ≤ rN2 := by dsimp [rN2]; lia
  have hr2_le10k : rN2 ≤ 10000 * fsiR := by dsimp [rN2]; lia
  have hr1R19 : (19 : ℝ) ≤ r1 := by dsimp [r1]; rw [le_div_iff₀ hfsiR]; exact_mod_cast hr1_ge19
  have hr1R10k : r1 ≤ 10000 := by dsimp [r1]; rw [div_le_iff₀ hfsiR]; exact_mod_cast hr1_le10k
  have hr2R20 : (20 : ℝ) ≤ r2 := by dsimp [r2]; rw [le_div_iff₀ hfsiR]; exact_mod_cast hr2_ge20
  have hr2R10k : r2 ≤ 10000 := by dsimp [r2]; rw [div_le_iff₀ hfsiR]; exact_mod_cast hr2_le10k
  have hr2_eq : r2 = r1 + h := by
    dsimp [r1, r2, rN1, rN2, h]
    rw [Nat.cast_sub (show 1 ≤ 2 * bIdx * fsiR by nlinarith)]; push_cast; field_simp [hfsiR.ne']; ring
  have hh_lo : (1 / 128 : ℝ) ≤ h := by dsimp [h]; exact one_div_le_one_div_of_le hfsiR (by exact_mod_cast hfsi128)
  have hh_hi : h ≤ 1 := by dsimp [h]; exact div_le_one_of_le₀ (by exact_mod_cast hfsi) hfsiR.le
  have hr1_pos : 0 < r1 := by linarith
  have hr2_pos : 0 < r2 := by linarith
  -- Upper bound `flNat rN1 / S ≤ flExact r1` (since `flExact r1 > 0`!)
  have he38 := rem_lin_he38
  have hsq_dec : ∀ r : ℝ, 19 ≤ r → r ^ 2 * Real.exp (-r / 2) ≤ 19 ^ 2 * (75 / 1000000 : ℝ) :=
    fun _ h1 => rem_lin_hsq_dec h1
  have hfl_pos : ∀ r : ℝ, 19 ≤ r → r ≤ 10000 → 0 < flExact r := by
    intro r hr19 hr10k
    unfold flExact
    have hr0 : 0 < r := by linarith only [hr19]
    have h2 : 8000000 * Real.exp (-(2 * r)) ≤ 8 / (10 : ℝ) ^ 9 := by
      have := (Real.exp_le_exp.mpr (by linarith only [hr19] : -(2 * r) ≤ -38)).trans he38
      linarith only [this]
    have hsq := hsq_dec r hr19
    have h1' : (r / 15) * Real.exp (-r / 2) ≤ (1 / 100 : ℝ) / r := by
      rw [le_div_iff₀ hr0]
      have hrew : (r / 15) * Real.exp (-r / 2) * r = (1 / 15 : ℝ) * (r ^ 2 * Real.exp (-r / 2)) := by ring
      rw [hrew]; linarith only [hsq]
    have h2' : 8000000 * Real.exp (-(2 * r)) ≤ (1 / 10000 : ℝ) / r := by
      rw [le_div_iff₀ hr0]; nlinarith only [h2, hr0, hr10k]
    have hnn : 0 ≤ 1 / (4 * r ^ 2) + 1 / (4 * r ^ 3) := by positivity
    have h12 : 1 / (2 * r) = (1 / 2 : ℝ) / r := by ring
    have hsum : (1 / 2 : ℝ) / r - (1 / 100 : ℝ) / r - (1 / 10000 : ℝ) / r = (4899 / 10000 : ℝ) / r := by ring
    have hpos_r : (0 : ℝ) < (4899 / 10000 : ℝ) / r := by positivity
    linarith only [h12, h1', h2', hnn, hsum, hpos_r]
  have hfl1_le : (flNat rN1 eHalf1 e2N1 : ℝ) / (S18N : ℝ) ≤ flExact r1 := by
    have hrN1_pos : 0 < rN1 := by lia
    set invRLo := (fsiR * S18N) / rN1
    have h1Lo : (invRLo : ℝ) / (S18N : ℝ) ≤ 1 / r1 := by
      rw [div_le_iff₀ hS]
      have h := floorDivN_le (fsiR * S18N) hrN1_pos
      have heq : 1 / r1 * (S18N : ℝ) = ((fsiR * S18N : ℕ) : ℝ) / (rN1 : ℝ) := by
        dsimp [r1]; push_cast; field_simp [hfsiR.ne', (Nat.cast_pos.mpr hrN1_pos).ne']
      rw [heq]; exact h
    have h2Lo : (mulLoN invRLo invRLo : ℝ) / (S18N : ℝ) ≤ 1 / r1 ^ 2 := by
      rw [show 1 / r1 ^ 2 = (1 / r1) * (1 / r1) by ring]; exact mulLoN_sound h1Lo h1Lo
    have h3Lo : (mulLoN (mulLoN invRLo invRLo) invRLo : ℝ) / (S18N : ℝ) ≤ 1 / r1 ^ 3 := by
      rw [show 1 / r1 ^ 3 = (1 / r1 ^ 2) * (1 / r1) by ring]; exact mulLoN_sound h2Lo h1Lo
    have hm_le : ((invRLo / 2 + mulLoN invRLo invRLo / 4 + mulLoN (mulLoN invRLo invRLo) invRLo / 4 : ℕ) : ℝ) / (S18N : ℝ) ≤
        1 / (2 * r1) + 1 / (4 * r1 ^ 2) + 1 / (4 * r1 ^ 3) := by
      have ha : ((invRLo / 2 : ℕ) : ℝ) / (S18N : ℝ) ≤ 1 / (2 * r1) := by
        have h := div_le_div_of_nonneg_right (floorDivN_le invRLo (by decide : 0 < 2)) hS.le
        push_cast at h; rw [div_div, mul_comm (2 : ℝ), ← div_div] at h
        linarith only [h, h1Lo, show 1 / (2 * r1) = (1 / r1) / 2 by ring]
      have hb : ((mulLoN invRLo invRLo / 4 : ℕ) : ℝ) / (S18N : ℝ) ≤ 1 / (4 * r1 ^ 2) := by
        have h := div_le_div_of_nonneg_right (floorDivN_le (mulLoN invRLo invRLo) (by decide : 0 < 4)) hS.le
        push_cast at h; rw [div_div, mul_comm (4 : ℝ), ← div_div] at h
        linarith only [h, h2Lo, show 1 / (4 * r1 ^ 2) = (1 / r1 ^ 2) / 4 by ring]
      have hc : ((mulLoN (mulLoN invRLo invRLo) invRLo / 4 : ℕ) : ℝ) / (S18N : ℝ) ≤ 1 / (4 * r1 ^ 3) := by
        have h := div_le_div_of_nonneg_right (floorDivN_le (mulLoN (mulLoN invRLo invRLo) invRLo) (by decide : 0 < 4)) hS.le
        push_cast at h; rw [div_div, mul_comm (4 : ℝ), ← div_div] at h
        linarith only [h, h3Lo, show 1 / (4 * r1 ^ 3) = (1 / r1 ^ 3) / 4 by ring]
      push_cast; simp only [add_div]; linarith
    have hfac_ge : r1 / 15 ≤ (ceilDivN (rN1 * S18N) (15 * fsiR) : ℝ) / (S18N : ℝ) := by
      have hc := le_ceilDivN (rN1 * S18N) (show 0 < 15 * fsiR by lia)
      rw [le_div_iff₀ hS]; refine le_trans (le_of_eq ?_) hc
      dsimp [r1]; push_cast; field_simp [hfsiR.ne']
    have herr_ge : (r1 / 15) * Real.exp (-r1 / 2) + 8000000 * Real.exp (-(2 * r1)) ≤
        ((mulHiN (ceilDivN (rN1 * S18N) (15 * fsiR)) eHalf1 + 8000000 * e2N1 : ℕ) : ℝ) / (S18N : ℝ) := by
      have h1 := mulHiN_sound (by positivity) (Real.exp_pos _).le hfac_ge heH1_lo
      push_cast; rw [add_div, mul_div_assoc]; linarith
    dsimp [flNat]; unfold flExact
    set mL := invRLo / 2 + mulLoN invRLo invRLo / 4 + mulLoN (mulLoN invRLo invRLo) invRLo / 4
    set eN := mulHiN (ceilDivN (rN1 * S18N) (15 * fsiR)) eHalf1 + 8000000 * e2N1
    by_cases hle : eN ≤ mL
    · rw [Nat.cast_sub hle, sub_div]; linarith
    · rw [Nat.sub_eq_zero_of_le (by lia), Nat.cast_zero, zero_div]
      exact (hfl_pos r1 hr1R19 hr1R10k).le
  -- Lower bound `flExact r2 - 2e-7 ≤ flNat rN2 / S` (`8e6 * 1e-14 = 8e-8`!)
  have hfl2_ge : flExact r2 - 2 / (10 : ℝ) ^ 7 ≤ (flNat rN2 eHalf2 e2N2 : ℝ) / (S18N : ℝ) := by
    have hrN2_pos : 0 < rN2 := by lia
    set invRLo := (fsiR * S18N) / rN2
    have hinv_le : 1 / r2 ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hr2R20
    have h1Lo_le : (invRLo : ℝ) / (S18N : ℝ) ≤ 1 / r2 := by
      rw [div_le_iff₀ hS]
      have h := floorDivN_le (fsiR * S18N) hrN2_pos
      have heq : 1 / r2 * (S18N : ℝ) = ((fsiR * S18N : ℕ) : ℝ) / (rN2 : ℝ) := by
        dsimp [r2]; push_cast; field_simp [hfsiR.ne', (Nat.cast_pos.mpr hrN2_pos).ne']
      rw [heq]; exact h
    have h1Lo_ge : 1 / r2 - 1 / (S18N : ℝ) ≤ (invRLo : ℝ) / (S18N : ℝ) := by
      have hmod := Nat.div_add_mod (fsiR * S18N) rN2
      have hlt := Nat.mod_lt (fsiR * S18N) hrN2_pos
      have hR : (rN2 : ℝ) * (invRLo : ℝ) + (((fsiR * S18N) % rN2 : ℕ) : ℝ) = (fsiR : ℝ) * (S18N : ℝ) := by exact_mod_cast hmod
      have hltR : (((fsiR * S18N) % rN2 : ℕ) : ℝ) < (rN2 : ℝ) := by exact_mod_cast hlt
      have heq : 1 / r2 = (fsiR : ℝ) / (rN2 : ℝ) := by
        dsimp [r2]; field_simp [hfsiR.ne', (Nat.cast_pos.mpr hrN2_pos).ne']
      rw [heq, sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (Nat.cast_pos.mpr hrN2_pos) hS]
      linarith only [hR, hltR]
    have hmulLo_ge : ∀ a b : ℕ, ((a : ℝ) / (S18N : ℝ)) * ((b : ℝ) / (S18N : ℝ)) - 1 / (S18N : ℝ) ≤
        (mulLoN a b : ℝ) / (S18N : ℝ) := by
      intro a b; unfold mulLoN
      have hmod := Nat.div_add_mod (a * b) S18N
      have hlt := Nat.mod_lt (a * b) S18N_pos
      have hR : (S18N : ℝ) * (((a * b) / S18N : ℕ) : ℝ) + (((a * b) % S18N : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := by exact_mod_cast hmod
      have hltR : (((a * b) % S18N : ℕ) : ℝ) < (S18N : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_mul_div_comm, div_le_iff₀ (mul_pos hS hS)]
      have hmul : (((a * b) / S18N : ℕ) : ℝ) / (S18N : ℝ) * ((S18N : ℝ) * (S18N : ℝ)) = (((a * b) / S18N : ℕ) : ℝ) * (S18N : ℝ) := by
        field_simp [hS.ne']
      have hmul1 : (1 / (S18N : ℝ)) * ((S18N : ℝ) * (S18N : ℝ)) = (S18N : ℝ) := by field_simp [hS.ne']
      rw [add_mul, hmul, hmul1]; linarith
    have hinv_ge : 1 / (10000 : ℝ) ≤ 1 / r2 := one_div_le_one_div_of_le hr2_pos hr2R10k
    have h1Lo_sub_nn : 0 ≤ 1 / r2 - 1 / (S18N : ℝ) := by rw [hS_eq]; linarith only [hinv_ge]
    have h2S_eq : 2 / (S18N : ℝ) = 2 * (1 / (S18N : ℝ)) := by ring
    have hposS : (0 : ℝ) < 1 / (S18N : ℝ) := by positivity
    have h2Lo_ge : 1 / r2 ^ 2 - 2 / (S18N : ℝ) ≤ (mulLoN invRLo invRLo : ℝ) / (S18N : ℝ) := by
      have h1 := hmulLo_ge invRLo invRLo
      have hnn : 0 ≤ (invRLo : ℝ) / (S18N : ℝ) := by positivity
      have hmul := mul_le_mul h1Lo_ge h1Lo_ge h1Lo_sub_nn hnn
      have hexp : (1 / r2 - 1 / (S18N : ℝ)) * (1 / r2 - 1 / (S18N : ℝ)) =
          1 / r2 ^ 2 - 2 * ((1 / (S18N : ℝ)) * (1 / r2)) + (1 / (S18N : ℝ)) ^ 2 := by ring
      have h1S : (1 / (S18N : ℝ)) * (1 / r2) ≤ (1 / 20 : ℝ) * (1 / (S18N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hinv_le hposS.le
        linarith only [this]
      linarith only [h1, hmul, hexp, h1S, h2S_eq, hposS, sq_nonneg (1 / (S18N : ℝ))]
    have h3Lo_ge : 1 / r2 ^ 3 - 2 / (S18N : ℝ) ≤ (mulLoN (mulLoN invRLo invRLo) invRLo : ℝ) / (S18N : ℝ) := by
      have h1 := hmulLo_ge (mulLoN invRLo invRLo) invRLo
      have hnn1 : 0 ≤ (mulLoN invRLo invRLo : ℝ) / (S18N : ℝ) := by positivity
      have hinv2_le : 1 / r2 ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hinv_le 2; simpa [div_pow] using this
      have hmul := mul_le_mul h2Lo_ge h1Lo_ge h1Lo_sub_nn hnn1
      have hexp : (1 / r2 ^ 2 - 2 / (S18N : ℝ)) * (1 / r2 - 1 / (S18N : ℝ)) =
          1 / r2 ^ 3 - (1 / r2 ^ 2 * (1 / (S18N : ℝ))) - 2 * ((1 / (S18N : ℝ)) * (1 / r2)) + 2 * (1 / (S18N : ℝ)) ^ 2 := by ring
      have h1S : 1 / r2 ^ 2 * (1 / (S18N : ℝ)) ≤ (1 / 400 : ℝ) * (1 / (S18N : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hinv2_le hposS.le
        linarith only [this]
      have h2S : (1 / (S18N : ℝ)) * (1 / r2) ≤ (1 / 20 : ℝ) * (1 / (S18N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hinv_le hposS.le
        linarith only [this]
      linarith only [h1, hmul, hexp, h1S, h2S, h2S_eq, hposS, sq_nonneg (1 / (S18N : ℝ))]
    have hdiv_ge : ∀ (a d : ℕ), 0 < d → ((a : ℝ) / (d : ℝ) - 1) ≤ ((a / d : ℕ) : ℝ) := by
      intro a d hd
      have hmod := Nat.div_add_mod a d
      have hlt := Nat.mod_lt a hd
      have hR : (d : ℝ) * ((a / d : ℕ) : ℝ) + ((a % d : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast hmod
      have hltR : ((a % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hd)]; nlinarith
    have hm_ge : 1 / (2 * r2) + 1 / (4 * r2 ^ 2) + 1 / (4 * r2 ^ 3) - 10 / (S18N : ℝ) ≤
        ((invRLo / 2 + mulLoN invRLo invRLo / 4 + mulLoN (mulLoN invRLo invRLo) invRLo / 4 : ℕ) : ℝ) / (S18N : ℝ) := by
      have ha := div_le_div_of_nonneg_right (hdiv_ge invRLo 2 (by decide)) hS.le
      have hb := div_le_div_of_nonneg_right (hdiv_ge (mulLoN invRLo invRLo) 4 (by decide)) hS.le
      have hc := div_le_div_of_nonneg_right (hdiv_ge (mulLoN (mulLoN invRLo invRLo) invRLo) 4 (by decide)) hS.le
      push_cast at ha hb hc
      rw [sub_div] at ha hb hc
      have h2d : ∀ x : ℝ, x / 2 / (S18N : ℝ) = (x / (S18N : ℝ)) / 2 := fun x => by ring
      have h4d : ∀ x : ℝ, x / 4 / (S18N : ℝ) = (x / (S18N : ℝ)) / 4 := fun x => by ring
      rw [h2d] at ha; rw [h4d] at hb hc
      have h12 : 1 / (2 * r2) = (1 / r2) / 2 := by ring
      have h14 : 1 / (4 * r2 ^ 2) = (1 / r2 ^ 2) / 4 := by ring
      have h143 : 1 / (4 * r2 ^ 3) = (1 / r2 ^ 3) / 4 := by ring
      have hrhs : ((invRLo / 2 + mulLoN invRLo invRLo / 4 + mulLoN (mulLoN invRLo invRLo) invRLo / 4 : ℕ) : ℝ) / (S18N : ℝ) =
          ((invRLo / 2 : ℕ) : ℝ) / (S18N : ℝ) + ((mulLoN invRLo invRLo / 4 : ℕ) : ℝ) / (S18N : ℝ) +
          ((mulLoN (mulLoN invRLo invRLo) invRLo / 4 : ℕ) : ℝ) / (S18N : ℝ) := by
        push_cast; rw [add_div, add_div]
      rw [hrhs, h12, h14, h143]
      have h10S_eq : 10 / (S18N : ℝ) = 10 * (1 / (S18N : ℝ)) := by ring
      linarith only [ha, hb, hc, h1Lo_ge, h2Lo_ge, h3Lo_ge, h2S_eq, h10S_eq, hposS]
    have hfac_le : (ceilDivN (rN2 * S18N) (15 * fsiR) : ℝ) / (S18N : ℝ) ≤ r2 / 15 + 1 / (S18N : ℝ) := by
      have hden_pos : 0 < 15 * fsiR := by lia
      have h := floorDivN_le (rN2 * S18N + 15 * fsiR - 1) hden_pos
      have h1 : ((rN2 * S18N + 15 * fsiR - 1 : ℕ) : ℝ) ≤ (rN2 : ℝ) * (S18N : ℝ) + ((15 * fsiR : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (rN2 * S18N + 15 * fsiR) 1
      have h2 := div_le_div_of_nonneg_right (h.trans (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _))) hS.le
      refine h2.trans (le_of_eq ?_); dsimp [r2]; push_cast; field_simp [hS.ne', hfsiR.ne']
    have hmulHi_le : ∀ a b : ℕ, (mulHiN a b : ℝ) / (S18N : ℝ) ≤
        ((a : ℝ) / (S18N : ℝ)) * ((b : ℝ) / (S18N : ℝ)) + 1 / (S18N : ℝ) := by
      intro a b; unfold mulHiN
      have h := floorDivN_le (a * b + S18N - 1) S18N_pos
      have h1 : ((a * b + S18N - 1 : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) + (S18N : ℝ) := by exact_mod_cast Nat.sub_le (a * b + S18N) 1
      have h2 := div_le_div_of_nonneg_right (h.trans (div_le_div_of_nonneg_right h1 hS.le)) hS.le
      refine h2.trans (le_of_eq ?_); field_simp [hS.ne']
    have herr_le : ((mulHiN (ceilDivN (rN2 * S18N) (15 * fsiR)) eHalf2 + 8000000 * e2N2 : ℕ) : ℝ) / (S18N : ℝ) ≤
        (r2 / 15) * Real.exp (-r2 / 2) + 8000000 * Real.exp (-(2 * r2)) + 1 / (10 : ℝ) ^ 7 := by
      have hm := hmulHi_le (ceilDivN (rN2 * S18N) (15 * fsiR)) eHalf2
      have heH2' : (eHalf2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-r2 / 2) + 1 / (10 : ℝ) ^ 13 := heH2
      have hprod := mul_le_mul hfac_le heH2' (by positivity) (by positivity)
      have he_le1 : Real.exp (-r2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hr2_pos])
      have h8e6 : 8000000 * ((e2N2 : ℝ) / (S18N : ℝ)) ≤ 8000000 * Real.exp (-(2 * r2)) + 8000000 / (10 : ℝ) ^ 14 := by
        have h : (e2N2 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * r2)) + 1 / (10 : ℝ) ^ 14 := he2N2
        linarith only [h]
      have hlhs : ((mulHiN (ceilDivN (rN2 * S18N) (15 * fsiR)) eHalf2 + 8000000 * e2N2 : ℕ) : ℝ) / (S18N : ℝ) =
          (mulHiN (ceilDivN (rN2 * S18N) (15 * fsiR)) eHalf2 : ℝ) / (S18N : ℝ) + 8000000 * ((e2N2 : ℝ) / (S18N : ℝ)) := by
        push_cast; rw [add_div, mul_div_assoc]
      have hexp_p : (r2 / 15 + 1 / (10 : ℝ) ^ 18) * (Real.exp (-r2 / 2) + 1 / (10 : ℝ) ^ 13) =
          (r2 / 15) * Real.exp (-r2 / 2) + (r2 / 15) * (1 / (10 : ℝ) ^ 13) +
          (1 / (10 : ℝ) ^ 18) * Real.exp (-r2 / 2) + (1 / (10 : ℝ) ^ 18) * (1 / (10 : ℝ) ^ 13) := by ring
      have hm' : (mulHiN (ceilDivN (rN2 * S18N) (15 * fsiR)) eHalf2 : ℝ) / (S18N : ℝ) ≤
          (r2 / 15 + 1 / (10 : ℝ) ^ 18) * (Real.exp (-r2 / 2) + 1 / (10 : ℝ) ^ 13) + 1 / (10 : ℝ) ^ 18 := by
        have h := hm.trans (add_le_add hprod le_rfl)
        rwa [← hS_eq]
      rw [hlhs]
      linarith only [hm', hexp_p, he_le1, h8e6, hr2R10k]
    dsimp [flNat]; unfold flExact
    set mL := invRLo / 2 + mulLoN invRLo invRLo / 4 + mulLoN (mulLoN invRLo invRLo) invRLo / 4
    set eN := mulHiN (ceilDivN (rN2 * S18N) (15 * fsiR)) eHalf2 + 8000000 * e2N2
    have hsub_ge : ((mL : ℝ) - (eN : ℝ)) / (S18N : ℝ) ≤ ((mL - eN : ℕ) : ℝ) / (S18N : ℝ) := by
      by_cases hle : eN ≤ mL
      · rw [Nat.cast_sub hle]
      · rw [Nat.sub_eq_zero_of_le (by lia), Nat.cast_zero, zero_div]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast (show mL ≤ eN by lia))) hS.le
    rw [sub_div] at hsub_ge
    have h10S : 10 / (S18N : ℝ) ≤ 1 / (10 : ℝ) ^ 7 := by rw [hS_eq]; norm_num
    linarith only [hsub_ge, hm_ge, herr_le, h10S]
  have hstep := rem_lin_analytic_step hr1R19 hr1R10k hr2R20 hr2R10k hr2_eq hh_lo hh_hi
  exact (hfl1_le.trans hstep).trans (mul_le_mul_of_nonneg_left hfl2_ge (Real.exp_pos _).le)

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
