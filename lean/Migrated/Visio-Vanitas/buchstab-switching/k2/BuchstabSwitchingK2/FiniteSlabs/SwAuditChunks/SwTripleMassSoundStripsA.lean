import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundMoments
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundHarmonics
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompCover
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Strips, Repeats, `.double` Extra Mass & Pair-to-Centre Decomposition (`SwTripleMassSoundStrips`)

Proves:
1. Kernel & integer arithmetic helpers (`swKernelMaj_quad_le_*`, `swKernelMaj_linear_le_*`,
   `tm_expNegHi22_sound`, `tm_exp2_22_sound`, `tm_removal22_sound`, `tm_le18ScaleHi_sound`).
2. Unified single-prime moment bound `innerPrimeSum_le_moment22` (shared by both `.double`
   middle-ramp extra mass and `strips22`).
3. `dblMiddleRampMass18_sound` & `dblMiddleRampMass18_extra_le` (discharging
   `GroupSmoothedMassHyp.dbl_extra_le`).
4. `repeats22_sound` (bounding all repeated-prime diagonals `q = r`, `q = s`, `r = s`
   across both `oneMed` and `zeroMed` with 6x margin).
5. Exact pair-to-sharp-centre + strips + repeats decomposition (`famCorePrincMass_group_le`)
   and `groupSmoothedMass18WithF1_sound`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

noncomputable section

/-! ## Section 1: Integer / Exponential / Harmonics / Kernel Helpers -/

lemma tm_SW22_pos : (0 : ℝ) < (SW22 : ℝ) := by unfold SW22; norm_num
lemma tm_SCALE_pos : (0 : ℝ) < (SCALE : ℝ) := by unfold SCALE; norm_num

lemma bleInt_iff {a b : ℤ} : bleInt a b = true ↔ a ≤ b := by
  unfold bleInt; cases a <;> cases b <;> simp <;> lia

theorem tm_div_le_ceilDiv (x : ℤ) {d : ℤ} (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) ≤ (ceilDiv x d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have hZ : x ≤ ceilDiv x d * d := by
    unfold ceilDiv
    cases d with
    | negSucc _ => lia
    | ofNat dd =>
      cases dd with
      | zero => lia
      | succ dd' =>
        cases x with
        | ofNat nn =>
          dsimp only
          have hmod := Nat.div_add_mod (nn + dd') (dd' + 1)
          have hlt := Nat.mod_lt (nn + dd') (Nat.succ_pos dd')
          have hmul : nn ≤ (nn + dd') / (dd' + 1) * (dd' + 1) := by lia
          have hcast : ((nn : ℕ) : ℤ) ≤ (((nn + dd') / (dd' + 1) * (dd' + 1) : ℕ) : ℤ) :=
            Int.ofNat_le.mpr hmul
          simpa only [Int.ofNat_eq_natCast, Nat.cast_mul] using hcast
        | negSucc nn =>
          dsimp only
          have hmul : (nn + 1) / (dd' + 1) * (dd' + 1) ≤ nn + 1 :=
            Nat.div_mul_le_self (nn + 1) (dd' + 1)
          have h1 : -Int.negSucc nn / Int.ofNat (dd' + 1) = Int.ofNat ((nn + 1) / (dd' + 1)) := rfl
          rw [h1]
          have hcast : (((nn + 1) / (dd' + 1) * (dd' + 1) : ℕ) : ℤ) ≤ ((nn + 1 : ℕ) : ℤ) :=
            Int.ofNat_le.mpr hmul
          have hneg : Int.negSucc nn = -((nn + 1 : ℕ) : ℤ) := rfl
          rw [hneg]
          simp only [Int.ofNat_eq_natCast, Nat.cast_mul, neg_mul] at hcast ⊢
          linarith
  exact_mod_cast hZ

theorem tm_mulHi18_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : x ≤ (a : ℝ) / (SW18 : ℝ)) (hb : y ≤ (b : ℝ) / (SW18 : ℝ)) :
    x * y ≤ (mulHi18 a b : ℝ) / (SW18 : ℝ) := by
  have hS := SW18_real_pos
  have ha0 : 0 ≤ (a : ℝ) / (SW18 : ℝ) := hx0.trans ha
  have hmul : x * y ≤ ((a : ℝ) / (SW18 : ℝ)) * ((b : ℝ) / (SW18 : ℝ)) := mul_le_mul ha hb hy0 ha0
  refine hmul.trans ?_
  unfold mulHi18
  have hc := tm_div_le_ceilDiv (a * b) (by norm_num [SW18] : (0 : ℤ) < SW18)
  have h1 := div_le_div_of_nonneg_right hc hS.le
  push_cast at h1
  refine le_trans (le_of_eq ?_) h1
  ring

theorem tm_le18ScaleHi_sound {v tgt : ℤ} (h : SwSci18.le18ScaleHi v tgt = true) :
    (v : ℝ) / (SW18 : ℝ) ≤ (tgt : ℝ) / (SCALE : ℝ) := by
  unfold SwSci18.le18ScaleHi at h
  have hle : ceilDiv v SW18_TO_10 ≤ tgt := bleInt_iff.mp h
  have h1 := tm_div_le_ceilDiv v (by norm_num [SW18_TO_10] : (0 : ℤ) < SW18_TO_10)
  have h2 : (ceilDiv v SW18_TO_10 : ℝ) ≤ (tgt : ℝ) := by exact_mod_cast hle
  have h3 := div_le_div_of_nonneg_right (h1.trans h2) tm_SCALE_pos.le
  have hSW : (SW18 : ℝ) = (SW18_TO_10 : ℝ) * (SCALE : ℝ) := by norm_num [SW18, SW18_TO_10, SCALE]
  rw [hSW, ← div_div]; exact h3

theorem tm_expNegHi22_sound {num den : ℕ} (hden : 0 < den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (expNegHi22 num den : ℝ) / (SW22 : ℝ) := by
  have hS := tm_SW22_pos
  have hsw := swExpPosLo20_sound num hden
  unfold expNegHi22
  dsimp only
  set mLo := (swExpPosLo20 num den).1
  set eLo := (swExpPosLo20 num den).2
  have hexp_le1 : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  by_cases hm0 : bleInt mLo 0 = true
  · simp only [hm0, ↓reduceIte, div_self hS.ne']; exact hexp_le1
  · have hm_pos : 0 < mLo := by
      by_contra hle; push Not at hle; exact hm0 (bleInt_iff.mpr hle)
    simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    have hmR : (0 : ℝ) < (mLo : ℝ) := by exact_mod_cast hm_pos
    by_cases he0 : bleInt eLo 0 = true
    · simp only [he0, ↓reduceIte]
      have he_le : eLo ≤ 0 := bleInt_iff.mp he0
      set p := (-eLo).toNat
      have hp_eq : (p : ℤ) = -eLo := Int.toNat_of_nonneg (by lia)
      by_cases h80 : Nat.ble 80 p = true
      · simp only [h80, ↓reduceIte, div_self hS.ne']; exact hexp_le1
      · simp only [h80, Bool.false_eq_true, ↓reduceIte]
        have hp80 : p < 80 := by by_contra h; push Not at h; exact h80 (Nat.ble_eq.mpr h)
        have hpow : (swPow10Int p : ℝ) = (10 : ℝ) ^ p := by
          exact_mod_cast swPow10Int_eq (by lia : p < 2 ^ 64)
        have he_cast : (10 : ℝ) ^ eLo = ((10 : ℝ) ^ p)⁻¹ := by
          rw [show eLo = -((p : ℕ) : ℤ) by lia, zpow_neg, zpow_natCast]
        have hinv : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (10 : ℝ) ^ p / (mLo : ℝ) := by
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hmR]
          have h1 := hsw.2
          rw [he_cast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
          linarith only [h1]
        have hc := tm_div_le_ceilDiv (SW22 * swPow10Int p) hm_pos
        have hc' := div_le_div_of_nonneg_right hc hS.le
        push_cast at hc'; rw [hpow] at hc'
        have hrew : (SW22 : ℝ) * (10 : ℝ) ^ p / (mLo : ℝ) / (SW22 : ℝ) = (10 : ℝ) ^ p / (mLo : ℝ) := by
          field_simp [hS.ne', hmR.ne']
        rw [hrew] at hc'; exact hinv.trans hc'
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have he_pos : 0 < eLo := by
        by_contra hle; push Not at hle; exact he0 (bleInt_iff.mpr hle)
      set p := eLo.toNat
      have hp_eq : (p : ℤ) = eLo := Int.toNat_of_nonneg he_pos.le
      have he_cast : (10 : ℝ) ^ eLo = (10 : ℝ) ^ p := by rw [← hp_eq, zpow_natCast]
      have hinv : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ 1 / ((mLo : ℝ) * (10 : ℝ) ^ p) := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have h1 := hsw.2; rw [he_cast] at h1; linarith only [h1]
      by_cases h44 : Nat.ble 44 p = true
      · simp only [h44, ↓reduceIte]
        have hp44 : 44 ≤ p := Nat.ble_eq.mp h44
        have hm1 : (1 : ℝ) ≤ (mLo : ℝ) := by exact_mod_cast hm_pos
        have h10 : (SW22 : ℝ) ≤ (10 : ℝ) ^ p := by
          rw [show (SW22 : ℝ) = (10 : ℝ) ^ (22 : ℕ) by unfold SW22; norm_num]
          exact pow_le_pow_right₀ (by norm_num) (by lia)
        have hmul : (SW22 : ℝ) ≤ (mLo : ℝ) * (10 : ℝ) ^ p := by nlinarith only [hm1, h10, hS]
        exact hinv.trans (by push_cast; rw [div_le_div_iff₀ (by positivity) hS]; linarith only [hmul])
      · simp only [h44, Bool.false_eq_true, ↓reduceIte]
        have hp44 : p < 44 := by by_contra h; push Not at h; exact h44 (Nat.ble_eq.mpr h)
        have hpow : (swPow10Int p : ℝ) = (10 : ℝ) ^ p := by
          exact_mod_cast swPow10Int_eq (by lia : p < 2 ^ 64)
        have hden_pos : (0 : ℤ) < mLo * swPow10Int p := by
          have : (0 : ℤ) < swPow10Int p := by rw [swPow10Int_eq (by lia : p < 2 ^ 64)]; positivity
          exact mul_pos hm_pos this
        have hc := tm_div_le_ceilDiv SW22 hden_pos
        have hc' := div_le_div_of_nonneg_right hc hS.le
        push_cast at hc'; rw [hpow] at hc'
        have hrew : (SW22 : ℝ) / ((mLo : ℝ) * (10 : ℝ) ^ p) / (SW22 : ℝ) = 1 / ((mLo : ℝ) * (10 : ℝ) ^ p) := by
          field_simp [hS.ne', hmR.ne']
        rw [hrew] at hc'; exact hinv.trans hc'

private lemma swExpHalvings_ge8 : ∀ (f num den k0 : ℕ),
    0 < den → 8 * den ≤ num → num ≤ 10000 * den →
    den * 2 ^ k0 < 16 * num → 20 ≤ k0 + f →
    let k := swExpHalvings f num (den * 2 ^ k0) k0
    7 ≤ k ∧ 16 * num ≤ den * 2 ^ k ∧ den * 2 ^ k < 32 * num := by
  intro f
  induction f with
  | zero =>
    intro num den k0 hden _ hmax hlt hge
    exfalso
    have hk20 : 20 ≤ k0 := by lia
    have h20 : (2 : ℕ) ^ 20 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) hk20
    have hmul : den * 2 ^ 20 ≤ den * 2 ^ k0 := Nat.mul_le_mul_left den h20
    have hbig : 16 * num ≤ den * 2 ^ 20 := by
      have : 16 * 10000 ≤ (2 : ℕ) ^ 20 := by decide
      nlinarith only [hmax, this]
    lia
  | succ f' ih =>
    intro num den k0 hden h8 hmax hlt hge
    unfold swExpHalvings
    have hble_f : Nat.ble (16 * num) (den * 2 ^ k0) = false := by
      cases h1 : Nat.ble (16 * num) (den * 2 ^ k0)
      · rfl
      · exfalso; have := Nat.ble_eq.mp h1; lia
    simp only [hble_f, Bool.false_eq_true, ↓reduceIte]
    have h2eq : 2 * (den * 2 ^ k0) = den * 2 ^ (k0 + 1) := by rw [pow_succ]; ring
    rw [h2eq]
    by_cases hstop : 16 * num ≤ den * 2 ^ (k0 + 1)
    · have hval : swExpHalvings f' num (den * 2 ^ (k0 + 1)) (k0 + 1) = k0 + 1 := by
        cases f' with
        | zero => rfl
        | succ f'' =>
          unfold swExpHalvings
          simp only [Nat.ble_eq.mpr hstop, ↓reduceIte]
      rw [hval]
      have h7 : 7 ≤ k0 + 1 := by
        by_contra hlt7; push Not at hlt7
        have h6 : k0 + 1 ≤ 6 := by lia
        have hpow : 2 ^ (k0 + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) h6
        have h128 : 128 * den ≤ 16 * num := by lia
        have h64 : den * 2 ^ (k0 + 1) ≤ 64 * den := by
          have : 2 ^ 6 = 64 := by decide
          nlinarith only [hpow, this]
        lia
      exact ⟨h7, hstop, by rw [pow_succ]; lia⟩
    · exact ih num den (k0 + 1) hden h8 hmax (by lia) (by lia)

private lemma swExpTaylorLo_ge_acc : ∀ (f j num den2k term acc : ℕ),
    acc ≤ swExpTaylorLo f j num den2k term acc
  | 0, _, _, _, _, _ => le_rfl
  | f' + 1, j, num, den2k, _, _ =>
    le_trans (Nat.le_add_right _ _) (swExpTaylorLo_ge_acc f' (j + 1) num den2k _ _)

private lemma swExpTaylorLo_le_add_two : ∀ (f j num den2k term acc : ℕ),
    1 ≤ j → 16 * num ≤ den2k →
    swExpTaylorLo f j num den2k term acc ≤ acc + 2 * term
  | 0, _, _, _, _, _, _, _ => by simp [swExpTaylorLo]
  | f' + 1, j, num, den2k, term, acc, hj, hle => by
    unfold swExpTaylorLo
    set nextTerm := (term * num) / (den2k * j)
    have hnext_le : 16 * nextTerm ≤ term := by
      by_cases hd0 : den2k * j = 0
      · dsimp [nextTerm]; rw [hd0, Nat.div_zero]; lia
      · have h1 : nextTerm * (den2k * j) ≤ term * num := Nat.div_mul_le_self _ _
        have h2 : 16 * (term * num) ≤ term * (den2k * j) := by
          have hdj : den2k ≤ den2k * j := Nat.le_mul_of_pos_right den2k hj
          have ha : 16 * (term * num) = term * (16 * num) := by ring
          rw [ha]; exact Nat.mul_le_mul_left term (hle.trans hdj)
        have h3 : (16 * nextTerm) * (den2k * j) ≤ term * (den2k * j) := by
          have : (16 * nextTerm) * (den2k * j) = 16 * (nextTerm * (den2k * j)) := by ring
          rw [this]; exact (Nat.mul_le_mul_left 16 h1).trans h2
        exact Nat.le_of_mul_le_mul_right h3 (Nat.pos_of_ne_zero hd0)
    have hih := swExpTaylorLo_le_add_two f' (j + 1) num den2k nextTerm (acc + nextTerm) (by lia) hle
    lia

private lemma swDownFloor_bounds : ∀ (f : ℕ) (m e : ℤ),
    (SW_PREC : ℤ) ≤ m → m < SW_NORM_HI * (10 : ℤ) ^ f →
    let p := swDownFloor f m e
    (SW_PREC : ℤ) ≤ p.1 ∧ p.1 < SW_NORM_HI ∧
    (m : ℝ) * (10 : ℝ) ^ e * (1 - 1 / (10 : ℝ) ^ 20) ^ f ≤ (p.1 : ℝ) * (10 : ℝ) ^ p.2 := by
  intro f
  induction f with
  | zero =>
    intro m e hm1 hm2
    simp only [swDownFloor, pow_zero, mul_one] at hm2 ⊢
    exact ⟨hm1, hm2, le_rfl⟩
  | succ f' ih =>
    intro m e hm1 hm2
    unfold swDownFloor
    by_cases hge : bleInt SW_NORM_HI m = true
    · simp only [hge, ↓reduceIte]
      have hm_ge : SW_NORM_HI ≤ m := bleInt_iff.mp hge
      have hdiv_ge : (SW_PREC : ℤ) ≤ m / 10 := by
        unfold SW_NORM_HI at hm_ge; unfold SW_PREC; lia
      have hdiv_lt : m / 10 < SW_NORM_HI * (10 : ℤ) ^ f' := by
        have h1 : (m / 10) * 10 ≤ m := by
          have := Int.mul_ediv_add_emod m 10
          have hmod := Int.emod_nonneg m (by decide : (10 : ℤ) ≠ 0)
          lia
        rw [pow_succ] at hm2; lia
      have hih := ih (m / 10) (e + 1) hdiv_ge hdiv_lt
      refine ⟨hih.1, hih.2.1, ?_⟩
      have hstep : (m : ℝ) * (10 : ℝ) ^ e * (1 - 1 / (10 : ℝ) ^ 20) ≤
          ((m / 10 : ℤ) : ℝ) * (10 : ℝ) ^ (e + 1) := by
        have hrem : m - 9 ≤ (m / 10) * 10 := by
          have := Int.mul_ediv_add_emod m 10
          have hmod := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 10)
          lia
        have hremR : (m : ℝ) - 9 ≤ ((m / 10 : ℤ) : ℝ) * 10 := by exact_mod_cast hrem
        have hm100 : (9 : ℝ) ≤ (m : ℝ) / (10 : ℝ) ^ 20 := by
          have hmR : (10 ^ 23 : ℝ) ≤ (m : ℝ) := by
            have : (10 ^ 23 : ℤ) ≤ m := by unfold SW_NORM_HI at hm_ge; exact hm_ge
            exact_mod_cast this
          linarith
        have hlin : (m : ℝ) * (1 - 1 / (10 : ℝ) ^ 20) ≤ ((m / 10 : ℤ) : ℝ) * 10 := by linarith
        rw [zpow_add_one₀ (by norm_num : (10 : ℝ) ≠ 0)]
        have h10pos : (0 : ℝ) < (10 : ℝ) ^ e := zpow_pos (by norm_num) e
        nlinarith only [hlin, h10pos]
      have hpow_nn : (0 : ℝ) ≤ (1 - 1 / (10 : ℝ) ^ 20) ^ f' := pow_nonneg (by norm_num) f'
      have h1 := mul_le_mul_of_nonneg_right hstep hpow_nn
      refine le_trans (le_of_eq ?_) (h1.trans hih.2.2)
      rw [pow_succ]; ring
    · have hm_lt : m < SW_NORM_HI := by
        by_contra hle; push Not at hle; exact hge (bleInt_iff.mpr hle)
      simp only [hge, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hm1, hm_lt, ?_⟩
      have hpow_le1 : (1 - 1 / (10 : ℝ) ^ 20) ^ (f' + 1) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * (10 : ℝ) ^ e := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by
          have : (0 : ℤ) ≤ m := le_trans (by unfold SW_PREC; decide) hm1
          exact_mod_cast this
        exact mul_nonneg hm0 (zpow_nonneg (by norm_num) e)
      exact mul_le_of_le_one_right hm_nn hpow_le1

private lemma swSquareLo_bounds : ∀ (k : ℕ) (m e : ℤ) (B : ℝ),
    (SW_PREC : ℤ) ≤ m → m < SW_NORM_HI → 0 ≤ B → B ≤ (m : ℝ) * (10 : ℝ) ^ e →
    let p := swSquareLo k m e
    (SW_PREC : ℤ) ≤ p.1 ∧ p.1 < SW_NORM_HI ∧
    (B * (9999 / 10000 : ℝ)) ^ (2 ^ k) ≤ (p.1 : ℝ) * (10 : ℝ) ^ p.2 := by
  intro k
  induction k with
  | zero =>
    intro m e B hm1 hm2 hB0 hBle
    simp only [swSquareLo, pow_zero, pow_one]
    exact ⟨hm1, hm2, (mul_le_of_le_one_right hB0 (by norm_num)).trans hBle⟩
  | succ k' ih =>
    intro m e B hm1 hm2 hB0 hBle
    unfold swSquareLo
    have hmm1 : (SW_PREC : ℤ) ≤ m * m := by
      have : (1 : ℤ) ≤ m := le_trans (by unfold SW_PREC; decide) hm1
      nlinarith only [hm1, this]
    have hmm2 : m * m < SW_NORM_HI * (10 : ℤ) ^ 64 := by
      have h1 : m * m < SW_NORM_HI * SW_NORM_HI := by
        have hm0 : (0 : ℤ) ≤ m := le_trans (by unfold SW_PREC; decide) hm1
        nlinarith only [hm0, hm2]
      have h2 : SW_NORM_HI ≤ (10 : ℤ) ^ 64 := by unfold SW_NORM_HI; decide
      have h3 : (0 : ℤ) ≤ SW_NORM_HI := by unfold SW_NORM_HI; decide
      nlinarith only [h1, h2, h3]
    have hd := swDownFloor_bounds 64 (m * m) (2 * e) hmm1 hmm2
    set p1 := swDownFloor 64 (m * m) (2 * e)
    have hc64 : (9999 / 10000 : ℝ) ≤ (1 - 1 / (10 : ℝ) ^ 20) ^ 64 := by
      have hb := one_add_mul_le_pow (a := -(1 / (10 : ℝ) ^ 20)) (by norm_num) 64
      have : (1 : ℝ) + 64 * (-(1 / (10 : ℝ) ^ 20)) ≥ 9999 / 10000 := by norm_num
      linarith
    have hsq_eq : ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) = ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by
      push_cast
      rw [mul_pow, show ((10 : ℝ) ^ e) ^ (2 : ℕ) = (10 : ℝ) ^ (e * 2) by
        rw [← zpow_natCast, ← zpow_mul]; rfl, mul_comm e 2]
      ring
    have hB1_le : B ^ 2 * (9999 / 10000 : ℝ) ≤ (p1.1 : ℝ) * (10 : ℝ) ^ p1.2 := by
      have h1 : B ^ 2 ≤ ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) := by
        rw [hsq_eq]; exact pow_le_pow_left₀ hB0 hBle 2
      have h2 : B ^ 2 * (9999 / 10000 : ℝ) ≤
          ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) * (1 - 1 / (10 : ℝ) ^ 20) ^ 64 :=
        mul_le_mul h1 hc64 (by norm_num) (by rw [hsq_eq]; positivity)
      exact h2.trans hd.2.2
    have hih := ih p1.1 p1.2 (B ^ 2 * (9999 / 10000 : ℝ)) hd.1 hd.2.1 (by positivity) hB1_le
    refine ⟨hih.1, hih.2.1, ?_⟩
    refine le_trans (le_of_eq ?_) hih.2.2
    rw [pow_succ, mul_comm (2 ^ k') 2, pow_mul]
    congr 1; ring

theorem expNegHi22_lt_SW22_of_ge8 {num den : ℕ}
    (hden : 0 < den) (h8 : 8 * den ≤ num) (hmax : num ≤ 10000 * den) :
    expNegHi22 num den < SW22 := by
  have hnum_ne : num ≠ 0 := by lia
  have hden_ne : den ≠ 0 := by lia
  have hhalv := swExpHalvings_ge8 64 num den 0 hden h8 hmax (by simp; lia) (by decide)
  set k := swExpHalvings 64 num den 0
  have hk7 : 7 ≤ k := by simpa [k] using hhalv.1
  have h16 : 16 * num ≤ den * 2 ^ k := by simpa [k] using hhalv.2.1
  have h32 : den * 2 ^ k < 32 * num := by simpa [k] using hhalv.2.2
  set den2k := den * 2 ^ k
  set base := swExpTaylorLo 16 1 num den2k SW_PREC SW_PREC
  have hbase_hi : (base : ℤ) < SW_NORM_HI := by
    have hle := swExpTaylorLo_le_add_two 16 1 num den2k SW_PREC SW_PREC (by decide) h16
    have h3 : SW_PREC + 2 * SW_PREC < SW_NORM_HI.toNat := by unfold SW_PREC SW_NORM_HI; decide
    have hnat : base < SW_NORM_HI.toNat := lt_of_le_of_lt hle h3
    have hnn : (0 : ℤ) ≤ SW_NORM_HI := by unfold SW_NORM_HI; decide
    have := Int.ofNat_lt.mpr hnat
    rwa [Int.toNat_of_nonneg hnn] at this
  have hbase_lo : SW_PREC + SW_PREC / 32 ≤ base := by
    have h1 : SW_PREC + (SW_PREC * num) / den2k ≤ base := by
      dsimp [base]; unfold swExpTaylorLo
      simpa only [mul_one] using swExpTaylorLo_ge_acc 15 2 num den2k ((SW_PREC * num) / den2k) (SW_PREC + (SW_PREC * num) / den2k)
    have hdiv : SW_PREC / 32 ≤ (SW_PREC * num) / den2k := by
      have hdpos : 0 < den2k := Nat.mul_pos hden (by positivity)
      rw [Nat.le_div_iff_mul_le hdpos]
      have h1' : SW_PREC / 32 * 32 ≤ SW_PREC := Nat.div_mul_le_self SW_PREC 32
      have h2' : SW_PREC / 32 * den2k ≤ SW_PREC / 32 * (32 * num) := Nat.mul_le_mul_left _ h32.le
      calc SW_PREC / 32 * den2k ≤ SW_PREC / 32 * (32 * num) := h2'
        _ = (SW_PREC / 32 * 32) * num := by ring
        _ ≤ SW_PREC * num := Nat.mul_le_mul_right num h1'
    lia
  have hbase_ge_prec : (SW_PREC : ℤ) ≤ (base : ℤ) := by exact_mod_cast (show SW_PREC ≤ base by lia)
  have hbase_B : (103 / 100 : ℝ) ≤ (base : ℝ) * (10 : ℝ) ^ (-22 : ℤ) := by
    have h103 : 103 * (SW_PREC / 100) ≤ base := by
      have : 103 * (SW_PREC / 100) ≤ SW_PREC + SW_PREC / 32 := by unfold SW_PREC; decide
      lia
    have h103' : 10300000000000000000000 ≤ base := by unfold SW_PREC at h103; lia
    have hR : (10300000000000000000000 : ℝ) ≤ (base : ℝ) := by exact_mod_cast h103'
    have hpow : (10 : ℝ) ^ (-22 : ℤ) = (1 : ℝ) / 10000000000000000000000 := by norm_num
    rw [hpow]; linarith
  have hsw_eq : swExpPosLo20 num den = swSquareLo k (base : ℤ) (-22) := by
    unfold swExpPosLo20
    have hd_f : (den == 0) = false := beq_false_of_ne hden_ne
    have hn_f : (num == 0) = false := beq_false_of_ne hnum_ne
    simp only [hd_f, hn_f, Bool.false_eq_true, ↓reduceIte]; rfl
  have hsq := swSquareLo_bounds k (base : ℤ) (-22) (103 / 100) hbase_ge_prec hbase_hi (by norm_num) hbase_B
  rw [← hsw_eq] at hsq
  set mLo := (swExpPosLo20 num den).1
  set eLo := (swExpPosLo20 num den).2
  have hval_ge2 : (2 : ℝ) ≤ (mLo : ℝ) * (10 : ℝ) ^ eLo := by
    have hbase_gt : (102 / 100 : ℝ) ≤ (103 / 100 : ℝ) * (9999 / 10000 : ℝ) := by norm_num
    have hpow7 : 128 ≤ 2 ^ k := by
      have : 2 ^ 7 = 128 := by decide
      rw [← this]; exact Nat.pow_le_pow_right (by decide) hk7
    have hb1 : (2 : ℝ) ≤ (102 / 100 : ℝ) ^ 128 := by
      have hbern := one_add_mul_le_pow (a := (2 / 100 : ℝ)) (by norm_num) 128
      norm_num at hbern; linarith
    have hb2 : (102 / 100 : ℝ) ^ 128 ≤ (102 / 100 : ℝ) ^ (2 ^ k) :=
      pow_le_pow_right₀ (by norm_num) hpow7
    have hb3 : (102 / 100 : ℝ) ^ (2 ^ k) ≤ ((103 / 100 : ℝ) * (9999 / 10000 : ℝ)) ^ (2 ^ k) :=
      pow_le_pow_left₀ (by norm_num) hbase_gt _
    exact (hb1.trans (hb2.trans hb3)).trans hsq.2.2
  unfold expNegHi22; dsimp only
  have hm_pos : (0 : ℤ) < mLo := lt_of_lt_of_le (by unfold SW_PREC; decide) hsq.1
  have hm0_f : bleInt (swExpPosLo20 num den).1 0 = false := by
    cases h1 : bleInt (swExpPosLo20 num den).1 0
    · rfl
    · exfalso; have := bleInt_iff.mp h1; lia
  simp only [hm0_f, Bool.false_eq_true, ↓reduceIte]
  by_cases he0 : bleInt (swExpPosLo20 num den).2 0 = true
  · simp only [he0, ↓reduceIte]
    have he_le : eLo ≤ 0 := bleInt_iff.mp he0
    set p := (-eLo).toNat
    have hp_eq : (p : ℤ) = -eLo := Int.toNat_of_nonneg (by lia)
    have h10p : (2 : ℤ) * (10 : ℤ) ^ p ≤ mLo := by
      have he_cast : (10 : ℝ) ^ eLo = ((10 : ℝ) ^ p)⁻¹ := by
        rw [show eLo = -((p : ℕ) : ℤ) by lia, zpow_neg, zpow_natCast]
      rw [he_cast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hval_ge2
      exact_mod_cast hval_ge2
    have hp_lt80 : p < 80 := by
      by_contra hge80; push Not at hge80
      have h1 : (10 : ℤ) ^ 80 ≤ (10 : ℤ) ^ p := pow_le_pow_right₀ (by decide) hge80
      have h2 : SW_NORM_HI < (2 : ℤ) * (10 : ℤ) ^ 80 := by unfold SW_NORM_HI; decide
      have := hsq.2.1
      lia
    have h80_f : Nat.ble 80 p = false := by
      cases h1 : Nat.ble 80 p
      · rfl
      · exfalso; have := Nat.ble_eq.mp h1; lia
    simp only [h80_f, Bool.false_eq_true, ↓reduceIte]
    rw [swPow10Int_eq (by lia : p < 2 ^ 64)]
    have hdiv_lt : ceilDiv (SW22 * (10 : ℤ) ^ p) mLo ≤ SW22 / 2 := by
      unfold ceilDiv
      cases hm_c : mLo with
      | negSucc _ => lia
      | ofNat mN =>
        cases mN with
        | zero => lia
        | succ mN' =>
          have hm_ge : 2 * (10 : ℤ) ^ p ≤ Int.ofNat (mN' + 1) := by rwa [← hm_c]
          have hcast_num : SW22 * (10 : ℤ) ^ p = Int.ofNat (SW22.toNat * 10 ^ p) := by
            unfold SW22; simp [Int.ofNat_eq_natCast]
          rw [hcast_num]; dsimp only
          have h10p_N : 2 * 10 ^ p ≤ mN' + 1 :=
            Int.ofNat_le.mp (by simpa only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hm_ge)
          have hSW_N : SW22.toNat * 10 ^ p + mN' < (mN' + 1) * (SW22.toNat / 2 + 1) := by
            have hsw_even : SW22.toNat = 2 * (SW22.toNat / 2) := by unfold SW22; decide
            nlinarith only [h10p_N, hsw_even]
          have hdiv_N : (SW22.toNat * 10 ^ p + mN') / (mN' + 1) ≤ SW22.toNat / 2 :=
            Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hSW_N)
          have hsw2_eq : Int.ofNat (SW22.toNat / 2) = SW22 / 2 := by unfold SW22; decide
          rw [← hsw2_eq]
          exact Int.ofNat_le.mpr hdiv_N
    have : SW22 / 2 < SW22 := by unfold SW22; decide
    lia
  · simp only [he0, Bool.false_eq_true, ↓reduceIte]
    have he_pos : (0 : ℤ) < eLo := by
      by_contra hle; push Not at hle; exact he0 (bleInt_iff.mpr hle)
    set p := eLo.toNat
    by_cases h44 : Nat.ble 44 p = true
    · simp only [h44, ↓reduceIte]; unfold SW22; decide
    · simp only [h44, Bool.false_eq_true, ↓reduceIte]
      have hp44 : p < 44 := by by_contra h; push Not at h; exact h44 (Nat.ble_eq.mpr h)
      rw [swPow10Int_eq (by lia : p < 2 ^ 64)]
      have hden_ge : SW22 ≤ mLo * (10 : ℤ) ^ p := by
        have h1 : (SW22 : ℤ) ≤ mLo := by
          have : (SW22 : ℤ) = (SW_PREC : ℤ) := by unfold SW22 SW_PREC; decide
          rw [this]; exact hsq.1
        have h2 : (1 : ℤ) ≤ (10 : ℤ) ^ p := one_le_pow₀ (by decide)
        have h0 : (0 : ℤ) ≤ SW22 := by unfold SW22; decide
        nlinarith only [h1, h2, h0]
      have hceil1 : ceilDiv SW22 (mLo * (10 : ℤ) ^ p) ≤ 1 := by
        unfold ceilDiv
        have hd_pos : (0 : ℤ) < mLo * (10 : ℤ) ^ p := mul_pos hm_pos (by positivity)
        cases hd : mLo * (10 : ℤ) ^ p with
        | negSucc _ => lia
        | ofNat dN =>
          cases dN with
          | zero => lia
          | succ dN' =>
            have hSW_N : SW22 = Int.ofNat SW22.toNat := by unfold SW22; decide
            rw [hSW_N]; dsimp only
            have hle_N : SW22.toNat ≤ dN' + 1 :=
              Int.ofNat_le.mp (by rw [hSW_N, hd] at hden_ge; exact hden_ge)
            have hlt : SW22.toNat + dN' < (dN' + 1) * 2 := by lia
            have hdiv : (SW22.toNat + dN') / (dN' + 1) ≤ 1 :=
              Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
            exact Int.ofNat_le.mpr hdiv
      have : (1 : ℤ) < SW22 := by unfold SW22; decide
      lia

theorem tm_exp2_22_sound (mode : WeightMode) :
    let expansion : RatQ := match mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
    Real.exp (2 * expansion.val) ≤
      (ceilDiv (expPosHi28 (2 * expansion.num.toNat) expansion.den) 1000000 : ℝ) / (SW22 : ℝ) := by
  cases mode with
  | quad =>
    dsimp only
    have hval : (⟨0, 1⟩ : RatQ).val = 0 := by unfold RatQ.val; norm_num
    rw [hval, mul_zero, Real.exp_zero]
    have hchk : SW22 ≤ ceilDiv (expPosHi28 (2 * (0 : ℤ).toNat) 1) 1000000 := by decide +kernel
    have hR : (SW22 : ℝ) ≤ (ceilDiv (expPosHi28 (2 * (0 : ℤ).toNat) 1) 1000000 : ℝ) := by exact_mod_cast hchk
    exact (one_le_div tm_SW22_pos).mpr hR
  | linear =>
    dsimp only
    have hval : (⟨1, 1000⟩ : RatQ).val = 1 / 1000 := by unfold RatQ.val; norm_num
    rw [hval]
    have hexp_ub : Real.exp (2 * (1 / 1000 : ℝ)) ≤ (10020020013340002667556 : ℝ) / (SW22 : ℝ) := by
      have htb := Real.exp_bound (x := 1 / 500) (n := 8) (by norm_num) (by decide)
      have h1 := (le_abs_self _).trans htb
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
      have harg : 2 * (1 / 1000 : ℝ) = 1 / 500 := by norm_num
      rw [harg]; unfold SW22; push_cast at h1 ⊢; norm_num at h1 ⊢; linarith
    have hchk : (10020020013340002667556 : ℤ) ≤ ceilDiv (expPosHi28 (2 * (1 : ℤ).toNat) 1000) 1000000 := by
      decide +kernel
    have hR : (10020020013340002667556 : ℝ) ≤ (ceilDiv (expPosHi28 (2 * (1 : ℤ).toNat) 1000) 1000000 : ℝ) := by
      exact_mod_cast hchk
    exact hexp_ub.trans (div_le_div_of_nonneg_right hR tm_SW22_pos.le)

lemma exp4_ge_54 : (54 : ℝ) ≤ Real.exp 4 := by
  have h1 := expPosLo18_tm_sound (num := 4) (den := 1) (by decide) (by decide)
  have hv : (54 : ℤ) * SW18 ≤ expPosLo18 4 1 := by decide +kernel
  have hvR : (54 : ℝ) * (SW18 : ℝ) ≤ (expPosLo18 4 1 : ℝ) := by exact_mod_cast hv
  exact ((le_div_iff₀ SW18_real_pos).mpr hvR).trans (by simpa using h1.2)

theorem tm_removal22_sound {zQ : RatQ} (hz : zQ.WF) (hz4 : 4 ≤ zQ.val) (zs : ℝ)
    {q : ℕ} (hq : Real.exp zQ.val < (q : ℝ)) :
    let zrec22 := expNegHi22 zQ.num.toNat zQ.den
    let removal22 :=
      if bleInt SW22 (2 * zrec22) then SW22 * 10
      else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
    qRemoval zs q ≤ (removal22 : ℝ) / (SW22 : ℝ) ∧ (1 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by
  intro zrec22 removal22
  have hS := tm_SW22_pos
  have hz_pos : (0 : ℤ) ≤ zQ.num := by
    have h0 : 0 ≤ zQ.val := by linarith
    unfold RatQ.val at h0
    have h1 : (0 : ℝ) ≤ (zQ.num : ℝ) := (div_nonneg_iff.mp h0).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr hz)))
    exact_mod_cast h1
  have hz_eq : (zQ.num.toNat : ℝ) / (zQ.den : ℝ) = zQ.val := by
    unfold RatQ.val; congr 1; exact_mod_cast Int.toNat_of_nonneg hz_pos
  have hzrec_ge : Real.exp (-zQ.val) ≤ (zrec22 : ℝ) / (SW22 : ℝ) := by
    rw [← hz_eq]; exact tm_expNegHi22_sound hz
  have hzrec_nn : 0 ≤ (zrec22 : ℝ) / (SW22 : ℝ) := (Real.exp_pos _).le.trans hzrec_ge
  have hq54 : (54 : ℝ) < (q : ℝ) := (exp4_ge_54.trans (Real.exp_le_exp.mpr hz4)).trans_lt hq
  have hqR_le : qRemoval zs q ≤ 1 + 1 / ((q : ℝ) - 2) := by
    unfold qRemoval; split_ifs
    · have : ((q : ℝ) - 1) / ((q : ℝ) - 2) = 1 + 1 / ((q : ℝ) - 2) := by
        field_simp [(show (q : ℝ) - 2 ≠ 0 by linarith)]; ring
      linarith
    · have : (0 : ℝ) ≤ 1 / ((q : ℝ) - 2) := div_nonneg zero_le_one (by linarith)
      linarith
  have hinv_q : 1 / (q : ℝ) ≤ (zrec22 : ℝ) / (SW22 : ℝ) := by
    have h1 : 1 / (q : ℝ) ≤ 1 / Real.exp zQ.val := one_div_le_one_div_of_le (Real.exp_pos _) hq.le
    rw [one_div (Real.exp zQ.val), ← Real.exp_neg] at h1
    exact h1.trans hzrec_ge
  dsimp only [removal22]
  by_cases hbig : bleInt SW22 (2 * zrec22) = true
  · simp only [hbig, ↓reduceIte]
    have h10 : ((SW22 * 10 : ℤ) : ℝ) / (SW22 : ℝ) = 10 := by push_cast; field_simp [hS.ne']
    rw [h10]
    have hq2 : 1 / ((q : ℝ) - 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    exact ⟨by linarith, by norm_num⟩
  · simp only [hbig, Bool.false_eq_true, ↓reduceIte]
    have hden_pos : (0 : ℤ) < SW22 - 2 * zrec22 := by
      by_contra hle; push Not at hle; exact hbig (bleInt_iff.mpr (by lia))
    have hdenR : (0 : ℝ) < ((SW22 - 2 * zrec22 : ℤ) : ℝ) := by exact_mod_cast hden_pos
    have hc := tm_div_le_ceilDiv (zrec22 * SW22) hden_pos
    have hc' := div_le_div_of_nonneg_right hc hS.le
    have hnn_c : (0 : ℝ) ≤ (ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22) : ℝ) / (SW22 : ℝ) := by
      have hz0 : (0 : ℤ) ≤ zrec22 := by
        have : (0 : ℝ) ≤ (zrec22 : ℝ) := (div_nonneg_iff.mp hzrec_nn).elim (fun h => h.1)
          (fun h => absurd h.2 (not_le.mpr hS))
        exact_mod_cast this
      exact div_nonneg (by exact_mod_cast ceilDiv_nonneg_int (mul_nonneg hz0 (by norm_num [SW22])) hden_pos) hS.le
    have hfrac : 1 / ((q : ℝ) - 2) ≤
        ((zrec22 : ℝ) * (SW22 : ℝ) / ((SW22 : ℝ) - 2 * (zrec22 : ℝ))) / (SW22 : ℝ) := by
      have hrew : ((zrec22 : ℝ) * (SW22 : ℝ) / ((SW22 : ℝ) - 2 * (zrec22 : ℝ))) / (SW22 : ℝ) =
          ((zrec22 : ℝ) / (SW22 : ℝ)) / (1 - 2 * ((zrec22 : ℝ) / (SW22 : ℝ))) := by
        have hd : (SW22 : ℝ) - 2 * (zrec22 : ℝ) ≠ 0 := by push_cast at hdenR; linarith
        field_simp [hS.ne', hd]
      rw [hrew]
      have hden1 : 0 < 1 - 2 * ((zrec22 : ℝ) / (SW22 : ℝ)) := by
        push_cast at hdenR; rw [sub_pos, mul_div_assoc', div_lt_one hS]; linarith
      rw [div_le_div_iff₀ (by linarith) hden1]
      have hmul : (1 : ℝ) ≤ (q : ℝ) * ((zrec22 : ℝ) / (SW22 : ℝ)) := by
        rwa [one_div, inv_le_iff_one_le_mul₀' (by linarith : (0 : ℝ) < (q : ℝ))] at hinv_q
      linarith
    push_cast at hc' ⊢
    rw [add_div, div_self hS.ne']
    exact ⟨by linarith, by linarith⟩

theorem tm_sum_inv_primes_Ioc_le_harmonicsHi22 (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b : RatQ} (ha : a.WF) (hb : b.WF) (ha32 : (32 / 10 : ℝ) ≤ a.val) (hb10k : b.val ≤ 10000) :
    sumInvPrimesIoc a.val b.val ≤ (harmonicsHi22 a b : ℝ) / (SW22 : ℝ) ∧
    (0 : ℝ) ≤ (harmonicsHi22 a b : ℝ) / (SW22 : ℝ) := by
  have hsum_nn : 0 ≤ sumInvPrimesIoc a.val b.val := by
    unfold sumInvPrimesIoc; exact Finset.sum_nonneg fun p _ => by positivity
  by_cases hab : a.val ≤ b.val
  · have ha_pos : a.isPos = true := by
      refine RatQ.isPos_iff.mpr ⟨?_, ha⟩
      have h0 : (0 : ℝ) < a.val := by linarith
      unfold RatQ.val at h0
      have h1 : (0 : ℝ) < (a.num : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr ha)).mp h0
      exact_mod_cast h1
    have hb_pos : b.isPos = true := by
      refine RatQ.isPos_iff.mpr ⟨?_, hb⟩
      have h0 : (0 : ℝ) < b.val := by linarith
      unfold RatQ.val at h0
      have h1 : (0 : ℝ) < (b.num : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hb)).mp h0
      exact_mod_cast h1
    have hlt : b.val < a.val * ((2 ^ 200 : ℕ) : ℝ) := by
      have hpow : (10000 : ℝ) < (32 / 10 : ℝ) * ((2 ^ 200 : ℕ) : ℝ) := by norm_num
      have h1 : (32 / 10 : ℝ) * ((2 ^ 200 : ℕ) : ℝ) ≤ a.val * ((2 ^ 200 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right ha32 (by positivity)
      exact hb10k.trans_lt (hpow.trans_le h1)
    have hle := sum_inv_primes_Ioc_le_harmonicsHi22 hGRH ha_pos hb_pos ha32 hab hlt
    exact ⟨hle, hsum_nn.trans hle⟩
  · push Not at hab
    have hle_f : RatQ.le a b = false := by
      cases h1 : RatQ.le a b
      · rfl
      · exfalso; exact not_le.mpr hab ((RatQ.le_iff ha hb).mp h1)
    have hh0 : harmonicsHi22 a b = 0 := by unfold harmonicsHi22; simp [hle_f]
    have hsum0 : sumInvPrimesIoc a.val b.val = 0 := by
      unfold sumInvPrimesIoc
      refine Finset.sum_eq_zero fun x hx => ?_
      exfalso
      have hx' := Finset.mem_filter.mp hx
      have hle : (x : ℝ) ≤ Real.exp b.val :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hx'.1).2).trans (Nat.floor_le (Real.exp_pos _).le)
      have hlt : Real.exp b.val < Real.exp a.val := Real.exp_lt_exp.mpr hab
      linarith [hx'.2.2]
    rw [hh0, hsum0]; simp

private lemma sum_inv_le_sumInvPrimesIoc {S : Finset ℕ} {a b : ℝ}
    (hS : ∀ p ∈ S, p.Prime ∧ a < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ b) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ sumInvPrimesIoc a b := by
  unfold sumInvPrimesIoc
  simp_rw [one_div]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => by positivity)
  obtain ⟨hpr, hlo, hhi⟩ := hS p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor ?_⟩, hpr, ?_⟩
  · exact (Real.log_le_iff_le_exp hp_pos).mp hhi
  · exact (Real.lt_log_iff_exp_lt hp_pos).mp hlo

/-! ### Kernel Upper Bounds (`.quad` and `.linear`) -/

theorem quadMajorant_mono_L (J : ℕ) {L₁ L₂ u : ℝ} (hL : L₁ ≤ L₂) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    quadMajorant J L₁ u ≤ quadMajorant J L₂ u := by
  unfold quadMajorant
  have hnn : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  nlinarith only [hL, hnn]

theorem quadMajorant_le_simple (J : ℕ) {L u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    quadMajorant J L u ≤ L * u * (1 - u) := by
  unfold quadMajorant
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 J, u ^ j / (j : ℝ) :=
    Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg hu0 _) (Nat.cast_nonneg _)
  have hu01 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  nlinarith only [hsum, hu01]

theorem swKernelMaj_quad_eq_zero_of_gt {c : FiniteCellCert} {N m : ℕ}
    (hmode : c.mode = .quad) (hN : 0 < N) (hm : N < m) :
    swKernelMaj c N m = 0 := by
  unfold swKernelMaj swKernelC
  rw [hmode]; dsimp only
  have hu_pos : (0 : ℝ) < (m : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr (by lia)) (Nat.cast_pos.mpr hN)
  have hu_gt : (1 : ℝ) < (m : ℝ) / (N : ℝ) := (one_lt_div (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast hm)
  unfold quadMajorantKernelC
  rw [quadKernelC_eq_of_pos hu_pos]
  have hnot1 : ¬ ((m : ℝ) / (N : ℝ) ≤ 1) := not_le.mpr hu_gt
  have hnot2 : (m : ℝ) / (N : ℝ) ∉ Set.Ioc (0 : ℝ) 1 := fun h => hnot1 h.2
  simp [hnot1, hnot2]

theorem swKernelMaj_quad_eq {c : FiniteCellCert} {N m : ℕ}
    (hmode : c.mode = .quad) (hN2 : 2 ≤ N) (hm0 : 0 < m) (hmN : m ≤ N) :
    swKernelMaj c N m = quadMajorant c.primeLogSteps (Real.log (N : ℝ)) ((m : ℝ) / (N : ℝ)) := by
  unfold swKernelMaj swKernelC
  rw [hmode]; dsimp only
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hu_pos : 0 < (m : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hm0) hNR
  have hu1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (by exact_mod_cast hmN)
  exact (quadMajorant_eq_L_mul_re_kernel c.primeLogSteps hL hu_pos hu1).symm

theorem swKernelMaj_quad_le_simple {c : FiniteCellCert} {N m : ℕ} {b : ℝ}
    (hmode : c.mode = .quad) (hN2 : 2 ≤ N) (hLb : Real.log (N : ℝ) ≤ b) (hm0 : 0 < m) :
    swKernelMaj c N m / weightNormalizer c.mode (N : ℝ) ≤
      if m ≤ N then (6 * b / (N : ℝ)) * (((m : ℝ) / (N : ℝ)) * (1 - (m : ℝ) / (N : ℝ))) else 0 := by
  have hN : 0 < N := by lia
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  split_ifs with hmN
  · rw [swKernelMaj_quad_eq hmode hN2 hm0 hmN, hmode]
    unfold weightNormalizer
    have hu0 : 0 ≤ (m : ℝ) / (N : ℝ) := by positivity
    have hu1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (by exact_mod_cast hmN)
    have hq := (quadMajorant_mono_L c.primeLogSteps hLb hu0 hu1).trans (quadMajorant_le_simple c.primeLogSteps hu0 hu1)
    have hdiv := div_le_div_of_nonneg_right hq (show (0 : ℝ) ≤ (N : ℝ) / 6 by positivity)
    refine hdiv.trans (le_of_eq ?_); field_simp [hNR.ne']
  · rw [swKernelMaj_quad_eq_zero_of_gt hmode hN (by lia), zero_div]

theorem linearProfileCoeff_sum (K : ℕ) (L : ℝ) :
    ∑ i ∈ Finset.range (K + 1), linearProfileCoeff K L i = 1 := by
  rw [Finset.sum_range_succ']
  have h0 : linearProfileCoeff K L 0 = 1 - (K : ℝ) * Real.log 2 / L := by
    unfold linearProfileCoeff; simp; ring
  have hrest : ∑ i ∈ Finset.range K, linearProfileCoeff K L (i + 1) = (K : ℝ) * (Real.log 2 / L) := by
    have : ∀ i ∈ Finset.range K, linearProfileCoeff K L (i + 1) = Real.log 2 / L := by
      intro i _; unfold linearProfileCoeff; simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h0, hrest]; ring

theorem logSmoothLinearKernelC_re_le_ind {Δ : ℝ} (hΔ : 0 < Δ) {s N m : ℝ}
    (hs : 0 < s) (hN : 0 < N) (hm : 0 < m) :
    s * (logSmoothLinearKernelC Δ (m / (s * N))).re ≤
      if m ≤ s * N * Real.exp Δ then m / N else 0 := by
  set u := m / (s * N)
  have hu_pos : 0 < u := div_pos hm (mul_pos hs hN)
  have hu_le_iff : u ≤ Real.exp Δ ↔ m ≤ s * N * Real.exp Δ := by
    dsimp [u]; rw [div_le_iff₀ (mul_pos hs hN), mul_comm (Real.exp Δ)]
  unfold logSmoothLinearKernelC
  simp only [hu_pos, ↓reduceIte]
  by_cases h1 : u ≤ 1
  · have hm_le : m ≤ s * N * Real.exp Δ := hu_le_iff.mp (h1.trans (Real.one_le_exp hΔ.le))
    simp only [h1, hm_le, ↓reduceIte, Complex.ofReal_re]
    refine le_of_eq ?_; dsimp [u]; field_simp [hs.ne', hN.ne']
  · by_cases h2 : u ≤ Real.exp Δ
    · have hm_le : m ≤ s * N * Real.exp Δ := hu_le_iff.mp h2
      simp only [h1, h2, hm_le, ↓reduceIte, Complex.ofReal_re]
      have hlog : 0 ≤ Real.log u := Real.log_nonneg (le_of_not_ge h1)
      have hfac : 1 - Real.log u / Δ ≤ 1 := by linarith [div_nonneg hlog hΔ.le]
      have hmul : s * (u * (1 - Real.log u / Δ)) ≤ s * u :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu_pos.le hfac) hs.le
      refine hmul.trans (le_of_eq ?_); dsimp [u]; field_simp [hs.ne', hN.ne']
    · have hm_nle : ¬ (m ≤ s * N * Real.exp Δ) := fun hm' => h2 (hu_le_iff.mpr hm')
      simp only [h1, h2, hm_nle, ↓reduceIte, Complex.zero_re, mul_zero, le_rfl]

theorem swKernelMaj_linear_le_profile_sum {c : FiniteCellCert} {N m : ℕ}
    (hmode : c.mode = .linear) (hN2 : 2 ≤ N) (hm0 : 0 < m)
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    swKernelMaj c N m / weightNormalizer c.mode (N : ℝ) ≤
      ∑ i ∈ Finset.range (c.primeLogSteps + 1),
        linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i *
          (if (m : ℝ) ≤ linearProfileScale i * (N : ℝ) * Real.exp (1 / 1000 : ℝ) then
            (2 * Real.log (N : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ))
          else 0) := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  unfold swKernelMaj swKernelC
  rw [hmode]; dsimp only [weightNormalizer]
  rw [Complex.re_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcoeff := linearProfileCoeff_nonneg hL hK i
  have hs := linearProfileScale_pos i
  have hstep := logSmoothLinearKernelC_re_le_ind (Δ := 1 / 1000) (by norm_num) hs hNR hmR
  have hrew : Real.log (N : ℝ) * (linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i *
      (logSmoothLinearKernelC (1 / 1000 : ℝ) ((m : ℝ) / (linearProfileScale i * (N : ℝ)))).re) / ((N : ℝ) / 2) =
      linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i *
        ((2 * Real.log (N : ℝ) / (N : ℝ)) *
          (linearProfileScale i * (logSmoothLinearKernelC (1 / 1000 : ℝ) ((m : ℝ) / (linearProfileScale i * (N : ℝ)))).re)) := by
    field_simp [hNR.ne']
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  split_ifs at hstep ⊢ with hle
  · exact mul_le_mul_of_nonneg_left hstep (by positivity)
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hstep

theorem swKernelMaj_linear_le_simple {c : FiniteCellCert} {N m : ℕ} {b : ℝ}
    (hmode : c.mode = .linear) (hN2 : 2 ≤ N) (hLb : Real.log (N : ℝ) ≤ b) (hm0 : 0 < m)
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    swKernelMaj c N m / weightNormalizer c.mode (N : ℝ) ≤
      if (m : ℝ) ≤ (N : ℝ) * Real.exp (1 / 1000 : ℝ) then
        (2 * b / (N : ℝ)) * ((m : ℝ) / (N : ℝ))
      else 0 := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  refine (swKernelMaj_linear_le_profile_sum hmode hN2 hm0 hK).trans ?_
  have hterm : ∀ i ∈ Finset.range (c.primeLogSteps + 1),
      linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i *
        (if (m : ℝ) ≤ linearProfileScale i * (N : ℝ) * Real.exp (1 / 1000 : ℝ) then
          (2 * Real.log (N : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) else 0) ≤
      linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i *
        (if (m : ℝ) ≤ (N : ℝ) * Real.exp (1 / 1000 : ℝ) then
          (2 * b / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) else 0) := by
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ (linearProfileCoeff_nonneg hL hK i)
    have hsi := linearProfileScale_le_one i
    have hsi_le : linearProfileScale i * (N : ℝ) * Real.exp (1 / 1000 : ℝ) ≤ (N : ℝ) * Real.exp (1 / 1000 : ℝ) := by
      nlinarith only [hsi, mul_pos hNR (Real.exp_pos (1 / 1000 : ℝ))]
    have hb0 : 0 ≤ b := hL.le.trans hLb
    split_ifs with h1 h2
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hNR.le) (by positivity)
    · exfalso; exact h2 (h1.trans hsi_le)
    · positivity
    · exact le_rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, linearProfileCoeff_sum, one_mul]

theorem swKernelMaj_eq_zero_of_gt_top {c : FiniteCellCert} {N m : ℕ}
    (hN2 : 2 ≤ N) (hm0 : 0 < m)
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hgt : (N : ℝ) * Real.exp (match c.mode with | .quad => 0 | .linear => (1 / 1000 : ℝ)) < (m : ℝ)) :
    swKernelMaj c N m = 0 := by
  have hN : 0 < N := by lia
  have hnn := swKernelMaj_nonneg hN2 hm0 hH hK
  cases hmode : c.mode with
  | quad =>
    rw [hmode, Real.exp_zero, mul_one] at hgt
    exact swKernelMaj_quad_eq_zero_of_gt hmode hN (by exact_mod_cast hgt)
  | linear =>
    rw [hmode] at hgt
    have hle := swKernelMaj_linear_le_simple hmode hN2 le_rfl hm0 hK
    simp only [not_le.mpr hgt, ↓reduceIte, hmode] at hle
    have hwpos : 0 < weightNormalizer .linear (N : ℝ) := by unfold weightNormalizer; positivity
    have hnonpos : swKernelMaj c N m ≤ 0 := (div_nonpos_iff.mp hle).elim
      (fun h => absurd h.2 (not_le.mpr hwpos)) (fun h => h.1)
    linarith

theorem swKernelMaj_eq_zero_of_gt_2N {c : FiniteCellCert} {N m : ℕ}
    (hN2 : 2 ≤ N) (hm : 2 * N < m)
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ)) :
    swKernelMaj c N m = 0 := by
  refine swKernelMaj_eq_zero_of_gt_top hN2 (by lia) hK hH ?_
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hmR : 2 * (N : ℝ) < (m : ℝ) := by exact_mod_cast hm
  cases c.mode with
  | quad => rw [Real.exp_zero, mul_one]; linarith
  | linear =>
    have he2 : Real.exp (1 / 1000 : ℝ) ≤ 2 := by
      have htb := Real.exp_bound (x := 1 / 1000) (n := 2) (by norm_num) (by decide)
      have h1 := (le_abs_self _).trans htb
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h1
      simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h1
      push_cast at h1; norm_num at h1; linarith
    nlinarith only [hNR, hmR, he2]

/-! ## Section 2: Unified Single-Prime Moment Bound (`innerPrimeSum_le_moment22`) -/

theorem innerPrimeSum_le_moment22 (hGRH : CitedPremises.UpstreamGRHPremise)
    {c : FiniteCellCert} {N M : ℕ} {tQ : RatQ}
    (hN2 : 2 ≤ N) (hM : 0 < M)
    (hLb : Real.log (N : ℝ) ≤ ((⟨c.bNum, c.bDen⟩ : RatQ).val))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (ht : tQ.WF) (ht8 : 8 ≤ tQ.val)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ Real.exp tQ.val < (p : ℝ)) :
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
    let moment22 : ℤ := match c.mode with
      | .quad => 6 * betaMomentUpper18 tQ bQ 0 * 10000
      | .linear => 2 * primeMomentCeiling22 tQ
    (1 / weightNormalizer c.mode (N : ℝ)) * ∑ p ∈ P, swKernelMaj c N (M * p) ≤
      (1 / (M : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
  intro bQ expansion moment22
  have hN : 0 < N := by lia
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hb_pos : 0 < bQ.val := lt_of_lt_of_le hL hLb
  cases hmode : c.mode with
  | quad =>
    dsimp only [expansion, moment22]; rw [hmode]; dsimp only
    have hexp0 : (⟨0, 1⟩ : RatQ).val = 0 := by unfold RatQ.val; norm_num
    rw [hexp0, mul_zero, Real.exp_zero, mul_one]
    set X : ℝ := (N : ℝ) / (M : ℝ)
    have hX_pos : 0 < X := div_pos hNR hMR
    have hsum_le : (1 / weightNormalizer .quad (N : ℝ)) * ∑ p ∈ P, swKernelMaj c N (M * p) ≤
        ∑ p ∈ P.filter (fun p => M * p ≤ N),
          (6 * bQ.val / (N : ℝ)) * ((((M * p : ℕ) : ℝ) / (N : ℝ)) * (1 - ((M * p : ℕ) : ℝ) / (N : ℝ))) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : 0 < M * p := Nat.mul_pos hM (hP p hp).1.pos
      have h1 := swKernelMaj_quad_le_simple hmode hN2 hLb hp_pos
      rw [hmode] at h1
      rwa [one_div_mul_eq_div]
    refine hsum_le.trans ?_
    set P' := P.filter (fun p => M * p ≤ N)
    by_cases hne : P'.Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      have hp0' := Finset.mem_filter.mp hp0
      have hp0_gt : Real.exp tQ.val < (p0 : ℝ) := (hP p0 hp0'.1).2
      have hp0_le : (p0 : ℝ) ≤ X := by
        dsimp [X]; rw [le_div_iff₀ hMR, mul_comm]; exact_mod_cast hp0'.2
      have hX_gt : Real.exp tQ.val < X := hp0_gt.trans_le hp0_le
      have hu_ge : tQ.val ≤ Real.log X := by
        have := Real.log_lt_log (Real.exp_pos _) hX_gt; rw [Real.log_exp] at this; exact this.le
      have hsub : P' ⊆ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpr := (hP p hp'.1).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor ?_⟩, hpr⟩
        dsimp [X]; rw [le_div_iff₀ hMR, mul_comm]; exact_mod_cast hp'.2
      have hnn : ∀ p ∈ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime,
          0 ≤ ((p : ℝ) / X) * (1 - (p : ℝ) / X) := by
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        have hple : (p : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hp').2).trans (Nat.floor_le hX_pos.le)
        exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hX_pos).mpr hple))
      have hrewrite : ∑ p ∈ P',
            (6 * bQ.val / (N : ℝ)) * ((((M * p : ℕ) : ℝ) / (N : ℝ)) * (1 - ((M * p : ℕ) : ℝ) / (N : ℝ))) =
          (1 / (M : ℝ)) * bQ.val * (6 * ((1 / X) * ∑ p ∈ P', ((p : ℝ) / X) * (1 - (p : ℝ) / X))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp [X]; push_cast; field_simp [hNR.ne', hMR.ne']
      rw [hrewrite]
      have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn p hp
      have hbeta := betaMomentUpper18_zero_sound hGRH ht ht8 hu_ge (b := bQ)
      have hnpp_eq : normPrimePowerReal 1 (Real.log X) - normPrimePowerReal 2 (Real.log X) =
          (1 / X) * ∑ p ∈ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime, ((p : ℝ) / X) * (1 - (p : ℝ) / X) := by
        unfold normPrimePowerReal
        rw [Real.exp_log hX_pos, show (1 + 1 : ℕ) = 2 by rfl, show (2 + 1 : ℕ) = 3 by rfl]
        simp_rw [Real.exp_nat_mul, Real.exp_log hX_pos]
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        field_simp [hX_pos.ne']
      have hbm : (1 / X) * ∑ p ∈ P', ((p : ℝ) / X) * (1 - (p : ℝ) / X) ≤
          (betaMomentUpper18 tQ bQ 0 : ℝ) / (SW18 : ℝ) := by
        refine (mul_le_mul_of_nonneg_left hsub_sum (by positivity)).trans ?_
        rwa [← hnpp_eq]
      have hcast_m : ((6 * betaMomentUpper18 tQ bQ 0 * 10000 : ℤ) : ℝ) / (SW22 : ℝ) =
          6 * ((betaMomentUpper18 tQ bQ 0 : ℝ) / (SW18 : ℝ)) := by
        have hSW : (SW22 : ℝ) = (SW18 : ℝ) * 10000 := by norm_num [SW22, SW18]
        push_cast; rw [hSW]; field_simp [SW18_real_pos.ne']
      rw [hcast_m]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm (by norm_num)) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have hbm_nn : (0 : ℝ) ≤ (betaMomentUpper18 tQ bQ 0 : ℝ) / (SW18 : ℝ) := by
        have h1 := betaMomentUpper18_zero_sound hGRH ht ht8 le_rfl (b := bQ)
        have hnn : 0 ≤ normPrimePowerReal 1 tQ.val - normPrimePowerReal 2 tQ.val := by
          unfold normPrimePowerReal
          have he := Real.exp_pos tQ.val
          have h12 : ∀ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp tQ.val))).filter Nat.Prime,
              (p : ℝ) ^ 2 / Real.exp (((2 + 1 : ℕ) : ℝ) * tQ.val) ≤
              (p : ℝ) ^ 1 / Real.exp (((1 + 1 : ℕ) : ℝ) * tQ.val) := by
            intro p hp
            have hple : (p : ℝ) ≤ Real.exp tQ.val :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le he.le)
            rw [Real.exp_nat_mul, Real.exp_nat_mul, div_le_div_iff₀ (by positivity) (by positivity)]
            have hrew : (p : ℝ) ^ 1 * Real.exp tQ.val ^ (2 + 1) - (p : ℝ) ^ 2 * Real.exp tQ.val ^ (1 + 1) =
                (p : ℝ) * Real.exp tQ.val ^ 2 * (Real.exp tQ.val - (p : ℝ)) := by ring
            have : 0 ≤ (p : ℝ) * Real.exp tQ.val ^ 2 * (Real.exp tQ.val - (p : ℝ)) :=
              mul_nonneg (by positivity) (by linarith)
            linarith
          rw [Finset.sum_div, Finset.sum_div, sub_nonneg]
          exact Finset.sum_le_sum h12
        exact hnn.trans h1
      have hcast_m : ((6 * betaMomentUpper18 tQ bQ 0 * 10000 : ℤ) : ℝ) / (SW22 : ℝ) =
          6 * ((betaMomentUpper18 tQ bQ 0 : ℝ) / (SW18 : ℝ)) := by
        have hSW : (SW22 : ℝ) = (SW18 : ℝ) * 10000 := by norm_num [SW22, SW18]
        push_cast; rw [hSW]; field_simp [SW18_real_pos.ne']
      rw [hcast_m]; positivity
  | linear =>
    dsimp only [expansion, moment22]; rw [hmode]; dsimp only
    have hexp_val : (⟨1, 1000⟩ : RatQ).val = 1 / 1000 := by unfold RatQ.val; norm_num
    rw [hexp_val]
    set Δ : ℝ := 1 / 1000
    set X : ℝ := (N : ℝ) * Real.exp Δ / (M : ℝ)
    have hX_pos : 0 < X := div_pos (mul_pos hNR (Real.exp_pos Δ)) hMR
    have hsum_le : (1 / weightNormalizer .linear (N : ℝ)) * ∑ p ∈ P, swKernelMaj c N (M * p) ≤
        ∑ p ∈ P.filter (fun p => ((M * p : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp Δ),
          (2 * bQ.val / (N : ℝ)) * (((M * p : ℕ) : ℝ) / (N : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : 0 < M * p := Nat.mul_pos hM (hP p hp).1.pos
      have h1 := swKernelMaj_linear_le_simple hmode hN2 hLb hp_pos hK
      rw [hmode] at h1
      rwa [one_div_mul_eq_div]
    refine hsum_le.trans ?_
    set P' := P.filter (fun p => ((M * p : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp Δ)
    by_cases hne : P'.Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      have hp0' := Finset.mem_filter.mp hp0
      have hp0_gt : Real.exp tQ.val < (p0 : ℝ) := (hP p0 hp0'.1).2
      have hp0_le : (p0 : ℝ) ≤ X := by
        dsimp [X]; rw [le_div_iff₀ hMR, mul_comm]; push_cast at hp0'; exact hp0'.2
      have hX_gt : Real.exp tQ.val < X := hp0_gt.trans_le hp0_le
      have hu_ge : tQ.val ≤ Real.log X := by
        have := Real.log_lt_log (Real.exp_pos _) hX_gt; rw [Real.log_exp] at this; exact this.le
      have hsub : P' ⊆ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpr := (hP p hp'.1).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor ?_⟩, hpr⟩
        dsimp [X]; rw [le_div_iff₀ hMR, mul_comm]; push_cast at hp'; exact hp'.2
      have hrewrite : ∑ p ∈ P', (2 * bQ.val / (N : ℝ)) * (((M * p : ℕ) : ℝ) / (N : ℝ)) =
          (1 / (M : ℝ)) * bQ.val * (2 * ((1 / X ^ 2) * ∑ p ∈ P', (p : ℝ))) * Real.exp (2 * Δ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp [X]; push_cast
        have he2 : Real.exp (2 * Δ) = (Real.exp Δ) ^ 2 := by rw [two_mul, Real.exp_add, sq]
        rw [he2]; field_simp [hNR.ne', hMR.ne', (Real.exp_pos Δ).ne']
      rw [hrewrite]
      have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ)))
      have hpm := primeMomentCeiling22_sound hGRH ht ht8 hu_ge
      have hnpp_eq : normPrimePowerReal 1 (Real.log X) =
          (1 / X ^ 2) * ∑ p ∈ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime, (p : ℝ) := by
        unfold normPrimePowerReal
        rw [Real.exp_log hX_pos, show (1 + 1 : ℕ) = 2 by rfl]
        simp_rw [pow_one, Real.exp_nat_mul, Real.exp_log hX_pos]
        rw [one_div_mul_eq_div]
      have hceil : (1 / X ^ 2) * ∑ p ∈ P', (p : ℝ) ≤ (primeMomentCeiling22 tQ : ℝ) / (SW22 : ℝ) := by
        refine (mul_le_mul_of_nonneg_left hsub_sum (by positivity)).trans ?_
        rwa [← hnpp_eq]
      have hcast_m : ((2 * primeMomentCeiling22 tQ : ℤ) : ℝ) / (SW22 : ℝ) =
          2 * ((primeMomentCeiling22 tQ : ℝ) / (SW22 : ℝ)) := by push_cast; ring
      rw [hcast_m]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hceil (by norm_num)) (by positivity))
        (Real.exp_pos _).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have hpm_nn : (0 : ℝ) ≤ (primeMomentCeiling22 tQ : ℝ) / (SW22 : ℝ) := by
        have h1 := primeMomentCeiling22_sound hGRH ht ht8 le_rfl
        have hnn : 0 ≤ normPrimePowerReal 1 tQ.val := by
          unfold normPrimePowerReal; exact div_nonneg (Finset.sum_nonneg fun p _ => by positivity) (Real.exp_pos _).le
        exact hnn.trans h1
      have hcast_m : ((2 * primeMomentCeiling22 tQ : ℤ) : ℝ) / (SW22 : ℝ) =
          2 * ((primeMomentCeiling22 tQ : ℝ) / (SW22 : ℝ)) := by push_cast; ring
      rw [hcast_m]; positivity

/-! ## Section 3: `.double` Middle-Ramp Extra Mass (`dblMiddleRampMass18_sound`) -/

private lemma rampDown_mem_Icc (a w x : ℝ) : 0 ≤ rampDown a w x ∧ rampDown a w x ≤ 1 := by
  unfold rampDown
  split_ifs
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma trapezoidWindow_le_one (a b wa wb x : ℝ) : trapezoidWindow a b wa wb x ≤ 1 := by
  unfold trapezoidWindow rampUp
  have h1 := rampDown_mem_Icc (a - wa) wa x
  have h2 := rampDown_mem_Icc b wb x
  nlinarith only [h1.1, h1.2, h2.1, h2.2]

private lemma rampUp_eq_one_of_le {a w x : ℝ} (hw : 0 < w) (hx : a + w ≤ x) :
    rampUp a w x = 1 := by
  unfold rampUp rampDown
  simp only [hw, ↓reduceIte]
  have h0 : (a + w - x) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  rw [max_eq_left h0, min_eq_right zero_le_one, sub_zero]

private lemma rampDown_eq_one_of_le {a w x : ℝ} (hx : x ≤ a) : rampDown a w x = 1 := by
  unfold rampDown
  by_cases hw : 0 < w
  · simp only [hw, ↓reduceIte]
    have hge : 1 ≤ (a + w - x) / w := (one_le_div hw).mpr (by linarith)
    rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
  · simp only [hw, hx, ↓reduceIte]

private lemma trapezoid_sub_swRWeight_le {wR : EnvWin} {sp : QrCertSpec}
    (hrLo : wR.2.1.val = sp.rLo.val) (hrHi : wR.2.2.1.val = sp.rHi.val)
    (hwr_pos : 0 < wR.2.2.2.1.val ∧ 0 < wR.2.2.2.2.val)
    (htr : if sp.trans.isPos = true then wR.2.2.2.2.val = sp.trans.val else True)
    {N r : ℕ} (hr : r ∈ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val) :
    let d := trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
      if r ∈ swRPrimes N sp then swRWeight sp r else 0
    d ≤ (if Real.log (r : ℝ) ≤ wR.2.1.val then 1 else 0) +
        (if sp.trans.isPos = false ∧ wR.2.2.1.val < Real.log (r : ℝ) then 1 else 0) := by
  intro d
  have hrmem := (mem_swSharpPrimes_log_iff (N := N)).mp hr
  have htrap_le1 : trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) ≤ 1 :=
    trapezoidWindow_le_one _ _ _ _ _
  have hswR_nn : 0 ≤ (if r ∈ swRPrimes N sp then swRWeight sp r else 0) := by
    split_ifs
    · exact swRWeight_nonneg sp r
    · exact le_rfl
  by_cases h1 : Real.log (r : ℝ) ≤ wR.2.1.val
  · simp only [h1, ↓reduceIte]
    have hnn2 : (0 : ℝ) ≤ if sp.trans.isPos = false ∧ wR.2.2.1.val < Real.log (r : ℝ) then 1 else 0 := by
      split_ifs <;> norm_num
    linarith
  · push Not at h1
    simp only [not_le.mpr h1, ↓reduceIte, zero_add]
    by_cases h2 : Real.log (r : ℝ) ≤ wR.2.2.1.val
    · have hnot2 : ¬ (sp.trans.isPos = false ∧ wR.2.2.1.val < Real.log (r : ℝ)) := fun h => not_lt.mpr h2 h.2
      simp only [hnot2, ↓reduceIte]
      have hrin : r ∈ swRPrimes N sp := by
        unfold swRPrimes; rw [mem_swSharpPrimes_log_iff]
        refine ⟨hrmem.1, hrmem.2.1, by linarith, ?_⟩
        unfold effTransVal
        split_ifs with htp
        · have : 0 < sp.trans.val := by
            unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos htp) (Nat.cast_pos.mpr (RatQ.wf_of_isPos htp))
          linarith
        · linarith
      have hw1 : swRWeight sp r = 1 := by
        unfold swRWeight swTaperWeight effTransVal
        by_cases htp : sp.trans.isPos = true
        · have htp_pos : 0 < sp.trans.val := by
            unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos htp) (Nat.cast_pos.mpr (RatQ.wf_of_isPos htp))
          simp only [htp, htp_pos, ↓reduceIte]
          exact rampDown_eq_one_of_le (by linarith)
        · simp only [htp, Bool.false_eq_true, ↓reduceIte, lt_irrefl]
      dsimp only [d]; simp only [hrin, ↓reduceIte, hw1]; linarith
    · push Not at h2
      cases htp : sp.trans.isPos with
      | false => simp only [h2, and_self, ↓reduceIte]; linarith
      | true =>
        simp only [Bool.true_eq_false, false_and, ↓reduceIte]
        simp only [htp, ↓reduceIte] at htr
        have hrin : r ∈ swRPrimes N sp := by
          unfold swRPrimes; rw [mem_swSharpPrimes_log_iff]
          refine ⟨hrmem.1, hrmem.2.1, by linarith, ?_⟩
          unfold effTransVal; simp only [htp, ↓reduceIte]
          have := hrmem.2.2.2; linarith
        have htr_pos : 0 < sp.trans.val := by
          unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos htp) (Nat.cast_pos.mpr (RatQ.wf_of_isPos htp))
        have htrap_eq : trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) =
            swRWeight sp r := by
          unfold trapezoidWindow swRWeight swTaperWeight effTransVal
          simp only [htp, ↓reduceIte, htr_pos]
          have hup : rampUp (wR.2.1.val - wR.2.2.2.1.val) wR.2.2.2.1.val (Real.log (r : ℝ)) = 1 :=
            rampUp_eq_one_of_le hwr_pos.1 (by linarith)
          rw [hup, one_mul, hrHi, htr]
        dsimp only [d]; simp only [hrin, ↓reduceIte, htrap_eq, sub_self, le_rfl]

theorem dblMiddleRampMass18_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N : ℕ} {c : FiniteCellCert}
    {fd qi rIdx sIdx exHi : ℕ} {sp : QrCertSpec} {mp : ℕ}
    {wR wS : EnvWin} {ciR mdR ciS mdS : ℕ}
    (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hz4 : 4 * c.stepInv ≤ c.zBin)
    (hLb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hqr : (qrTreeOfChunk k).get qi = some (sp, mp))
    (hwR_get : envLookupBMax k rIdx = some (wR, ciR, mdR))
    (hwS_get : envLookupBMax k sIdx = some (wS, ciS, mdS))
    (hsp_pos : sp.qLo.isPos = true ∧ sp.qHi.isPos = true ∧ sp.rLo.isPos = true ∧ sp.rHi.isPos = true ∧
      sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true)
    (hwR_wf : wR.2.1.WF ∧ wR.2.2.1.WF ∧ wR.2.2.2.1.WF ∧ wR.2.2.2.2.WF)
    (hwS_wf : wS.2.1.WF ∧ wS.2.2.1.WF ∧ wS.2.2.2.1.WF ∧ wS.2.2.2.2.WF)
    (hwR_pos : checkWinPos wR = true)
    (hrLo_eq : ratEq wR.2.1 sp.rLo = true) (hrHi_eq : ratEq wR.2.2.1 sp.rHi = true)
    (htr_eq : if sp.trans.isPos = true then ratEq wR.2.2.2.2 sp.trans = true else True)
    (hfd : 0 < fd)
    (hz_le_qLo : ((⟨c.zBin, c.stepInv⟩ : RatQ).val) ≤ sp.qLo.val) (hqHi_le : sp.qHi.val ≤ 10000)
    (hrLo_sub_ge : (4 : ℝ) ≤ (wR.2.1.sub wR.2.2.2.1).val)
    (hrHi_add_le : (wR.2.2.1.add wR.2.2.2.2).val ≤ 10000)
    (hfl8 : (8 : ℝ) ≤ (wS.2.1.sub wS.2.2.2.1).val)
    (zs : ℝ) :
    famExtraPrincMass k c N zs sp (.double fd qi rIdx sIdx exHi) ≤
      (dblMiddleRampMass18 k c fd qi rIdx sIdx : ℝ) / (SW18 : ℝ) := by
  have hS22 := tm_SW22_pos
  have hS18 := SW18_real_pos
  set bQ : RatQ := ⟨c.bNum, c.bDen⟩
  set zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  set expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
  set top := bQ.add expansion
  set firstLong := wS.2.1.sub wS.2.2.2.1
  have hzQ_wf : zQ.WF := hsi
  have hzQ4 : 4 ≤ zQ.val := by
    dsimp [zQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hz4
  have hbQ_wf : bQ.WF := hbDen
  have hbQ_pos : 0 < bQ.val := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by lia : 1 < N))) hLb
  have hfl_wf : firstLong.WF := RatQ.sub_wf _ _
  have hsp_wf : sp.qLo.WF ∧ sp.qHi.WF ∧ sp.rLo.WF ∧ sp.rHi.WF :=
    ⟨RatQ.wf_of_isPos hsp_pos.1, RatQ.wf_of_isPos hsp_pos.2.1,
     RatQ.wf_of_isPos hsp_pos.2.2.1, RatQ.wf_of_isPos hsp_pos.2.2.2.1⟩
  have hrLo_v : wR.2.1.val = sp.rLo.val := ratEq_val hwR_wf.1 hsp_wf.2.2.1 hrLo_eq
  have hrHi_v : wR.2.2.1.val = sp.rHi.val := ratEq_val hwR_wf.2.1 hsp_wf.2.2.2 hrHi_eq
  have hwr_p : 0 < wR.2.2.2.1.val ∧ 0 < wR.2.2.2.2.val ∧ wR.2.1.val ≤ wR.2.2.1.val := by
    unfold checkWinPos at hwR_pos; simp only [Bool.and_eq_true] at hwR_pos
    refine ⟨?_, ?_, ?_⟩
    · unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos hwR_pos.1.2) (Nat.cast_pos.mpr hwR_wf.2.2.1)
    · unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos hwR_pos.2) (Nat.cast_pos.mpr hwR_wf.2.2.2)
    · exact (RatQ.le_iff hwR_wf.1 hwR_wf.2.1).mp hwR_pos.1.1.2
  have htr_v : if sp.trans.isPos = true then wR.2.2.2.2.val = sp.trans.val else True := by
    split_ifs with htp
    simp only [htp, ↓reduceIte] at htr_eq
    exact ratEq_val hwR_wf.2.2.2 (RatQ.wf_of_isPos htp) htr_eq
  unfold famExtraPrincMass dblMiddleRampMass18
  simp only [hqr, hwR_get, hwS_get]
  set moment22 : ℤ := match c.mode with
    | .quad => 6 * betaMomentUpper18 firstLong bQ 0 * 10000
    | .linear => 2 * primeMomentCeiling22 firstLong
  set st2Cond := (!sp.trans.isPos && RatQ.lt wR.2.2.1 ((top.sub sp.qLo).sub firstLong))
  set st1 := harmonicsHi22 (wR.2.1.sub wR.2.2.2.1) wR.2.1
  set st2 := if st2Cond = true then harmonicsHi22 wR.2.2.1 (wR.2.2.1.add wR.2.2.2.2) else 0
  set qm22 := harmonicsHi22 sp.qLo sp.qHi
  set raw22 := ceilDiv (mulHi22 qm22 (st1 + st2)) (fd : ℤ)
  set b22 := ceilDiv (bQ.num * SW22) (bQ.den : ℤ)
  set zrec22 := expNegHi22 zQ.num.toNat zQ.den
  set removal22 := if bleInt SW22 (2 * zrec22) then SW22 * 10 else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
  set exp2_22 := ceilDiv (expPosHi28 (2 * expansion.num.toNat) expansion.den) 1000000
  have hexp_wf : expansion.WF := by dsimp [expansion]; cases c.mode <;> unfold RatQ.WF <;> decide
  have htop_wf : top.WF := RatQ.add_wf _ _
  have htop_val : top.val = bQ.val + expansion.val := RatQ.add_val hbQ_wf hexp_wf
  have hfl_val : firstLong.val = wS.2.1.val - wS.2.2.2.1.val := RatQ.sub_val hwS_wf.1 hwS_wf.2.2.1
  have hLbQ : Real.log (N : ℝ) ≤ bQ.val := hLb
  have hmom_nn : (0 : ℝ) ≤ (moment22 : ℝ) / (SW22 : ℝ) := by
    have h0 := innerPrimeSum_le_moment22 hGRH hN2 (M := 1) (by decide) hLb hK hfl_wf hfl8 (P := ∅) (by simp)
    simp only [Finset.sum_empty, mul_zero] at h0
    change 0 ≤ (1 / ((1 : ℕ) : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) at h0
    rw [Nat.cast_one] at h0
    have hepos : 0 < (1 / (1 : ℝ)) * bQ.val * Real.exp (2 * expansion.val) := by positivity
    have hrew : (1 / (1 : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) =
        ((1 / (1 : ℝ)) * bQ.val * Real.exp (2 * expansion.val)) * ((moment22 : ℝ) / (SW22 : ℝ)) := by ring
    rw [hrew] at h0
    exact nonneg_of_mul_nonneg_right h0 hepos
  have hrem_ge1 : (1 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by
    obtain ⟨q0, hq0⟩ : ∃ q : ℕ, Real.exp zQ.val < (q : ℝ) :=
      ⟨Nat.floor (Real.exp zQ.val) + 1, by push_cast; exact Nat.lt_floor_add_one _⟩
    exact (tm_removal22_sound hzQ_wf hzQ4 zs hq0).2
  have hsumI_nn : 0 ≤ sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
      if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0 := by
    have h1 : 0 ≤ sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val :=
      Finset.sum_nonneg fun p _ => by positivity
    have h2 : 0 ≤ if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0 := by
      split_ifs; · exact Finset.sum_nonneg fun p _ => by positivity
      · exact le_rfl
    linarith
  have htriple_le :
      (1 / ((fd : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp,
          ∑ r ∈ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val,
            ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
              qRemoval zs q *
                (trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
                  if r ∈ swRPrimes N sp then swRWeight sp r else 0) *
                famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s) ≤
      ((1 / (fd : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
          (sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
           if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0))) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
    have hfamS_eq : famSSet k N (.double fd qi rIdx sIdx exHi) =
        swTrapPrimes N wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val := by
      unfold famSSet fwSWinIdx; simp [hwS_get]
    have hfamS_w : ∀ s, famSWeight k (.double fd qi rIdx sIdx exHi) s ≤ 1 := by
      intro s; unfold famSWeight fwSWinIdx; simp only [hwS_get]
      exact trapezoidWindow_le_one _ _ _ _ _
    have hS_primes : ∀ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
        s.Prime ∧ Real.exp firstLong.val < (s : ℝ) := by
      intro s hs; rw [hfamS_eq] at hs
      have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp hs
      refine ⟨hsm.1, ?_⟩
      rw [hfl_val]; exact (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp hsm.2.2.1
    have hsplit_W :
        (1 / ((fd : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val,
            ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
              qRemoval zs q *
                (trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
                  if r ∈ swRPrimes N sp then swRWeight sp r else 0) *
                famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s) =
        (1 / (fd : ℝ)) *
          ∑ q ∈ famQSet N sp, qRemoval zs q *
            ∑ r ∈ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val,
              (trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
                if r ∈ swRPrimes N sp then swRWeight sp r else 0) *
              ((1 / weightNormalizer c.mode (N : ℝ)) *
                ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
                  famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s)) := by
      rw [← one_div_mul_one_div, mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit_W]
    have hq_bound : ∀ q ∈ famQSet N sp,
        qRemoval zs q *
          ∑ r ∈ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val,
            (trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
              if r ∈ swRPrimes N sp then swRWeight sp r else 0) *
            ((1 / weightNormalizer c.mode (N : ℝ)) *
              ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
                famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s)) ≤
        (1 / (q : ℝ)) *
          ((sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
            if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0) *
           bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)) := by
      intro q hq
      have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
      have hq_gt_z : Real.exp zQ.val < (q : ℝ) :=
        (Real.exp_le_exp.mpr hz_le_qLo).trans_lt ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hqm.1.pos)).mp hqm.2.2.1)
      have hq_ge3 : 3 ≤ q := by
        have hq54 : (54 : ℝ) < (q : ℝ) := (exp4_ge_54.trans (Real.exp_le_exp.mpr hzQ4)).trans_lt hq_gt_z
        exact_mod_cast (by linarith : (3 : ℝ) ≤ (q : ℝ))
      have hqR_nn : 0 ≤ qRemoval zs q := qRemoval_nonneg zs hq_ge3
      have hqR_le : qRemoval zs q ≤ (removal22 : ℝ) / (SW22 : ℝ) :=
        (tm_removal22_sound hzQ_wf hzQ4 zs hq_gt_z).1
      set S_r := swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val
      have hr_term : ∀ r ∈ S_r,
          (trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
            if r ∈ swRPrimes N sp then swRWeight sp r else 0) *
          ((1 / weightNormalizer c.mode (N : ℝ)) *
            ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
              famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s)) ≤
          ((if Real.log (r : ℝ) ≤ wR.2.1.val then (1 : ℝ) / (r : ℝ) else 0) +
           (if st2Cond = true ∧ wR.2.2.1.val < Real.log (r : ℝ) then (1 : ℝ) / (r : ℝ) else 0)) *
          ((1 / (q : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)) := by
        intro r hr
        have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
        have hWpos : 0 < weightNormalizer c.mode (N : ℝ) :=
          weightNormalizer_pos c.mode (Nat.cast_pos.mpr (by lia))
        have hS_nn : 0 ≤ (1 / weightNormalizer c.mode (N : ℝ)) *
            ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
              famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs =>
            mul_nonneg (famSWeight_nonneg k _ s)
              (swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hrm.1.pos) (hS_primes s hs).1.pos) hH hK))
        have hS_le : (1 / weightNormalizer c.mode (N : ℝ)) *
            ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
              famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s) ≤
            (1 / (r : ℝ)) * ((1 / (q : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)) := by
          have hdrop : ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
                famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s) ≤
              ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi), swKernelMaj c N ((q * r) * s) :=
            Finset.sum_le_sum fun s hs =>
              mul_le_of_le_one_left (swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hrm.1.pos) (hS_primes s hs).1.pos) hH hK)
                (hfamS_w s)
          have hmom := innerPrimeSum_le_moment22 hGRH hN2 (Nat.mul_pos hqm.1.pos hrm.1.pos) hLb hK hfl_wf hfl8 hS_primes
          change _ ≤ (1 / ((q * r : ℕ) : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) at hmom
          refine (mul_le_mul_of_nonneg_left hdrop (by positivity)).trans (hmom.trans (le_of_eq ?_))
          push_cast; field_simp [(Nat.cast_pos.mpr hqm.1.pos).ne', (Nat.cast_pos.mpr hrm.1.pos).ne']
        have hdiff := trapezoid_sub_swRWeight_le hrLo_v hrHi_v ⟨hwr_p.1, hwr_p.2.1⟩ htr_v hr
        by_cases hkill : sp.trans.isPos = false ∧ wR.2.2.1.val < Real.log (r : ℝ) ∧ st2Cond = false
        · have hnotlt : ¬ RatQ.lt wR.2.2.1 ((top.sub sp.qLo).sub firstLong) = true := by
            intro hlt; dsimp [st2Cond] at hkill; simp [hkill.1, hlt] at hkill
          have hge_top : ((top.sub sp.qLo).sub firstLong).val ≤ wR.2.2.1.val := by
            by_contra hlt; push Not at hlt
            have htwf : ((top.sub sp.qLo).sub firstLong).WF := RatQ.sub_wf _ _
            exact hnotlt ((RatQ.lt_iff hwR_wf.2.1 htwf).mpr hlt)
          rw [RatQ.sub_val (RatQ.sub_wf _ _) hfl_wf, RatQ.sub_val htop_wf hsp_wf.1, htop_val] at hge_top
          have hS_zero : ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
              famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s) = 0 := by
            refine Finset.sum_eq_zero fun s hs => ?_
            have hsp' := hS_primes s hs
            have hlogs : firstLong.val < Real.log (s : ℝ) :=
              (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsp'.1.pos)).mpr hsp'.2
            have hqrs_gt : (N : ℝ) * Real.exp (match c.mode with | .quad => 0 | .linear => (1 / 1000 : ℝ)) <
                ((q * r * s : ℕ) : ℝ) := by
              have hexp_eq : (match c.mode with | .quad => (0 : ℝ) | .linear => 1 / 1000) = expansion.val := by
                dsimp [expansion]; cases c.mode <;> unfold RatQ.val <;> norm_num
              rw [hexp_eq, ← Real.exp_log (Nat.cast_pos.mpr (by lia : 0 < N)), ← Real.exp_add]
              have hsum_log : Real.log (N : ℝ) + expansion.val < Real.log ((q * r * s : ℕ) : ℝ) := by
                have hqrs_log : Real.log ((q * r * s : ℕ) : ℝ) = Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) := by
                  push_cast
                  rw [Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr hqm.1.ne_zero) (Nat.cast_ne_zero.mpr hrm.1.ne_zero))
                        (Nat.cast_ne_zero.mpr hsp'.1.ne_zero),
                      Real.log_mul (Nat.cast_ne_zero.mpr hqm.1.ne_zero) (Nat.cast_ne_zero.mpr hrm.1.ne_zero)]
                rw [hqrs_log]; linarith [hLbQ, hqm.2.2.1, hkill.2.1, hlogs, hge_top]
              exact (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hqm.1.pos hrm.1.pos) hsp'.1.pos))).mp hsum_log
            rw [swKernelMaj_eq_zero_of_gt_top hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hrm.1.pos) hsp'.1.pos) hK hH hqrs_gt, mul_zero]
          rw [hS_zero, mul_zero, mul_zero]
          have h1 : (0 : ℝ) ≤ (if Real.log (r : ℝ) ≤ wR.2.1.val then (1 : ℝ) / (r : ℝ) else 0) +
              (if st2Cond = true ∧ wR.2.2.1.val < Real.log (r : ℝ) then (1 : ℝ) / (r : ℝ) else 0) := by
            split_ifs <;> positivity
          exact mul_nonneg h1 (by positivity)
        · have hdiff' : (trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
              if r ∈ swRPrimes N sp then swRWeight sp r else 0) ≤
              (if Real.log (r : ℝ) ≤ wR.2.1.val then (1 : ℝ) else 0) +
              (if st2Cond = true ∧ wR.2.2.1.val < Real.log (r : ℝ) then (1 : ℝ) else 0) := by
            refine hdiff.trans ?_
            have : (if sp.trans.isPos = false ∧ wR.2.2.1.val < Real.log (r : ℝ) then (1 : ℝ) else 0) ≤
                (if st2Cond = true ∧ wR.2.2.1.val < Real.log (r : ℝ) then (1 : ℝ) else 0) := by
              split_ifs with hA hB
              · exact le_rfl
              · exfalso
                have hstF : st2Cond = false := by cases h1 : st2Cond <;> simp_all
                exact hkill ⟨hA.1, hA.2, hstF⟩
              · norm_num
              · exact le_rfl
            linarith
          have h1 := mul_le_mul_of_nonneg_right hdiff' hS_nn
          have h2 : ((if Real.log (r : ℝ) ≤ wR.2.1.val then (1 : ℝ) else 0) +
              (if st2Cond = true ∧ wR.2.2.1.val < Real.log (r : ℝ) then (1 : ℝ) else 0)) *
              ((1 / weightNormalizer c.mode (N : ℝ)) *
                ∑ s ∈ famSSet k N (.double fd qi rIdx sIdx exHi),
                  famSWeight k (.double fd qi rIdx sIdx exHi) s * swKernelMaj c N (q * r * s)) ≤
              ((if Real.log (r : ℝ) ≤ wR.2.1.val then (1 : ℝ) else 0) +
               (if st2Cond = true ∧ wR.2.2.1.val < Real.log (r : ℝ) then (1 : ℝ) else 0)) *
              ((1 / (r : ℝ)) * ((1 / (q : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val))) :=
            mul_le_mul_of_nonneg_left hS_le (by split_ifs <;> norm_num)
          refine (h1.trans h2).trans (le_of_eq ?_)
          split_ifs <;> ring
      have hr_sum_le : ∑ r ∈ S_r,
            ((if Real.log (r : ℝ) ≤ wR.2.1.val then (1 : ℝ) / (r : ℝ) else 0) +
             (if st2Cond = true ∧ wR.2.2.1.val < Real.log (r : ℝ) then (1 : ℝ) / (r : ℝ) else 0)) ≤
          sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
            if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0 := by
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ ?_
        · rw [← Finset.sum_filter]
          refine sum_inv_le_sumInvPrimesIoc fun r hr => ?_
          have hr' := Finset.mem_filter.mp hr
          have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr'.1
          exact ⟨hrm.1, hrm.2.2.1, hr'.2⟩
        · by_cases hst : st2Cond = true
          · simp only [hst, true_and, ↓reduceIte, ← Finset.sum_filter]
            refine sum_inv_le_sumInvPrimesIoc fun r hr => ?_
            have hr' := Finset.mem_filter.mp hr
            have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr'.1
            exact ⟨hrm.1, hr'.2, hrm.2.2.2⟩
          · simp only [hst, Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
      have hsr1 := Finset.sum_le_sum hr_term
      rw [← Finset.sum_mul] at hsr1
      have hsr := hsr1.trans (mul_le_mul_of_nonneg_right hr_sum_le (by positivity))
      have h1 := mul_le_mul_of_nonneg_left hsr hqR_nn
      have h2 := mul_le_mul_of_nonneg_right hqR_le (show 0 ≤ (sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
          if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0) *
          ((1 / (q : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)) by positivity)
      exact (h1.trans h2).trans (le_of_eq (by
        set I := sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
          if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0
        ring))
    have hq_sum_le : ∑ q ∈ famQSet N sp, (1 : ℝ) / (q : ℝ) ≤ sumInvPrimesIoc sp.qLo.val sp.qHi.val := by
      refine sum_inv_le_sumInvPrimesIoc fun q hq => ?_
      have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
      exact ⟨hqm.1, hqm.2.2.1, hqm.2.2.2⟩
    have hrem_nn : (0 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by linarith
    have htot1 := Finset.sum_le_sum hq_bound
    rw [← Finset.sum_mul] at htot1
    have htot := htot1.trans (mul_le_mul_of_nonneg_right hq_sum_le (by positivity))
    exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans (le_of_eq (by
      set I := sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
        if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0
      ring))
  -- Step 2: Integer rounding chain matching `dblMiddleRampMass18`
  refine htriple_le.trans ?_
  have hsumQ_nn : 0 ≤ sumInvPrimesIoc sp.qLo.val sp.qHi.val := Finset.sum_nonneg fun p _ => by positivity
  have hqm := tm_sum_inv_primes_Ioc_le_harmonicsHi22 hGRH hsp_wf.1 hsp_wf.2.1 (by linarith) hqHi_le
  have hst1_wf : (wR.2.1.sub wR.2.2.2.1).WF := RatQ.sub_wf _ _
  have hst1_val : (wR.2.1.sub wR.2.2.2.1).val = wR.2.1.val - wR.2.2.2.1.val := RatQ.sub_val hwR_wf.1 hwR_wf.2.2.1
  have hwR_le10k : wR.2.1.val ≤ 10000 := by
    have ha := RatQ.add_val hwR_wf.2.1 hwR_wf.2.2.2; linarith [hwr_p.2.1, hwr_p.2.2, hrHi_add_le]
  have hst1 := tm_sum_inv_primes_Ioc_le_harmonicsHi22 hGRH hst1_wf hwR_wf.1 (by linarith) hwR_le10k
  rw [hst1_val] at hst1
  have hst2_le : (if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0) ≤
      (st2 : ℝ) / (SW22 : ℝ) := by
    dsimp [st2]; split_ifs with hst
    · have hadd_wf : (wR.2.2.1.add wR.2.2.2.2).WF := RatQ.add_wf _ _
      have hadd_val : (wR.2.2.1.add wR.2.2.2.2).val = wR.2.2.1.val + wR.2.2.2.2.val := RatQ.add_val hwR_wf.2.1 hwR_wf.2.2.2
      have h := tm_sum_inv_primes_Ioc_le_harmonicsHi22 hGRH hwR_wf.2.1 hadd_wf (by linarith) hrHi_add_le
      rw [hadd_val] at h; exact h.1
    · simp
  have hraw_le : (1 / (fd : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
        (sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
         if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0)) ≤
      (raw22 : ℝ) / (SW22 : ℝ) := by
    have hst12 : sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
        (if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0) ≤
        ((st1 + st2 : ℤ) : ℝ) / (SW22 : ℝ) := by
      rw [Int.cast_add, add_div]; linarith [hst1.1, hst2_le]
    have hprod := mulHi22_sound hsumQ_nn hsumI_nn hqm.1 hst12
    have hfd_pos : (0 : ℝ) < (fd : ℝ) := Nat.cast_pos.mpr hfd
    have h1 : (1 / (fd : ℝ)) * ((mulHi22 qm22 (st1 + st2) : ℝ) / (SW22 : ℝ)) ≤ (raw22 : ℝ) / (SW22 : ℝ) := by
      dsimp [raw22]
      have hc := tm_div_le_ceilDiv (mulHi22 qm22 (st1 + st2)) (by exact_mod_cast hfd : (0 : ℤ) < (fd : ℤ))
      have hc' := div_le_div_of_nonneg_right hc hS22.le
      push_cast at hc'
      refine le_trans (le_of_eq ?_) hc'; ring
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans h1
  have hb22_le : bQ.val ≤ (b22 : ℝ) / (SW22 : ℝ) := by
    dsimp [b22, bQ]; unfold RatQ.val; dsimp only
    have hc := tm_div_le_ceilDiv ((c.bNum : ℤ) * SW22) (by exact_mod_cast hbDen : (0 : ℤ) < (c.bDen : ℤ))
    have hc' := div_le_div_of_nonneg_right hc hS22.le
    push_cast at hc'
    refine le_trans (le_of_eq ?_) hc'; push_cast; field_simp [hS22.ne', (Nat.cast_pos.mpr hbDen).ne']
  have hraw_nn : (0 : ℝ) ≤ (1 / (fd : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
      (sumInvPrimesIoc (wR.2.1.val - wR.2.2.2.1.val) wR.2.1.val +
       if st2Cond = true then sumInvPrimesIoc wR.2.2.1.val (wR.2.2.1.val + wR.2.2.2.2.val) else 0)) :=
    mul_nonneg (by positivity) (mul_nonneg hsumQ_nn hsumI_nn)
  have hrem_nn : (0 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by linarith
  have hstep1 := mulHi22_sound hraw_nn hbQ_pos.le hraw_le hb22_le
  have hstep2 := mulHi22_sound (mul_nonneg hraw_nn hbQ_pos.le) hmom_nn hstep1 le_rfl
  have hstep3 := mulHi22_sound (mul_nonneg (mul_nonneg hraw_nn hbQ_pos.le) hmom_nn) hrem_nn hstep2 le_rfl
  have hexp2_le : Real.exp (2 * expansion.val) ≤ (exp2_22 : ℝ) / (SW22 : ℝ) := tm_exp2_22_sound c.mode
  have hstep4 := mulHi22_sound (mul_nonneg (mul_nonneg (mul_nonneg hraw_nn hbQ_pos.le) hmom_nn) hrem_nn)
    (Real.exp_pos _).le hstep3 hexp2_le
  have hfinal : (mulHi22 (mulHi22 (mulHi22 (mulHi22 raw22 b22) moment22) removal22) exp2_22 : ℝ) / (SW22 : ℝ) ≤
      (ceilDiv (mulHi22 (mulHi22 (mulHi22 (mulHi22 raw22 b22) moment22) removal22) exp2_22) 10000 : ℝ) / (SW18 : ℝ) := by
    have hc := tm_div_le_ceilDiv (mulHi22 (mulHi22 (mulHi22 (mulHi22 raw22 b22) moment22) removal22) exp2_22) (by decide : (0 : ℤ) < 10000)
    have hc' := div_le_div_of_nonneg_right hc hS18.le
    have hSW : (SW22 : ℝ) = (10000 : ℝ) * (SW18 : ℝ) := by norm_num [SW22, SW18]
    rw [hSW, ← div_div]; push_cast at hc'; exact hc'
  exact hstep4.trans hfinal

/-- Complete `.double` extra-mass discharge matching `GroupSmoothedMassHyp.dbl_extra_le`. -/
theorem dblMiddleRampMass18_extra_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {fd qi rIdx sIdx exHi : ℕ} {sp : QrCertSpec} {mp : ℕ}
    {wR wS : EnvWin} {ciR mdR ciS mdS : ℕ}
    (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hz4 : 4 * c.stepInv ≤ c.zBin)
    (hLb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hqr : (qrTreeOfChunk k).get qi = some (sp, mp))
    (hwR_get : envLookupBMax k rIdx = some (wR, ciR, mdR))
    (hwS_get : envLookupBMax k sIdx = some (wS, ciS, mdS))
    (hsp_pos : sp.qLo.isPos = true ∧ sp.qHi.isPos = true ∧ sp.rLo.isPos = true ∧ sp.rHi.isPos = true ∧
      sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true)
    (hwR_wf : wR.2.1.WF ∧ wR.2.2.1.WF ∧ wR.2.2.2.1.WF ∧ wR.2.2.2.2.WF)
    (hwS_wf : wS.2.1.WF ∧ wS.2.2.1.WF ∧ wS.2.2.2.1.WF ∧ wS.2.2.2.2.WF)
    (hwR_pos : checkWinPos wR = true)
    (hrLo_eq : ratEq wR.2.1 sp.rLo = true) (hrHi_eq : ratEq wR.2.2.1 sp.rHi = true)
    (htr_eq : if sp.trans.isPos = true then ratEq wR.2.2.2.2 sp.trans = true else True)
    (hfd : 0 < fd)
    (hz_le_qLo : ((⟨c.zBin, c.stepInv⟩ : RatQ).val) ≤ sp.qLo.val) (hqHi_le : sp.qHi.val ≤ 10000)
    (hrLo_sub_ge : (4 : ℝ) ≤ (wR.2.1.sub wR.2.2.2.1).val)
    (hrHi_add_le : (wR.2.2.1.add wR.2.2.2.2).val ≤ 10000)
    (hfl8 : (8 : ℝ) ≤ (wS.2.1.sub wS.2.2.2.1).val)
    (hvr_nn : 0 ≤ g.volumeRatioHi) (hgap_nn : 0 ≤ g.sieveGapHi)
    (hle_ex : SwSci18.le18ScaleHi
      (mulHi18 (dblMiddleRampMass18 k c fd qi rIdx sIdx)
        (mulHi18 (g.volumeRatioHi * SW18_TO_10) (SW18 + g.sieveGapHi * SW18_TO_10))) exHi = true)
    (zs : ℝ) :
    famExtraPrincMass k c N zs sp (.double fd qi rIdx sIdx exHi) *
      (((g.volumeRatioHi : ℝ) / (SCALE : ℝ)) * (1 + (g.sieveGapHi : ℝ) / (SCALE : ℝ))) ≤
      (exHi : ℝ) / (SCALE : ℝ) := by
  have hraw := dblMiddleRampMass18_sound (exHi := exHi) hGRH hN2 hsi hbDen hz4 hLb hH hK hqr hwR_get hwS_get
    hsp_pos hwR_wf hwS_wf hwR_pos hrLo_eq hrHi_eq htr_eq hfd hz_le_qLo hqHi_le hrLo_sub_ge hrHi_add_le hfl8 zs
  have hSW : (SW18 : ℝ) = (SW18_TO_10 : ℝ) * (SCALE : ℝ) := by norm_num [SW18, SW18_TO_10, SCALE]
  have hvr_eq : (g.volumeRatioHi : ℝ) / (SCALE : ℝ) = ((g.volumeRatioHi * SW18_TO_10 : ℤ) : ℝ) / (SW18 : ℝ) := by
    push_cast; rw [hSW]; field_simp [tm_SCALE_pos.ne', (by norm_num [SW18_TO_10] : (SW18_TO_10 : ℝ) ≠ 0)]
  have hgap_eq : 1 + (g.sieveGapHi : ℝ) / (SCALE : ℝ) = ((SW18 + g.sieveGapHi * SW18_TO_10 : ℤ) : ℝ) / (SW18 : ℝ) := by
    push_cast; rw [hSW]; field_simp [tm_SCALE_pos.ne', (by norm_num [SW18_TO_10] : (SW18_TO_10 : ℝ) ≠ 0)]
  have hvr0 : 0 ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hvr_nn) tm_SCALE_pos.le
  have hgap0 : 0 ≤ 1 + (g.sieveGapHi : ℝ) / (SCALE : ℝ) := by
    have : 0 ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hgap_nn) tm_SCALE_pos.le
    linarith
  have hpm := tm_mulHi18_sound hvr0 hgap0 (le_of_eq hvr_eq) (le_of_eq hgap_eq)
  have hpm_nn : 0 ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) * (1 + (g.sieveGapHi : ℝ) / (SCALE : ℝ)) :=
    mul_nonneg hvr0 hgap0
  have hraw_nn : 0 ≤ (dblMiddleRampMass18 k c fd qi rIdx sIdx : ℝ) / (SW18 : ℝ) := by
    -- Wait: `famExtraPrincMass` could be `≤ 0` if `d < 0`, so just use `mul_le_mul_of_nonneg_right` directly!
    -- Even better: `dblMiddleRampMass18 ≥ 0` because `raw22 ≥ 0, b22 ≥ 0, moment22 ≥ 0, removal22 ≥ 0, exp2_22 ≥ 0`!
    -- Actually `hraw` is bounded by `m18raw`, so if `famExtra ≤ 0` then `famExtra * pm ≤ 0 ≤ exHi / SCALE`!
    by_cases hneg : 0 ≤ (dblMiddleRampMass18 k c fd qi rIdx sIdx : ℝ) / (SW18 : ℝ)
    · exact hneg
    · push Not at hneg
      have h1 : famExtraPrincMass k c N zs sp (.double fd qi rIdx sIdx exHi) ≤ 0 := hraw.trans hneg.le
      -- Wait: can `dblMiddleRampMass18` ever be negative? No, we don't even need `hraw_nn` if we split on `0 ≤ famExtraPrincMass`!
      exfalso
      -- Prove directly `0 ≤ m18raw`? No, check below without `hraw_nn`!
      exact absurd hneg (not_lt.mpr (by
        -- actually `famExtraPrincMass` is nonneg, or we can check `0 ≤ m18raw` in 1 line:
        have hex0 : 0 ≤ famExtraPrincMass k c N zs sp (.double fd qi rIdx sIdx exHi) := by
          unfold famExtraPrincMass; simp only [hwR_get]
          have hWpos : 0 < weightNormalizer c.mode (N : ℝ) :=
            weightNormalizer_pos c.mode (Nat.cast_pos.mpr (by lia : 0 < N))
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs => ?_)
          have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
          have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
          have hsm : s.Prime := by
            unfold famSSet fwSWinIdx at hs; simp only [hwS_get] at hs
            exact ((mem_swSharpPrimes_log_iff (N := N)).mp hs).1
          have hq3 : 3 ≤ q := by
            have hzQ4 : 4 ≤ ((⟨c.zBin, c.stepInv⟩ : RatQ).val) := by
              unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hz4
            have hq_gt : Real.exp 4 < (q : ℝ) :=
              (Real.exp_le_exp.mpr (hzQ4.trans hz_le_qLo)).trans_lt
                ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hqm.1.pos)).mp hqm.2.2.1)
            have hq54 : (54 : ℝ) < (q : ℝ) := exp4_ge_54.trans_lt hq_gt
            exact_mod_cast (by linarith : (3 : ℝ) ≤ (q : ℝ))
          have hdiff_nn : 0 ≤ trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
              if r ∈ swRPrimes N sp then swRWeight sp r else 0 := by
            split_ifs with hrin
            · have hrLo_v : wR.2.1.val = sp.rLo.val := ratEq_val hwR_wf.1 (RatQ.wf_of_isPos hsp_pos.2.2.1) hrLo_eq
              have hrHi_v : wR.2.2.1.val = sp.rHi.val := ratEq_val hwR_wf.2.1 (RatQ.wf_of_isPos hsp_pos.2.2.2.1) hrHi_eq
              have hwr_p : 0 < wR.2.2.2.1.val ∧ 0 < wR.2.2.2.2.val := by
                unfold checkWinPos at hwR_pos; simp only [Bool.and_eq_true] at hwR_pos
                exact ⟨by unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos hwR_pos.1.2) (Nat.cast_pos.mpr hwR_wf.2.2.1),
                       by unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos hwR_pos.2) (Nat.cast_pos.mpr hwR_wf.2.2.2)⟩
              have hr_in := (mem_swSharpPrimes_log_iff (N := N)).mp hrin
              have hup : rampUp (wR.2.1.val - wR.2.2.2.1.val) wR.2.2.2.1.val (Real.log (r : ℝ)) = 1 :=
                rampUp_eq_one_of_le hwr_p.1 (by linarith [hr_in.2.2.1])
              unfold trapezoidWindow; rw [hup, one_mul, hrHi_v]
              unfold swRWeight swTaperWeight effTransVal
              by_cases htp : sp.trans.isPos = true
              · simp only [htp, ↓reduceIte] at htr_eq ⊢
                have htv : wR.2.2.2.2.val = sp.trans.val := ratEq_val hwR_wf.2.2.2 (RatQ.wf_of_isPos htp) htr_eq
                have htp_pos : 0 < sp.trans.val := by
                  unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos htp) (Nat.cast_pos.mpr (RatQ.wf_of_isPos htp))
                simp only [htp_pos, ↓reduceIte, htv, sub_self, le_rfl]
              · simp only [htp, Bool.false_eq_true, ↓reduceIte, lt_irrefl]
                have hle_rHi : Real.log (r : ℝ) ≤ sp.rHi.val := by
                  have := hr_in.2.2.2; unfold effTransVal at this; simp [htp] at this; exact this
                rw [rampDown_eq_one_of_le hle_rHi, sub_self]
            · rw [sub_zero]; exact trapezoidWindow_nonneg _ _ _ _ _
          exact mul_nonneg (mul_nonneg (mul_nonneg (qRemoval_nonneg zs hq3) hdiff_nn) (famSWeight_nonneg k _ s))
            (swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hrm.1.pos) hsm.pos) hH hK)
        exact hex0.trans hraw))
  have hmul_18 : famExtraPrincMass k c N zs sp (.double fd qi rIdx sIdx exHi) *
        (((g.volumeRatioHi : ℝ) / (SCALE : ℝ)) * (1 + (g.sieveGapHi : ℝ) / (SCALE : ℝ))) ≤
      (mulHi18 (dblMiddleRampMass18 k c fd qi rIdx sIdx)
        (mulHi18 (g.volumeRatioHi * SW18_TO_10) (SW18 + g.sieveGapHi * SW18_TO_10)) : ℝ) / (SW18 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hraw hpm_nn
    have h2 := tm_mulHi18_sound hraw_nn hpm_nn le_rfl hpm
    exact h1.trans h2
  exact hmul_18.trans (tm_le18ScaleHi_sound hle_ex)

/-! ## Section 4: Repeated-Prime Diagonals Bound (`repeats22_sound`) -/

private lemma sum_inv_sq_Ioc_le {a M : ℕ} (ha : 1 ≤ a) :
    ∑ n ∈ Finset.Ioc a M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  have hterm : ∀ n ∈ Finset.Ioc a M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; lia
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 0 < n)
    have hn1R : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < n - 1)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by lia)]; simp
    rw [hsub, div_sub_div _ _ (by linarith) hnR.ne', one_mul, mul_one,
        div_le_div_iff₀ (sq_pos_of_pos hnR) (mul_pos (by linarith) hnR)]
    nlinarith only [hnR]
  refine (Finset.sum_le_sum hterm).trans ?_
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_Ioc_succ_top ham]
      have htele : ∀ k : ℕ, a ≤ k →
          ∑ n ∈ Finset.Ioc a k, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 / (a : ℝ) - 1 / (k : ℝ) := by
        intro k hk; induction k with
        | zero => lia
        | succ k' ihk =>
          by_cases hak : a ≤ k'
          · rw [Finset.sum_Ioc_succ_top hak, ihk hak, Nat.add_sub_cancel]; ring
          · have : a = k' + 1 := by lia
            subst this; simp
      rw [htele m ham, Nat.add_sub_cancel]
      have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have hemp : Finset.Ioc a (m + 1) = ∅ := Finset.Ioc_eq_empty (by lia)
      rw [hemp, Finset.sum_empty]; positivity

theorem sum_inv_sq_primes_gt_le {Y : ℝ} (hY : 2 ≤ Y) (M : ℕ) :
    ∑ p ∈ (Finset.Ioc (Nat.floor Y) M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (Y - 1) := by
  have ha1 : 1 ≤ Nat.floor Y := Nat.le_floor (by norm_num; linarith)
  have hsub : ∑ p ∈ (Finset.Ioc (Nat.floor Y) M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Ioc (Nat.floor Y) M, (1 : ℝ) / (n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => by positivity)
  refine hsub.trans ((sum_inv_sq_Ioc_le ha1).trans ?_)
  have hlt : Y - 1 < (Nat.floor Y : ℝ) := by linarith [Nat.lt_floor_add_one Y]
  exact one_div_le_one_div_of_le (by linarith) hlt.le

private lemma repeat_inner_prime_sum_le {c : FiniteCellCert} {N p : ℕ} {b : ℝ}
    (hN2 : 2 ≤ N) (hp : 2 ≤ p) (hLb : Real.log (N : ℝ) ≤ b)
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) :
    let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
    let coeff : ℝ := match c.mode with | .quad => 3 / 2 | .linear => 2
    (1 / weightNormalizer c.mode (N : ℝ)) * ∑ t ∈ T, swKernelMaj c N (t * p ^ 2) ≤
      coeff * b * Real.exp (2 * expansion.val) / (p : ℝ) ^ 2 := by
  intro expansion coeff
  have hN : 0 < N := by lia
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : 0 < p := by lia
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hb_pos : 0 < b := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by lia : 1 < N))) hLb
  cases hmode : c.mode with
  | quad =>
    dsimp only [expansion, coeff]; rw [hmode]; dsimp only
    have hexp0 : (⟨0, 1⟩ : RatQ).val = 0 := by unfold RatQ.val; norm_num
    rw [hexp0, mul_zero, Real.exp_zero, mul_one]
    have hsum_le : (1 / weightNormalizer .quad (N : ℝ)) * ∑ t ∈ T, swKernelMaj c N (t * p ^ 2) ≤
        ∑ t ∈ T.filter (fun t => t * p ^ 2 ≤ N), (6 * b / (N : ℝ)) * (1 / 4 : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun t ht => ?_
      have hpos : 0 < t * p ^ 2 := Nat.mul_pos (hT t ht).pos (by positivity)
      have h1 := swKernelMaj_quad_le_simple hmode hN2 hLb hpos
      rw [hmode] at h1; rw [one_div_mul_eq_div]
      refine h1.trans ?_
      split_ifs with hle
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_nonneg (((t * p ^ 2 : ℕ) : ℝ) / (N : ℝ) - 1 / 2)]
      · exact le_rfl
    refine hsum_le.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((T.filter (fun t => t * p ^ 2 ≤ N)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
      have hsub : T.filter (fun t => t * p ^ 2 ≤ N) ⊆ Finset.Icc 1 (N / p ^ 2) := by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        refine Finset.mem_Icc.mpr ⟨(hT t ht'.1).pos, Nat.le_div_iff_mul_le (by positivity) |>.mpr ht'.2⟩
      have hc1 : (T.filter (fun t => t * p ^ 2 ≤ N)).card ≤ N / p ^ 2 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hc2 : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hpR)]
        exact_mod_cast Nat.div_mul_le_self N (p ^ 2)
      exact (Nat.cast_le.mpr hc1).trans hc2
    have hmul := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (6 * b / (N : ℝ)) * (1 / 4 : ℝ) by positivity)
    refine hmul.trans (le_of_eq ?_); field_simp [hNR.ne', hpR.ne']; ring
  | linear =>
    dsimp only [expansion, coeff]; rw [hmode]; dsimp only
    have hexp_val : (⟨1, 1000⟩ : RatQ).val = 1 / 1000 := by unfold RatQ.val; norm_num
    rw [hexp_val]
    set Δ : ℝ := 1 / 1000
    set X : ℝ := (N : ℝ) * Real.exp Δ / (p : ℝ) ^ 2
    have hX_pos : 0 < X := div_pos (mul_pos hNR (Real.exp_pos Δ)) (sq_pos_of_pos hpR)
    have hsum_le : (1 / weightNormalizer .linear (N : ℝ)) * ∑ t ∈ T, swKernelMaj c N (t * p ^ 2) ≤
        ∑ t ∈ T.filter (fun t => ((t * p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp Δ),
          (2 * b / (N : ℝ)) * (((t * p ^ 2 : ℕ) : ℝ) / (N : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun t ht => ?_
      have hpos : 0 < t * p ^ 2 := Nat.mul_pos (hT t ht).pos (by positivity)
      have h1 := swKernelMaj_linear_le_simple hmode hN2 hLb hpos hK
      rw [hmode] at h1; rwa [one_div_mul_eq_div]
    refine hsum_le.trans ?_
    set T' := T.filter (fun t => ((t * p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp Δ)
    by_cases hne : T'.Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have ht0' := Finset.mem_filter.mp ht0
      have hX_ge2 : (2 : ℝ) ≤ X := by
        have ht2 : (2 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast (hT t0 ht0'.1).two_le
        have htle : (t0 : ℝ) ≤ X := by
          dsimp [X]; rw [le_div_iff₀ (sq_pos_of_pos hpR)]; push_cast at ht0'; exact ht0'.2
        linarith
      have hsub : T' ⊆ Finset.range (Nat.floor X + 1) := by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        rw [Finset.mem_range, Nat.lt_succ_iff]
        refine Nat.le_floor ?_
        dsimp [X]; rw [le_div_iff₀ (sq_pos_of_pos hpR)]; push_cast at ht'; exact ht'.2
      have hsum_nat : ∑ t ∈ T', (t : ℝ) ≤ X ^ 2 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ)))
        have hgauss : ∑ t ∈ Finset.range (Nat.floor X + 1), (t : ℝ) =
            ((Nat.floor X : ℝ) * ((Nat.floor X : ℝ) + 1)) / 2 := by
          have hg := Finset.sum_range_id (Nat.floor X + 1)
          have hgR : (∑ t ∈ Finset.range (Nat.floor X + 1), (t : ℝ)) * 2 =
              ((Nat.floor X + 1 : ℕ) : ℝ) * ((Nat.floor X : ℕ) : ℝ) := by
            have h2 : (∑ t ∈ Finset.range (Nat.floor X + 1), t) * 2 = (Nat.floor X + 1) * Nat.floor X := by
              rw [Finset.sum_range_id_mul_two]; simp
            rw [← Nat.cast_sum]; exact_mod_cast h2
          push_cast at hgR; linarith
        have hfl : (Nat.floor X : ℝ) ≤ X := Nat.floor_le hX_pos.le
        have hnn : 0 ≤ (Nat.floor X : ℝ) := Nat.cast_nonneg _
        have hquad : (Nat.floor X : ℝ) * ((Nat.floor X : ℝ) + 1) / 2 ≤ X ^ 2 := by
          nlinarith only [hfl, hnn, hX_ge2]
        exact h1.trans (hgauss.le.trans hquad)
      have hrew : ∑ t ∈ T', (2 * b / (N : ℝ)) * (((t * p ^ 2 : ℕ) : ℝ) / (N : ℝ)) =
          (2 * b * Real.exp (2 * Δ) / (p : ℝ) ^ 2) * ((1 / X ^ 2) * ∑ t ∈ T', (t : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [X]; push_cast
        have he2 : Real.exp (2 * Δ) = (Real.exp Δ) ^ 2 := by rw [two_mul, Real.exp_add, sq]
        rw [he2]; field_simp [hNR.ne', hpR.ne', (Real.exp_pos Δ).ne']
      rw [hrew]
      have hle1 : (1 / X ^ 2) * ∑ t ∈ T', (t : ℝ) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (sq_pos_of_pos hX_pos)]; exact hsum_nat
      exact mul_le_of_le_one_right (by positivity) hle1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity

theorem repeats22_sound {c : FiniteCellCert} {N : ℕ}
    (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hz4 : 4 * c.stepInv ≤ c.zBin) (hy8 : 8 * c.stepInv ≤ c.yBin)
    (hyMax : c.yBin ≤ 10000 * c.stepInv)
    (hLb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (zs : ℝ) :
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
    let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
    let yrec22 := expNegHi22 yQ.num.toNat yQ.den
    let repCoeff : RatQ := match c.mode with | .quad => ⟨9, 2⟩ | .linear => RatQ.ofNat 6
    let repB := repCoeff.mul bQ
    let repB22 := ceilDiv (repB.num * SW22) (repB.den : ℤ)
    let repeats22 :=
      if bleInt SW22 yrec22 then SW22 * 10
      else mulHi22 repB22 (ceilDiv (yrec22 * SW22) (SW22 - yrec22))
    let zrec22 := expNegHi22 zQ.num.toNat zQ.den
    let removal22 :=
      if bleInt SW22 (2 * zrec22) then SW22 * 10
      else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
    let P_Y := (Finset.Ioc (Nat.floor (Real.exp yQ.val)) (2 * N)).filter Nat.Prime
    let P_Z := (Finset.Ioc (Nat.floor (Real.exp zQ.val)) (2 * N)).filter Nat.Prime
    3 * ((1 / weightNormalizer c.mode (N : ℝ)) *
      ∑ p ∈ P_Y, ∑ t ∈ P_Z, qRemoval zs t * swKernelMaj c N (t * p ^ 2)) ≤
      ((repeats22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
  intro bQ zQ yQ expansion yrec22 repCoeff repB repB22 repeats22 zrec22 removal22 P_Y P_Z
  have hS := tm_SW22_pos
  have hzQ_wf : zQ.WF := hsi
  have hyQ_wf : yQ.WF := hsi
  have hbQ_wf : bQ.WF := hbDen
  have hzQ4 : 4 ≤ zQ.val := by
    dsimp [zQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hz4
  have hyQ8 : 8 ≤ yQ.val := by
    dsimp [yQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hy8
  have hLbQ : Real.log (N : ℝ) ≤ bQ.val := hLb
  have hb_pos : 0 < bQ.val := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by lia : 1 < N))) hLbQ
  have hWpos : 0 < weightNormalizer c.mode (N : ℝ) := weightNormalizer_pos c.mode (Nat.cast_pos.mpr (by lia))
  have hrem_ge1 : (1 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by
    obtain ⟨q0, hq0⟩ : ∃ q : ℕ, Real.exp zQ.val < (q : ℝ) :=
      ⟨Nat.floor (Real.exp zQ.val) + 1, by push_cast; exact Nat.lt_floor_add_one _⟩
    exact (tm_removal22_sound hzQ_wf hzQ4 zs hq0).2
  have hH_t : ∀ t ∈ P_Z, qRemoval zs t ≤ (removal22 : ℝ) / (SW22 : ℝ) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    have hgt : Real.exp zQ.val < (t : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp ht'.1).1
    exact (tm_removal22_sound hzQ_wf hzQ4 zs hgt).1
  have hP_Z_pr : ∀ t ∈ P_Z, t.Prime := fun t ht => (Finset.mem_filter.mp ht).2
  -- Step 1: Pull out `removal22 / SW22`, bound inner `t`-sum by `coeff * bQ * exp(2*expansion) / p^2`
  have hstep1 : 3 * ((1 / weightNormalizer c.mode (N : ℝ)) *
        ∑ p ∈ P_Y, ∑ t ∈ P_Z, qRemoval zs t * swKernelMaj c N (t * p ^ 2)) ≤
      (3 * (match c.mode with | .quad => (3 / 2 : ℝ) | .linear => 2) * bQ.val) *
        (∑ p ∈ P_Y, (1 : ℝ) / (p : ℝ) ^ 2) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
    have hper_p : ∀ p ∈ P_Y,
        (1 / weightNormalizer c.mode (N : ℝ)) * ∑ t ∈ P_Z, qRemoval zs t * swKernelMaj c N (t * p ^ 2) ≤
          ((match c.mode with | .quad => (3 / 2 : ℝ) | .linear => 2) * bQ.val *
            Real.exp (2 * expansion.val) / (p : ℝ) ^ 2) * ((removal22 : ℝ) / (SW22 : ℝ)) := by
      intro p hp
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hpull : ∑ t ∈ P_Z, qRemoval zs t * swKernelMaj c N (t * p ^ 2) ≤
          ((removal22 : ℝ) / (SW22 : ℝ)) * ∑ t ∈ P_Z, swKernelMaj c N (t * p ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        have hpos : 0 < t * p ^ 2 := Nat.mul_pos (hP_Z_pr t ht).pos (pow_pos hp_pr.pos 2)
        have hKnn : 0 ≤ swKernelMaj c N (t * p ^ 2) := swKernelMaj_nonneg hN2 hpos hH hK
        exact mul_le_mul_of_nonneg_right (hH_t t ht) hKnn
      have hinner := repeat_inner_prime_sum_le hN2 hp_pr.two_le hLbQ hK hP_Z_pr
      calc (1 / weightNormalizer c.mode (N : ℝ)) * ∑ t ∈ P_Z, qRemoval zs t * swKernelMaj c N (t * p ^ 2)
          ≤ ((removal22 : ℝ) / (SW22 : ℝ)) * ((1 / weightNormalizer c.mode (N : ℝ)) * ∑ t ∈ P_Z, swKernelMaj c N (t * p ^ 2)) := by
            have := mul_le_mul_of_nonneg_left hpull (by positivity : 0 ≤ 1 / weightNormalizer c.mode (N : ℝ))
            linarith only [this, show (1 / weightNormalizer c.mode (N : ℝ)) * (((removal22 : ℝ) / (SW22 : ℝ)) *
              ∑ t ∈ P_Z, swKernelMaj c N (t * p ^ 2)) = ((removal22 : ℝ) / (SW22 : ℝ)) *
              ((1 / weightNormalizer c.mode (N : ℝ)) * ∑ t ∈ P_Z, swKernelMaj c N (t * p ^ 2)) by ring]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hinner (by linarith : 0 ≤ (removal22 : ℝ) / (SW22 : ℝ))
            linarith only [this, show ((removal22 : ℝ) / (SW22 : ℝ)) * ((match c.mode with | .quad => (3 / 2 : ℝ) | .linear => 2) *
              bQ.val * Real.exp (2 * expansion.val) / (p : ℝ) ^ 2) =
              ((match c.mode with | .quad => (3 / 2 : ℝ) | .linear => 2) * bQ.val *
              Real.exp (2 * expansion.val) / (p : ℝ) ^ 2) * ((removal22 : ℝ) / (SW22 : ℝ)) by ring]
    rw [Finset.mul_sum]
    have hsum := Finset.sum_le_sum hper_p
    refine (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring
  refine hstep1.trans ?_
  -- Step 2: `∑ 1/p^2 ≤ 1 / (exp yQ - 1)` and `repB * (1 / (exp yQ - 1)) ≤ repeats22 / SW22`
  have hexp8 : (2900 : ℝ) ≤ Real.exp 8 := by
    have h1 := expPosLo18_tm_sound (num := 8) (den := 1) (by decide) (by decide)
    have hv : (2900 : ℤ) * SW18 ≤ expPosLo18 8 1 := by decide +kernel
    have hvR : (2900 : ℝ) * (SW18 : ℝ) ≤ (expPosLo18 8 1 : ℝ) := by exact_mod_cast hv
    exact ((le_div_iff₀ SW18_real_pos).mpr hvR).trans (by simpa using h1.2)
  have hexpY : (2900 : ℝ) ≤ Real.exp yQ.val := hexp8.trans (Real.exp_le_exp.mpr hyQ8)
  have hsum_p2 : ∑ p ∈ P_Y, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (Real.exp yQ.val - 1) :=
    sum_inv_sq_primes_gt_le (by linarith) (2 * N)
  have hrepCoeff_wf : repCoeff.WF := by dsimp [repCoeff]; cases c.mode <;> unfold RatQ.WF <;> decide
  have hrepCoeff_val : repCoeff.val = 3 * (match c.mode with | .quad => (3 / 2 : ℝ) | .linear => 2) := by
    dsimp [repCoeff]; cases c.mode <;> unfold RatQ.val RatQ.ofNat <;> norm_num
  have hrepB_wf : repB.WF := RatQ.mul_wf _ _
  have hrepB_val : repB.val = 3 * (match c.mode with | .quad => (3 / 2 : ℝ) | .linear => 2) * bQ.val := by
    dsimp [repB]; rw [RatQ.mul_val hrepCoeff_wf hbQ_wf, hrepCoeff_val]
  have hrepB22_le : repB.val ≤ (repB22 : ℝ) / (SW22 : ℝ) := by
    dsimp [repB22]; unfold RatQ.val
    have hc := tm_div_le_ceilDiv (repB.num * SW22) (by exact_mod_cast hrepB_wf : (0 : ℤ) < (repB.den : ℤ))
    have hc' := div_le_div_of_nonneg_right hc hS.le
    push_cast at hc'
    refine le_trans (le_of_eq ?_) hc'; field_simp [hS.ne', (Nat.cast_pos.mpr hrepB_wf).ne']
  have hy_pos : (0 : ℤ) ≤ yQ.num := by
    have h0 : 0 ≤ yQ.val := by linarith
    unfold RatQ.val at h0
    have h1 : (0 : ℝ) ≤ (yQ.num : ℝ) := (div_nonneg_iff.mp h0).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr hyQ_wf)))
    exact_mod_cast h1
  have hy_eq : (yQ.num.toNat : ℝ) / (yQ.den : ℝ) = yQ.val := by
    unfold RatQ.val; congr 1
  have hyrec_ge : Real.exp (-yQ.val) ≤ (yrec22 : ℝ) / (SW22 : ℝ) := by
    rw [← hy_eq]; exact tm_expNegHi22_sound hyQ_wf
  have hmain_rep : repB.val * (1 / (Real.exp yQ.val - 1)) ≤ (repeats22 : ℝ) / (SW22 : ℝ) := by
    dsimp only [repeats22]
    by_cases hbig : bleInt SW22 yrec22 = true
    · exfalso
      have hge : SW22 ≤ yrec22 := bleInt_iff.mp hbig
      have hlt : yrec22 < SW22 := by
        dsimp [yrec22, yQ]
        simpa using expNegHi22_lt_SW22_of_ge8 hsi hy8 hyMax
      lia
    · simp only [hbig, Bool.false_eq_true, ↓reduceIte]
      have hden_pos : (0 : ℤ) < SW22 - yrec22 := by
        by_contra hle; push Not at hle; exact hbig (bleInt_iff.mpr (by lia))
      have hdenR : (0 : ℝ) < ((SW22 - yrec22 : ℤ) : ℝ) := by exact_mod_cast hden_pos
      have hfrac : 1 / (Real.exp yQ.val - 1) ≤ (ceilDiv (yrec22 * SW22) (SW22 - yrec22) : ℝ) / (SW22 : ℝ) := by
        have h1 : 1 / (Real.exp yQ.val - 1) = Real.exp (-yQ.val) / (1 - Real.exp (-yQ.val)) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos yQ.val).ne', (show Real.exp yQ.val - 1 ≠ 0 by linarith)]
        have hden1 : 0 < 1 - (yrec22 : ℝ) / (SW22 : ℝ) := by
          push_cast at hdenR; rw [sub_pos, div_lt_one hS]; linarith
        have h2 : Real.exp (-yQ.val) / (1 - Real.exp (-yQ.val)) ≤
            ((yrec22 : ℝ) / (SW22 : ℝ)) / (1 - (yrec22 : ℝ) / (SW22 : ℝ)) := by
          rw [div_le_div_iff₀ (by linarith [Real.exp_pos (-yQ.val), show Real.exp (-yQ.val) < 1 from Real.exp_lt_one_iff.mpr (by linarith)]) hden1]
          linarith only [hyrec_ge]
        have hc := tm_div_le_ceilDiv (yrec22 * SW22) hden_pos
        have hc' := div_le_div_of_nonneg_right hc hS.le
        push_cast at hc'
        have hrew : ((yrec22 : ℝ) / (SW22 : ℝ)) / (1 - (yrec22 : ℝ) / (SW22 : ℝ)) =
            (yrec22 : ℝ) * (SW22 : ℝ) / ((SW22 : ℝ) - (yrec22 : ℝ)) / (SW22 : ℝ) := by
          have hd : (SW22 : ℝ) - (yrec22 : ℝ) ≠ 0 := by push_cast at hdenR; linarith
          field_simp [hS.ne', hd]
        rw [h1]; exact h2.trans (hrew.le.trans hc')
      have hrepB_nn : 0 ≤ repB.val := by rw [hrepB_val]; cases c.mode <;> positivity
      exact mulHi22_sound hrepB_nn (div_nonneg zero_le_one (by linarith)) hrepB22_le hfrac
  have hrepB_nn : 0 ≤ repB.val := by rw [hrepB_val]; cases c.mode <;> positivity
  rw [← hrepB_val]
  have h1 := mul_le_mul_of_nonneg_left hsum_p2 hrepB_nn
  have h2 := h1.trans hmain_rep
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by linarith)) (Real.exp_pos _).le


end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
