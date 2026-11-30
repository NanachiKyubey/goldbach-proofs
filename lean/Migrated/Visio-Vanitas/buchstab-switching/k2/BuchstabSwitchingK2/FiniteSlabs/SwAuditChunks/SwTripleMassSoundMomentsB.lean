import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundMomentsA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Tight `expNegHi18` Accuracy & Certified Moment Bounds (`SwTripleMassSoundMomentsB.lean`)

Layer 2B of the `SwTripleMassCore` soundness bridge (Section 4).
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

private lemma int_cast_nonneg_r {x : ℤ} (h : 0 ≤ x) : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h

private lemma bleInt_iff {a b : ℤ} : bleInt a b = true ↔ a ≤ b := by
  unfold bleInt; cases a <;> cases b <;> simp <;> lia

private lemma bltInt_iff {a b : ℤ} : bltInt a b = true ↔ a < b := by
  unfold bltInt; cases a <;> cases b <;> simp <;> lia

private lemma ceilDiv_le_div_add_one {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) :
    (ceilDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) + 1 := by
  have heq : ceilDiv a b = (a + b - 1) / b := by
    unfold ceilDiv
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b = Int.ofNat (d + 1) := ⟨(b - 1).toNat, by lia⟩
    rw [hd]; dsimp only
    change ((n + d : ℕ) / (d + 1 : ℕ) : ℤ) = (((n : ℤ) + (d + 1 : ℤ) - 1) / (d + 1 : ℤ))
    have : ((n : ℤ) + (d + 1 : ℤ) - 1) = ((n + d : ℕ) : ℤ) := by push_cast; ring
    rw [this]; rfl
  rw [heq]
  have hdiv : (((a + b - 1) / b : ℤ) : ℝ) ≤ ((a + b - 1 : ℤ) : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ (Int.cast_pos.mpr hb)]
    exact_mod_cast Int.ediv_mul_le (a + b - 1) hb.ne'
  refine hdiv.trans ?_
  push_cast; rw [add_sub_assoc, add_div]
  have hle1 : ((b : ℝ) - 1) / (b : ℝ) ≤ 1 := by
    rw [div_le_one (Int.cast_pos.mpr hb)]; linarith
  linarith

private lemma le_ceilDiv_mul (a : ℤ) {b : ℤ} (hb : 0 < b) :
    a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b = Int.ofNat (d + 1) := ⟨(b - 1).toNat, by lia⟩
  rw [hd]
  cases a with
  | ofNat n =>
    dsimp only
    change (n : ℤ) ≤ (((n + d) / (d + 1) : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ)
    have hmod := Nat.div_add_mod (n + d) (d + 1)
    have hlt := Nat.mod_lt (n + d) (Nat.succ_pos d)
    have h1 : n ≤ ((n + d) / (d + 1)) * (d + 1) := by lia
    exact_mod_cast h1
  | negSucc n =>
    dsimp only
    have h1 := Int.mul_ediv_add_emod (-Int.negSucc n) (Int.ofNat (d + 1))
    have h2 : 0 ≤ (-Int.negSucc n) % (Int.ofNat (d + 1)) := Int.emod_nonneg _ (by lia)
    lia

/-! ## Section 4: Tight `expNegHi18` Upper Accuracy & Certified Moment Bounds -/

private lemma swExpHalvings_spec : ∀ (f num den2k k : ℕ),
    0 < den2k → 16 * num ≤ den2k * 2 ^ f →
    let k' := swExpHalvings f num den2k k
    k ≤ k' ∧ k' ≤ k + f ∧ 16 * num ≤ den2k * 2 ^ (k' - k) := by
  intro f
  induction f with
  | zero =>
    intro num den2k k _ hle
    simp only [swExpHalvings, Nat.sub_self, pow_zero, mul_one] at hle ⊢
    exact ⟨le_rfl, le_rfl, hle⟩
  | succ f' ih =>
    intro num den2k k hd hle
    unfold swExpHalvings
    by_cases h16 : 16 * num ≤ den2k
    · have hb : Nat.ble (16 * num) den2k = true := Nat.ble_eq.mpr h16
      simp only [hb, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
      exact ⟨le_rfl, by lia, h16⟩
    · have hb : Nat.ble (16 * num) den2k = false := by
        cases h : Nat.ble (16 * num) den2k
        · rfl
        · exact absurd (Nat.ble_eq.mp h) h16
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hle' : 16 * num ≤ (2 * den2k) * 2 ^ f' := by
        calc 16 * num ≤ den2k * 2 ^ (f' + 1) := hle
          _ = (2 * den2k) * 2 ^ f' := by rw [pow_succ]; ring
      obtain ⟨h1, h2, h3⟩ := ih num (2 * den2k) (k + 1) (by lia) hle'
      refine ⟨by lia, by lia, ?_⟩
      have hsub : swExpHalvings f' num (2 * den2k) (k + 1) - k =
          (swExpHalvings f' num (2 * den2k) (k + 1) - (k + 1)) + 1 := by lia
      rw [hsub, pow_succ]
      calc 16 * num ≤ 2 * den2k * 2 ^ (swExpHalvings f' num (2 * den2k) (k + 1) - (k + 1)) := h3
        _ = den2k * (2 ^ (swExpHalvings f' num (2 * den2k) (k + 1) - (k + 1)) * 2) := by ring

private lemma swExpTaylorLo_ge : ∀ (f j num den2k term acc : ℕ),
    0 < den2k → 16 * num ≤ den2k → 1 ≤ j →
    let x : ℝ := (num : ℝ) / (den2k : ℝ)
    (SW_PREC : ℝ) * (x ^ (j - 1) / ((j - 1).factorial : ℝ)) - 2 ≤ (term : ℝ) →
    (SW_PREC : ℝ) * (∑ m ∈ Finset.range j, x ^ m / (m.factorial : ℝ)) - 2 * ((j - 1 : ℕ) : ℝ) ≤ (acc : ℝ) →
    (SW_PREC : ℝ) * (∑ m ∈ Finset.range (j + f), x ^ m / (m.factorial : ℝ)) - 2 * ((j + f - 1 : ℕ) : ℝ) ≤
      (swExpTaylorLo f j num den2k term acc : ℝ) := by
  intro f
  induction f with
  | zero =>
    intro j num den2k term acc _ _ _ _ _ hacc
    simp only [swExpTaylorLo, Nat.add_zero]; exact hacc
  | succ f' ih =>
    intro j num den2k term acc hd h16 hj
    dsimp only
    intro hterm hacc
    unfold swExpTaylorLo
    set x : ℝ := (num : ℝ) / (den2k : ℝ)
    have hx_le : x ≤ 1 / 16 := by
      dsimp [x]; rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
      have hR : (16 : ℝ) * (num : ℝ) ≤ (den2k : ℝ) := by exact_mod_cast h16
      linarith
    have hx_nn : 0 ≤ x := by dsimp [x]; positivity
    have hdiv_ge : ((term : ℝ) * (num : ℝ)) / ((den2k * j : ℕ) : ℝ) - 1 ≤
        (((term * num) / (den2k * j) : ℕ) : ℝ) := by
      have hdpos : (0 : ℝ) < ((den2k * j : ℕ) : ℝ) := by positivity
      have hmod := Nat.div_add_mod (term * num) (den2k * j)
      have hlt : (term * num) % (den2k * j) < den2k * j := Nat.mod_lt _ (by positivity)
      have hR : ((den2k * j : ℕ) : ℝ) * (((term * num) / (den2k * j) : ℕ) : ℝ) +
          (((term * num) % (den2k * j) : ℕ) : ℝ) = (term : ℝ) * (num : ℝ) := by exact_mod_cast hmod
      have hltR : (((term * num) % (den2k * j) : ℕ) : ℝ) < ((den2k * j : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hdpos]; nlinarith
    have hnext_ge : (SW_PREC : ℝ) * (x ^ j / (j.factorial : ℝ)) - 2 ≤
        (((term * num) / (den2k * j) : ℕ) : ℝ) := by
      have hj0 : (j : ℝ) ≠ 0 := by positivity
      have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        cases j with
        | zero => lia
        | succ j' => simp [Nat.factorial_succ]
      have hpow : x ^ j = x ^ (j - 1) * x := by
        have : j = (j - 1) + 1 := by lia
        conv_lhs => rw [this, pow_succ]
      have hrat_eq : ((term : ℝ) * (num : ℝ)) / ((den2k * j : ℕ) : ℝ) = (term : ℝ) * (x / (j : ℝ)) := by
        dsimp [x]; push_cast; field_simp [hj0, (Nat.cast_pos.mpr hd).ne']
      have hxj_le : x / (j : ℝ) ≤ 1 / 16 :=
        (div_le_self hx_nn (by exact_mod_cast hj)).trans hx_le
      have hmul := mul_le_mul_of_nonneg_right hterm (div_nonneg hx_nn (Nat.cast_nonneg j))
      have hmain_eq : (SW_PREC : ℝ) * (x ^ (j - 1) / ((j - 1).factorial : ℝ)) * (x / (j : ℝ)) =
          (SW_PREC : ℝ) * (x ^ j / (j.factorial : ℝ)) := by
        rw [hfac, hpow]; field_simp [hj0, (Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))).ne']
      rw [hrat_eq] at hdiv_ge; rw [sub_mul, hmain_eq] at hmul; nlinarith
    have hacc' : (SW_PREC : ℝ) * (∑ m ∈ Finset.range (j + 1), x ^ m / (m.factorial : ℝ)) -
        2 * ((j + 1 - 1 : ℕ) : ℝ) ≤ ((acc + (term * num) / (den2k * j) : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, Nat.cast_add]
      have hsub : ((j + 1 - 1 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
        have : j + 1 - 1 = (j - 1) + 1 := by lia
        rw [this]; push_cast; ring
      rw [hsub]; linarith
    have hrec := ih (j + 1) num den2k ((term * num) / (den2k * j)) (acc + (term * num) / (den2k * j))
      hd h16 (by lia) (by simpa [Nat.add_sub_cancel] using hnext_ge) hacc'
    simpa only [show j + 1 + f' = j + (f' + 1) by lia] using hrec

private lemma swDownFloor_tight : ∀ (f : ℕ) (m e : ℤ),
    (SW_PREC : ℤ) ≤ m →
    let r := swDownFloor f m e
    (SW_PREC : ℤ) ≤ r.1 ∧
      (1 - (f : ℝ) * (1 / (10 : ℝ) ^ 22)) * ((m : ℝ) * (10 : ℝ) ^ e) ≤ (r.1 : ℝ) * (10 : ℝ) ^ r.2 ∧
      (m < SW_NORM_HI * 10 ^ f → r.1 < SW_NORM_HI) := by
  intro f
  induction f with
  | zero =>
    intro m e hm
    simp only [swDownFloor, Nat.cast_zero, zero_mul, sub_zero, one_mul, pow_zero, mul_one]
    exact ⟨hm, le_rfl, id⟩
  | succ f' ih =>
    intro m e hm
    unfold swDownFloor
    by_cases hhi : SW_NORM_HI ≤ m
    · have hb : bleInt SW_NORM_HI m = true := bleInt_iff.mpr hhi
      simp only [hb, ↓reduceIte]
      have hm_div : (SW_PREC : ℤ) ≤ m / 10 := by
        have h10 : (SW_PREC : ℤ) * 10 ≤ m := by
          have : (SW_PREC : ℤ) * 10 = SW_NORM_HI := by decide +kernel
          lia
        exact Int.le_ediv_of_mul_le (by norm_num) (by linarith)
      obtain ⟨h1, h2, h3⟩ := ih (m / 10) (e + 1) hm_div
      refine ⟨h1, ?_, fun hlt => h3 (by
        have : m / 10 < SW_NORM_HI * 10 ^ f' := by
          rw [pow_succ] at hlt; exact Int.ediv_lt_of_lt_mul (by norm_num) (by linarith)
        exact this)⟩
      have hdiv_step : (1 - (1 / (10 : ℝ) ^ 22)) * ((m : ℝ) * (10 : ℝ) ^ e) ≤
          ((m / 10 : ℤ) : ℝ) * (10 : ℝ) ^ (e + 1) := by
        have hmod : (m / 10) * 10 + m % 10 = m := by linarith [Int.mul_ediv_add_emod m 10]
        have hrem : m % 10 < 10 := Int.emod_lt_of_pos m (by norm_num)
        have hremR : ((m % 10 : ℤ) : ℝ) ≤ 9 := by exact_mod_cast (show m % 10 ≤ 9 by lia)
        have hmodR : ((m / 10 : ℤ) : ℝ) * 10 + ((m % 10 : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hmod
        have hmR : (10 : ℝ) ^ 23 ≤ (m : ℝ) := by
          have : (10 : ℤ) ^ 23 = SW_NORM_HI := by decide +kernel
          exact_mod_cast (this.le.trans hhi)
        have h10_step : ((m / 10 : ℤ) : ℝ) * (10 : ℝ) ^ (e + 1) =
            (((m / 10 : ℤ) : ℝ) * 10) * (10 : ℝ) ^ e := by
          rw [zpow_add_one₀ (by norm_num : (10 : ℝ) ≠ 0)]; ring
        rw [h10_step]
        have hlin : (1 - (1 / (10 : ℝ) ^ 22)) * (m : ℝ) ≤ ((m / 10 : ℤ) : ℝ) * 10 := by
          have h9 : (9 : ℝ) ≤ (1 / (10 : ℝ) ^ 22) * (m : ℝ) := by
            have : (10 : ℝ) ≤ (1 / (10 : ℝ) ^ 22) * (10 : ℝ) ^ 23 := by norm_num
            nlinarith
          linarith
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlin (zpow_pos (by norm_num : (0 : ℝ) < 10) e).le
      have hfac : 1 - ((f' + 1 : ℕ) : ℝ) * (1 / (10 : ℝ) ^ 22) ≤
          (1 - (f' : ℝ) * (1 / (10 : ℝ) ^ 22)) * (1 - 1 / (10 : ℝ) ^ 22) := by
        push_cast; nlinarith [show (0 : ℝ) ≤ (f' : ℝ) * (1 / (10 : ℝ) ^ 22) * (1 / (10 : ℝ) ^ 22) by positivity]
      have hpos : 0 ≤ (m : ℝ) * (10 : ℝ) ^ e := mul_nonneg (int_cast_nonneg_r (le_trans (by decide +kernel : (0 : ℤ) ≤ SW_PREC) hm)) (zpow_pos (by norm_num) e).le
      have hnn : 0 ≤ 1 - (f' : ℝ) * (1 / (10 : ℝ) ^ 22) ∨ 1 - ((f' + 1 : ℕ) : ℝ) * (1 / (10 : ℝ) ^ 22) ≤ 0 := by
        by_cases h : (f' : ℝ) * (1 / (10 : ℝ) ^ 22) ≤ 1
        · exact Or.inl (by linarith)
        · exact Or.inr (by push_cast; linarith)
      rcases hnn with hnn1 | hnn2
      · calc (1 - ((f' + 1 : ℕ) : ℝ) * (1 / (10 : ℝ) ^ 22)) * ((m : ℝ) * (10 : ℝ) ^ e)
            ≤ ((1 - (f' : ℝ) * (1 / (10 : ℝ) ^ 22)) * (1 - 1 / (10 : ℝ) ^ 22)) * ((m : ℝ) * (10 : ℝ) ^ e) :=
              mul_le_mul_of_nonneg_right hfac hpos
          _ = (1 - (f' : ℝ) * (1 / (10 : ℝ) ^ 22)) * ((1 - 1 / (10 : ℝ) ^ 22) * ((m : ℝ) * (10 : ℝ) ^ e)) := by ring
          _ ≤ (1 - (f' : ℝ) * (1 / (10 : ℝ) ^ 22)) * (((m / 10 : ℤ) : ℝ) * (10 : ℝ) ^ (e + 1)) :=
              mul_le_mul_of_nonneg_left hdiv_step hnn1
          _ ≤ _ := h2
      · have hr_nn : 0 ≤ ((swDownFloor f' (m / 10) (e + 1)).1 : ℝ) * (10 : ℝ) ^ (swDownFloor f' (m / 10) (e + 1)).2 :=
          mul_nonneg (int_cast_nonneg_r (le_trans (by decide +kernel : (0 : ℤ) ≤ SW_PREC) h1)) (zpow_pos (by norm_num) _).le
        exact (mul_nonpos_of_nonpos_of_nonneg hnn2 hpos).trans hr_nn
    · have hb : bleInt SW_NORM_HI m = false := by
        cases h : bleInt SW_NORM_HI m
        · rfl
        · exact absurd (bleInt_iff.mp h) hhi
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 ≤ (m : ℝ) * (10 : ℝ) ^ e := mul_nonneg (int_cast_nonneg_r (le_trans (by decide +kernel : (0 : ℤ) ≤ SW_PREC) hm)) (zpow_pos (by norm_num) e).le
      refine ⟨hm, ?_, fun _ => by lia⟩
      nlinarith [show (0 : ℝ) ≤ ((f' + 1 : ℕ) : ℝ) * (1 / (10 : ℝ) ^ 22) by positivity]

private lemma swSquareLo_tight : ∀ (k : ℕ) (m e : ℤ) (A δ : ℝ),
    (SW_PREC : ℤ) ≤ m → m < SW_NORM_HI → 0 ≤ A → 0 ≤ δ →
    (1 - δ) * A ≤ (m : ℝ) * (10 : ℝ) ^ e →
    let r := swSquareLo k m e
    (SW_PREC : ℤ) ≤ r.1 ∧ r.1 < SW_NORM_HI ∧
      (1 - ((2 : ℝ) ^ k * δ + ((2 : ℝ) ^ k - 1) * (1 / (10 : ℝ) ^ 20))) * A ^ (2 ^ k) ≤
        (r.1 : ℝ) * (10 : ℝ) ^ r.2 := by
  intro k
  induction k with
  | zero =>
    intro m e A δ hm hlt _ _ hA
    simp only [swSquareLo, pow_zero, one_mul, sub_self, zero_mul, add_zero, pow_one]
    exact ⟨hm, hlt, hA⟩
  | succ k' ih =>
    intro m e A δ hm hlt hA0 hδ0 hA
    unfold swSquareLo
    have hm2_ge : (SW_PREC : ℤ) ≤ m * m := by
      have h1 : (1 : ℤ) ≤ SW_PREC := by decide +kernel
      nlinarith
    have hm2_lt : m * m < SW_NORM_HI * 10 ^ 64 := by
      have h1 : SW_NORM_HI * SW_NORM_HI ≤ SW_NORM_HI * 10 ^ 64 := by decide +kernel
      have hm0 : (0 : ℤ) ≤ m := le_trans (by decide +kernel : (0 : ℤ) ≤ SW_PREC) hm
      nlinarith
    obtain ⟨hd1, hd2, hd3⟩ := swDownFloor_tight 64 (m * m) (2 * e) hm2_ge
    have hd3' := hd3 hm2_lt
    set δ' := 2 * δ + 1 / (10 : ℝ) ^ 20
    have hδ'0 : 0 ≤ δ' := by dsimp [δ']; positivity
    have hstep_val : (1 - δ') * A ^ 2 ≤ ((swDownFloor 64 (m * m) (2 * e)).1 : ℝ) *
        (10 : ℝ) ^ (swDownFloor 64 (m * m) (2 * e)).2 := by
      have hsq_val : ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) = ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by
        push_cast; rw [show (2 : ℤ) * e = e + e by ring, zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]; ring
      have h64 : (1 - 1 / (10 : ℝ) ^ 20) ≤ 1 - (64 : ℝ) * (1 / (10 : ℝ) ^ 22) := by norm_num
      have hsq_nn : 0 ≤ ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) := by rw [hsq_val]; exact sq_nonneg _
      have hd2' : (1 - 1 / (10 : ℝ) ^ 20) * ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 ≤
          ((swDownFloor 64 (m * m) (2 * e)).1 : ℝ) * (10 : ℝ) ^ (swDownFloor 64 (m * m) (2 * e)).2 := by
        rw [← hsq_val]; exact (mul_le_mul_of_nonneg_right h64 hsq_nn).trans hd2
      by_cases hδ1 : δ ≤ 1
      · have hsqA : (1 - δ) ^ 2 * A ^ 2 ≤ ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by
          have := pow_le_pow_left₀ (mul_nonneg (by linarith) hA0) hA 2
          rwa [mul_pow] at this
        have hfac : 1 - δ' ≤ (1 - 1 / (10 : ℝ) ^ 20) * (1 - δ) ^ 2 := by
          dsimp [δ']; nlinarith [sq_nonneg δ, show (0 : ℝ) ≤ (1 / (10 : ℝ) ^ 20) * δ * (2 - δ) by nlinarith]
        calc (1 - δ') * A ^ 2
            ≤ (1 - 1 / (10 : ℝ) ^ 20) * ((1 - δ) ^ 2 * A ^ 2) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (sq_nonneg A)
          _ ≤ (1 - 1 / (10 : ℝ) ^ 20) * ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 :=
              mul_le_mul_of_nonneg_left hsqA (by norm_num)
          _ ≤ _ := hd2'
      · push Not at hδ1
        have hneg : 1 - δ' ≤ 0 := by dsimp [δ']; linarith
        exact (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg A)).trans
          (mul_nonneg (int_cast_nonneg_r (le_trans (by decide +kernel : (0 : ℤ) ≤ SW_PREC) hd1)) (zpow_pos (by norm_num : (0 : ℝ) < 10) _).le)
    obtain ⟨r1, r2, r3⟩ := ih _ _ (A ^ 2) δ' hd1 hd3' (sq_nonneg A) hδ'0 hstep_val
    refine ⟨r1, r2, ?_⟩
    have hpowA : (A ^ 2) ^ 2 ^ k' = A ^ 2 ^ (k' + 1) := by
      rw [← pow_mul, pow_succ']
    have hδ_eq : (2 : ℝ) ^ k' * δ' + ((2 : ℝ) ^ k' - 1) * (1 / (10 : ℝ) ^ 20) =
        (2 : ℝ) ^ (k' + 1) * δ + ((2 : ℝ) ^ (k' + 1) - 1) * (1 / (10 : ℝ) ^ 20) := by
      dsimp [δ']; rw [pow_succ']; ring
    rw [hpowA, hδ_eq] at r3; exact r3

/-- Tight upper accuracy of `expNegHi18`: for `num ≤ 10000 * den` (`0 < den`),
    `expNegHi18 num den / SW18 ≤ exp(-num / den) + 10⁻¹²`. -/
theorem expNegHi18_le_exp_add {num den : ℕ} (hden : 0 < den) (hbd : num ≤ 10000 * den) :
    (expNegHi18 num den : ℝ) / (SW18 : ℝ) ≤ Real.exp (-((num : ℝ) / (den : ℝ))) + (1 / (10 : ℝ) ^ 14) := by
  by_cases hnum : num = 0
  · subst hnum
    have heq : expNegHi18 0 den = SW18 := by
      unfold expNegHi18 swExpPosLo20
      have hb : (den == 0) = false := beq_false_of_ne hden.ne'
      simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      decide
    rw [heq, div_self SW18_real_pos.ne']; simp
  -- Nonzero `num`: show `swExpPosLo20 num den` gives `(1 - 10⁻¹³) * exp(num/den) ≤ mLo * 10^eLo` and `-22 ≤ eLo`!
  have h16 : 16 * num ≤ den * 2 ^ 18 := by lia
  have hhalv := swExpHalvings_spec 64 num den 0 hden (by
    calc 16 * num ≤ den * 2 ^ 18 := h16
      _ ≤ den * 2 ^ 64 := Nat.mul_le_mul_left den (Nat.pow_le_pow_right (by decide) (by decide)))
  set k := swExpHalvings 64 num den 0
  have hk18 : k ≤ 18 := by
    by_contra hgt
    push Not at hgt
    -- If `k ≥ 19`, then `swExpHalvings` couldn't have stopped at step 18, contradicting `16 * num ≤ den * 2^18`!
    have hstop : ∀ f n d c, 16 * n ≤ d * 2 ^ 18 → swExpHalvings (f + 18) n d c ≤ c + 18 := by
      intro f
      have hgen : ∀ (m f' n d c : ℕ), 16 * n ≤ d * 2 ^ m → swExpHalvings (f' + m) n d c ≤ c + m := by
        intro m
        induction m with
        | zero =>
          intro f' n d c hle
          cases f' with
          | zero => simp [swExpHalvings]
          | succ f'' =>
            unfold swExpHalvings
            have hb : Nat.ble (16 * n) d = true := Nat.ble_eq.mpr (by simpa using hle)
            simp only [hb, ↓reduceIte]; lia
        | succ m' ihm =>
          intro f' n d c hle
          have hrew : f' + (m' + 1) = (f' + m') + 1 := by lia
          rw [hrew]; unfold swExpHalvings
          by_cases h1 : 16 * n ≤ d
          · simp only [Nat.ble_eq.mpr h1, ↓reduceIte]; lia
          · have hb : Nat.ble (16 * n) d = false := by
              cases h : Nat.ble (16 * n) d
              · rfl
              · exact absurd (Nat.ble_eq.mp h) h1
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            have hle' : 16 * n ≤ (2 * d) * 2 ^ m' := by
              calc 16 * n ≤ d * 2 ^ (m' + 1) := hle
                _ = (2 * d) * 2 ^ m' := by rw [pow_succ]; ring
            have := ihm f' n (2 * d) (c + 1) hle'; lia
      exact hgen 18 f
    have := hstop 46 num den 0 h16
    change k ≤ 0 + 18 at this; lia
  have hden2k_pos : 0 < den * 2 ^ k := Nat.mul_pos hden (pow_pos (by decide) k)
  have h16_k : 16 * num ≤ den * 2 ^ k := by simpa using hhalv.2.2
  set den2k := den * 2 ^ k
  set x : ℝ := (num : ℝ) / (den2k : ℝ)
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hx_le : x ≤ 1 / 16 := by
    dsimp [x]; rw [div_le_iff₀ (Nat.cast_pos.mpr hden2k_pos)]
    have hR : (16 : ℝ) * (num : ℝ) ≤ (den2k : ℝ) := by exact_mod_cast h16_k
    linarith
  set base := swExpTaylorLo 16 1 num den2k SW_PREC SW_PREC
  have hbase_ge : (SW_PREC : ℝ) * (∑ m ∈ Finset.range 17, x ^ m / (m.factorial : ℝ)) - 32 ≤ (base : ℝ) := by
    have h0 := swExpTaylorLo_ge 16 1 num den2k SW_PREC SW_PREC hden2k_pos h16_k (by decide)
      (by simp) (by simp)
    norm_num at h0
    dsimp only [base, x]; linarith only [h0]
  have hbase_exp : (1 - 1 / (10 : ℝ) ^ 20) * Real.exp x ≤ (base : ℝ) * (10 : ℝ) ^ (-22 : ℤ) := by
    have htb := Real.exp_bound (x := x) (n := 17) (by rw [abs_of_nonneg hx_nn]; linarith) (by decide)
    have htail : Real.exp x - ∑ m ∈ Finset.range 17, x ^ m / (m.factorial : ℝ) ≤ 1 / (10 : ℝ) ^ 21 := by
      have h1 := (le_abs_self _).trans htb
      rw [abs_of_nonneg hx_nn] at h1
      have h2 : x ^ 17 ≤ (1 / 16 : ℝ) ^ 17 := pow_le_pow_left₀ hx_nn hx_le 17
      have h3 : (1 / 16 : ℝ) ^ 17 * (((Nat.succ 17 : ℕ) : ℝ) / ((Nat.factorial 17 : ℕ) * (17 : ℝ))) ≤
          1 / (10 : ℝ) ^ 21 := by norm_num [Nat.factorial]
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans h3)
    have hsp : (SW_PREC : ℝ) * (10 : ℝ) ^ (-22 : ℤ) = 1 := by unfold SW_PREC; norm_num
    have hexp_le2 : Real.exp x ≤ 2 := by
      have h1 : Real.exp x ≤ Real.exp (1 / 16) := Real.exp_le_exp.mpr hx_le
      have h2 : Real.exp (1 / 16 : ℝ) ≤ 2 := by
        have := exp_le_of_hi18 1 16 (by decide) (by decide) 2 (by
          have hv : expPosHi18 1 16 ≤ 2 * SW18 := by decide +kernel
          rw [div_le_iff₀ SW18_real_pos]; exact_mod_cast hv)
        simpa using this
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_right hbase_ge (zpow_pos (by norm_num : (0 : ℝ) < 10) (-22 : ℤ)).le
    have hcalc : ((SW_PREC : ℝ) * (∑ m ∈ Finset.range 17, x ^ m / (m.factorial : ℝ)) - 32) * (10 : ℝ) ^ (-22 : ℤ) =
        (∑ m ∈ Finset.range 17, x ^ m / (m.factorial : ℝ)) - 32 * (10 : ℝ) ^ (-22 : ℤ) := by
      rw [sub_mul, mul_assoc, mul_comm (∑ _ ∈ _, _), ← mul_assoc, hsp, one_mul]
    rw [hcalc] at hmul
    have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp hx_nn
    nlinarith [show (32 : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ 1 / (10 : ℝ) ^ 20 - 1 / (10 : ℝ) ^ 21 by norm_num]
  have hbase_lo : (SW_PREC : ℤ) ≤ (base : ℤ) := by
    have : (SW_PREC : ℕ) ≤ base := by
      have hgen : ∀ f j t a, a ≤ swExpTaylorLo f j num den2k t a := by
        intro f; induction f with
        | zero => intro _ _ _ ; exact le_rfl
        | succ f' ihf => intro j t a; exact (Nat.le_add_right a _).trans (ihf _ _ _)
      exact hgen 16 1 SW_PREC SW_PREC
    exact_mod_cast this
  have hbase_hi : (base : ℤ) < SW_NORM_HI := by
    have h1 : (base : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ Real.exp x := by
      have htail : (base : ℝ) ≤ (SW_PREC : ℝ) * Real.exp x := by
        have hstep : ∀ (f j t a : ℕ), (t : ℝ) ≤ (SW_PREC : ℝ) * (x ^ (j - 1) / ((j - 1).factorial : ℝ)) →
            (a : ℝ) ≤ (SW_PREC : ℝ) * (∑ m ∈ Finset.range j, x ^ m / (m.factorial : ℝ)) →
            1 ≤ j → (swExpTaylorLo f j num den2k t a : ℝ) ≤
              (SW_PREC : ℝ) * (∑ m ∈ Finset.range (j + f), x ^ m / (m.factorial : ℝ)) := by
          intro f; induction f with
          | zero => intro j t a _ ha _; simpa [swExpTaylorLo] using ha
          | succ f' ihf =>
            intro j t a ht ha hj
            unfold swExpTaylorLo
            have hnt : (((t * num) / (den2k * j) : ℕ) : ℝ) ≤ (SW_PREC : ℝ) * (x ^ j / (j.factorial : ℝ)) := by
              have h1 := floorDivN_le (t * num) (Nat.mul_pos hden2k_pos (show 0 < j by lia))
              have hj0 : (j : ℝ) ≠ 0 := by positivity
              have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
                cases j with
                | zero => lia
                | succ j' => simp [Nat.factorial_succ]
              have hpow : x ^ j = x ^ (j - 1) * x := by
                have : j = (j - 1) + 1 := by lia
                conv_lhs => rw [this, pow_succ]
              have hrat : ((t * num : ℕ) : ℝ) / ((den2k * j : ℕ) : ℝ) = (t : ℝ) * (x / (j : ℝ)) := by
                dsimp [x]; push_cast; field_simp [hj0, (Nat.cast_pos.mpr hden2k_pos).ne']
              rw [hrat] at h1
              refine h1.trans ((mul_le_mul_of_nonneg_right ht (div_nonneg hx_nn (by positivity))).trans (le_of_eq ?_))
              rw [hfac, hpow]; field_simp [hj0, (Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))).ne']
            have ha' : ((a + (t * num) / (den2k * j) : ℕ) : ℝ) ≤
                (SW_PREC : ℝ) * (∑ m ∈ Finset.range (j + 1), x ^ m / (m.factorial : ℝ)) := by
              rw [Finset.sum_range_succ, mul_add, Nat.cast_add]; linarith
            have hrec := ihf (j + 1) _ _ (by simpa [Nat.add_sub_cancel] using hnt) ha' (by lia)
            simpa only [show j + 1 + f' = j + (f' + 1) by lia] using hrec
        have hsum_le : ∑ m ∈ Finset.range 17, x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
          Real.sum_le_exp_of_nonneg hx_nn 17
        have h16 := hstep 16 1 SW_PREC SW_PREC (by simp) (by simp) (by decide +kernel)
        exact h16.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      have hsp : (SW_PREC : ℝ) * (10 : ℝ) ^ (-22 : ℤ) = 1 := by unfold SW_PREC; norm_num
      have := mul_le_mul_of_nonneg_right htail (zpow_pos (by norm_num : (0 : ℝ) < 10) (-22 : ℤ)).le
      rwa [mul_assoc, mul_comm (Real.exp x), ← mul_assoc, hsp, one_mul] at this
    have hexp2 : Real.exp x ≤ 2 := (Real.exp_le_exp.mpr hx_le).trans (by
      have := exp_le_of_hi18 1 16 (by decide) (by decide) 2 (by
        have hv : expPosHi18 1 16 ≤ 2 * SW18 := by decide +kernel
        rw [div_le_iff₀ SW18_real_pos]; exact_mod_cast hv)
      simpa using this)
    have hbR : (base : ℝ) < (SW_NORM_HI : ℝ) := by
      have h2 : (base : ℝ) ≤ 2 * (10 : ℝ) ^ 22 := by
        have : (base : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ 2 := h1.trans hexp2
        have hmul := mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 22)
        have hcancel : (10 : ℝ) ^ (-22 : ℤ) * (10 : ℝ) ^ 22 = 1 := by norm_num
        rw [mul_assoc, hcancel, mul_one] at hmul; linarith
      have hnh : (SW_NORM_HI : ℝ) = (10 : ℝ) ^ 23 := by unfold SW_NORM_HI; norm_num
      linarith
    exact_mod_cast hbR
  obtain ⟨hmLo, hmHi, hsq⟩ := swSquareLo_tight k (base : ℤ) (-22) (Real.exp x) (1 / (10 : ℝ) ^ 20)
    hbase_lo hbase_hi (Real.exp_pos x).le (by positivity) hbase_exp
  have hexp_pow : (Real.exp x) ^ (2 ^ k) = Real.exp ((num : ℝ) / (den : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [x, den2k]
    push_cast; field_simp [(Nat.cast_pos.mpr hden).ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
  rw [hexp_pow] at hsq
  have hδ_le : (2 : ℝ) ^ k * (1 / (10 : ℝ) ^ 20) + ((2 : ℝ) ^ k - 1) * (1 / (10 : ℝ) ^ 20) ≤ 6 / (10 : ℝ) ^ 15 := by
    have hk2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 18 := pow_le_pow_right₀ (by norm_num) hk18
    norm_num at hk2 ⊢; linarith
  have hval_ge : (1 - 6 / (10 : ℝ) ^ 15) * Real.exp ((num : ℝ) / (den : ℝ)) ≤
      ((swSquareLo k (base : ℤ) (-22)).1 : ℝ) * (10 : ℝ) ^ (swSquareLo k (base : ℤ) (-22)).2 := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 - 6 / (10 : ℝ) ^ 15) ≤
        1 - ((2 : ℝ) ^ k * (1 / (10 : ℝ) ^ 20) + ((2 : ℝ) ^ k - 1) * (1 / (10 : ℝ) ^ 20)) by linarith)
      (Real.exp_pos ((num : ℝ) / (den : ℝ))).le
    exact h1.trans hsq
  -- Now unfold `expNegHi18` and substitute `swExpPosLo20 num den = swSquareLo k (base : ℤ) (-22)`!
  unfold expNegHi18
  have hpair : swExpPosLo20 num den = swSquareLo k (base : ℤ) (-22) := by
    unfold swExpPosLo20
    simp only [beq_false_of_ne hden.ne', beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hpair]
  set r := swSquareLo k (base : ℤ) (-22)
  have hm_pos : (0 : ℤ) < r.1 := lt_of_lt_of_le (by decide +kernel : (0 : ℤ) < SW_PREC) hmLo
  have hbm : bleInt r.1 0 = false := by
    cases h : bleInt r.1 0
    · rfl
    · have := bleInt_iff.mp h; lia
  simp only [hbm, Bool.false_eq_true, ↓reduceIte]
  have hr_pos : (0 : ℝ) < (r.1 : ℝ) * (10 : ℝ) ^ r.2 :=
    mul_pos (Int.cast_pos.mpr hm_pos) (zpow_pos (by norm_num) r.2)
  have hinv_le : 1 / ((r.1 : ℝ) * (10 : ℝ) ^ r.2) ≤ Real.exp (-((num : ℝ) / (den : ℝ))) + 8 / (10 : ℝ) ^ 15 := by
    have h1 : 1 / ((r.1 : ℝ) * (10 : ℝ) ^ r.2) ≤
        1 / ((1 - 6 / (10 : ℝ) ^ 15) * Real.exp ((num : ℝ) / (den : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) hval_ge
    have h2 : 1 / ((1 - 6 / (10 : ℝ) ^ 15) * Real.exp ((num : ℝ) / (den : ℝ))) =
        (1 / (1 - 6 / (10 : ℝ) ^ 15)) * Real.exp (-((num : ℝ) / (den : ℝ))) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    have he_le1 : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [h2] at h1
    refine h1.trans ?_
    have hc : 1 / (1 - 6 / (10 : ℝ) ^ 15) ≤ 1 + 8 / (10 : ℝ) ^ 15 := by norm_num
    nlinarith [Real.exp_pos (-((num : ℝ) / (den : ℝ)))]
  have he_ge23 : (-23 : ℤ) ≤ r.2 := by
    by_contra hlt
    push Not at hlt
    have h24 : r.2 ≤ -24 := by lia
    have hr1_lt : (r.1 : ℝ) < (10 : ℝ) ^ 23 := by
      have : (SW_NORM_HI : ℝ) = (10 : ℝ) ^ 23 := by unfold SW_NORM_HI; norm_num
      rw [← this]; exact_mod_cast hmHi
    have hz : (10 : ℝ) ^ r.2 ≤ (10 : ℝ) ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h24
    have hval_lt : (r.1 : ℝ) * (10 : ℝ) ^ r.2 < (10 : ℝ) ^ 23 * (10 : ℝ) ^ (-24 : ℤ) :=
      (mul_le_mul_of_nonneg_left hz (int_cast_nonneg_r hm_pos.le)).trans_lt
        (mul_lt_mul_of_pos_right hr1_lt (zpow_pos (by norm_num) _))
    have hexp_ge : (1 : ℝ) ≤ Real.exp ((num : ℝ) / (den : ℝ)) := Real.one_le_exp (by positivity)
    have h1 := (mul_le_mul_of_nonneg_left hexp_ge (by norm_num : (0 : ℝ) ≤ 1 - 6 / (10 : ℝ) ^ 15)).trans hval_ge
    norm_num at hval_lt; linarith
  by_cases he0 : r.2 ≤ 0
  · have hbe : bleInt r.2 0 = true := bleInt_iff.mpr he0
    simp only [hbe, ↓reduceIte]
    have hp80 : Nat.ble 80 (-r.2).toNat = false := by
      cases h : Nat.ble 80 (-r.2).toNat
      · rfl
      · have := Nat.ble_eq.mp h; lia
    simp only [hp80, Bool.false_eq_true, ↓reduceIte]
    have hceil : (ceilDiv (SW18 * swPow10Int (-r.2).toNat) r.1 : ℝ) ≤
        ((SW18 : ℝ) * (swPow10Int (-r.2).toNat : ℝ)) / (r.1 : ℝ) + 1 := by
      have h := ceilDiv_le_div_add_one (mul_nonneg SW18_pos.le (swPow10Int_pos (show (-r.2).toNat < 2 ^ 64 by lia)).le) hm_pos
      simpa [Int.cast_mul] using h
    have hpow_eq : (swPow10Int (-r.2).toNat : ℝ) = ((10 : ℝ) ^ r.2)⁻¹ := by
      rw [swPow10Int_real (by lia), ← zpow_natCast, ← zpow_neg]
      congr 1; lia
    have hmain : ((SW18 : ℝ) * (swPow10Int (-r.2).toNat : ℝ)) / (r.1 : ℝ) / (SW18 : ℝ) =
        1 / ((r.1 : ℝ) * (10 : ℝ) ^ r.2) := by
      rw [hpow_eq]; field_simp [SW18_real_pos.ne', (Int.cast_pos.mpr hm_pos).ne', (zpow_pos (by norm_num : (0 : ℝ) < 10) r.2).ne']
    have hdiv1 : (ceilDiv (SW18 * swPow10Int (-r.2).toNat) r.1 : ℝ) / (SW18 : ℝ) ≤
        1 / ((r.1 : ℝ) * (10 : ℝ) ^ r.2) + 1 / (SW18 : ℝ) := by
      have := div_le_div_of_nonneg_right hceil SW18_real_pos.le
      rw [add_div, hmain] at this; exact this
    have hsw : 1 / (SW18 : ℝ) ≤ 1 / (10 : ℝ) ^ 15 := by unfold SW18; norm_num
    linarith
  · push Not at he0
    have hbe : bleInt r.2 0 = false := by
      cases h : bleInt r.2 0
      · rfl
      · have := bleInt_iff.mp h; lia
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    by_cases hp40 : 40 ≤ r.2.toNat
    · simp only [Nat.ble_eq.mpr hp40, ↓reduceIte]
      have hsw : (1 : ℝ) / (SW18 : ℝ) ≤ 1 / (10 : ℝ) ^ 14 := by unfold SW18; norm_num
      linarith [Real.exp_pos (-((num : ℝ) / (den : ℝ)))]
    · have hbp : Nat.ble 40 r.2.toNat = false := by
        cases h : Nat.ble 40 r.2.toNat
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hp40
      simp only [hbp, Bool.false_eq_true, ↓reduceIte]
      set denI : ℤ := r.1 * swPow10Int r.2.toNat
      have hdenI_pos : (0 : ℤ) < denI := mul_pos hm_pos (swPow10Int_pos (by lia))
      have hceil : (ceilDiv SW18 denI : ℝ) ≤ (SW18 : ℝ) / (denI : ℝ) + 1 :=
        ceilDiv_le_div_add_one SW18_pos.le hdenI_pos
      have hdenI_eq : (denI : ℝ) = (r.1 : ℝ) * (10 : ℝ) ^ r.2 := by
        dsimp [denI]; push_cast; rw [swPow10Int_real (by lia), ← zpow_natCast]
        congr 2; lia
      have hdiv1 : (ceilDiv SW18 denI : ℝ) / (SW18 : ℝ) ≤
          1 / ((r.1 : ℝ) * (10 : ℝ) ^ r.2) + 1 / (SW18 : ℝ) := by
        have := div_le_div_of_nonneg_right hceil SW18_real_pos.le
        rw [add_div, hdenI_eq, div_div, mul_comm ((r.1 : ℝ) * _), ← div_div, div_self SW18_real_pos.ne'] at this
        exact this
      have hsw : 1 / (SW18 : ℝ) ≤ 1 / (10 : ℝ) ^ 15 := by unfold SW18; norm_num
      linarith

/-- Soundness of `SwitchedCertCheck.mulExpNegHi22`. -/
theorem mulExpNegHi22_sound {coeff num den : ℕ} (hden : 0 < den) (hcoeff : coeff ≤ 10 ^ 100) :
    (coeff : ℝ) * Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (mulExpNegHi22 coeff num den : ℝ) / (SW22 : ℝ) := by
  unfold mulExpNegHi22
  by_cases hc : coeff = 0
  · subst hc; simp
  simp only [beq_false_of_ne hc, beq_false_of_ne hden.ne', Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hexp := swExpPosLo20_sound num hden
  generalize swExpPosLo20 num den = pair at hexp ⊢
  rcases pair with ⟨mLo, eLo⟩
  rcases hexp with ⟨hm_pos, hexp_le⟩
  have hbm : bleInt mLo 0 = false := by
    cases h : bleInt mLo 0
    · rfl
    · have := bleInt_iff.mp h; lia
  simp only [hbm, Bool.false_eq_true, ↓reduceIte]
  have hmR : (0 : ℝ) < (mLo : ℝ) := Int.cast_pos.mpr hm_pos
  have he_inv : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ 1 / ((mLo : ℝ) * (10 : ℝ) ^ eLo) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (mul_pos hmR (zpow_pos (by norm_num) eLo)) hexp_le
  by_cases he0 : 0 ≤ eLo
  · simp only [bleInt_iff.mpr he0, ↓reduceIte]
    by_cases h200 : 200 < eLo
    · have hblt : bltInt 200 eLo = true := bltInt_iff.mpr h200
      simp only [hblt, ↓reduceIte]
      have hSW : (SW22 : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by unfold SW22; norm_num
      have heLo_nat : (10 : ℝ) ^ eLo = (10 : ℝ) ^ eLo.toNat := by
        rw [← zpow_natCast]; congr 1; lia
      have hcR : (coeff : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hcoeff
      have h122 : (10 : ℝ) ^ (100 : ℕ) * (SW22 : ℝ) ≤ (10 : ℝ) ^ eLo := by
        rw [hSW, ← pow_add, heLo_nat]
        exact pow_le_pow_right₀ (by norm_num) (by lia)
      have hm1 : (1 : ℝ) ≤ (mLo : ℝ) := by exact_mod_cast hm_pos
      have hden_ge : (10 : ℝ) ^ (100 : ℕ) * (SW22 : ℝ) ≤ (mLo : ℝ) * (10 : ℝ) ^ eLo := by
        calc (10 : ℝ) ^ (100 : ℕ) * (SW22 : ℝ)
            ≤ 1 * (10 : ℝ) ^ eLo := by simpa using h122
          _ ≤ (mLo : ℝ) * (10 : ℝ) ^ eLo := mul_le_mul_of_nonneg_right hm1 (zpow_pos (by norm_num) eLo).le
      have hprod_le : (coeff : ℝ) * (SW22 : ℝ) ≤ (mLo : ℝ) * (10 : ℝ) ^ eLo :=
        (mul_le_mul_of_nonneg_right hcR SW22_real_pos.le).trans hden_ge
      have hstep : (coeff : ℝ) * (1 / ((mLo : ℝ) * (10 : ℝ) ^ eLo)) ≤ ((1 : ℤ) : ℝ) / (SW22 : ℝ) := by
        rw [Int.cast_one, mul_one_div, div_le_div_iff₀ (mul_pos hmR (zpow_pos (by norm_num) eLo)) SW22_real_pos, one_mul]
        exact hprod_le
      exact (mul_le_mul_of_nonneg_left he_inv (Nat.cast_nonneg coeff)).trans hstep
    · push Not at h200
      have hblt : bltInt 200 eLo = false := by
        cases h : bltInt 200 eLo
        · rfl
        · have := bltInt_iff.mp h; lia
      simp only [hblt, Bool.false_eq_true, ↓reduceIte]
      have hden_pos : (0 : ℤ) < mLo * swPow10Int eLo.toNat := mul_pos hm_pos (swPow10Int_pos (by lia))
      have h1 : ((coeff : ℤ) * SW22 : ℝ) / ((mLo * swPow10Int eLo.toNat : ℤ) : ℝ) ≤
          (ceilDiv ((coeff : ℤ) * SW22) (mLo * swPow10Int eLo.toNat) : ℝ) := by
        rw [div_le_iff₀ (Int.cast_pos.mpr hden_pos)]
        have := le_ceilDiv_mul ((coeff : ℤ) * SW22) hden_pos
        exact_mod_cast this
      have hpow : (swPow10Int eLo.toNat : ℝ) = (10 : ℝ) ^ eLo := by
        rw [swPow10Int_real (by lia), ← zpow_natCast]; congr 1; lia
      have hdiv := div_le_div_of_nonneg_right h1 SW22_real_pos.le
      have hLHS : ((coeff : ℤ) * SW22 : ℝ) / ((mLo * swPow10Int eLo.toNat : ℤ) : ℝ) / (SW22 : ℝ) =
          (coeff : ℝ) * (1 / ((mLo : ℝ) * (10 : ℝ) ^ eLo)) := by
        push_cast; rw [hpow]; field_simp [SW22_real_pos.ne', hmR.ne', (zpow_pos (by norm_num : (0 : ℝ) < 10) eLo).ne']
      rw [hLHS] at hdiv
      exact (mul_le_mul_of_nonneg_left he_inv (Nat.cast_nonneg coeff)).trans hdiv
  · push Not at he0
    have hbe : bleInt 0 eLo = false := by
      cases h : bleInt 0 eLo
      · rfl
      · have := bleInt_iff.mp h; lia
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    by_cases h200 : 200 ≤ (-eLo).toNat
    · simp only [h200, ↓reduceIte]
      push_cast; rw [mul_div_cancel_right₀ _ SW22_real_pos.ne']
      have : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      nlinarith [Nat.cast_nonneg (α := ℝ) coeff]
    · simp only [h200, ↓reduceIte]
      have h1 : (((coeff : ℤ) * SW22 * swPow10Int (-eLo).toNat : ℤ) : ℝ) / (mLo : ℝ) ≤
          (ceilDiv ((coeff : ℤ) * SW22 * swPow10Int (-eLo).toNat) mLo : ℝ) := by
        rw [div_le_iff₀ hmR]
        exact_mod_cast le_ceilDiv_mul ((coeff : ℤ) * SW22 * swPow10Int (-eLo).toNat) hm_pos
      have hpow : (swPow10Int (-eLo).toNat : ℝ) = ((10 : ℝ) ^ eLo)⁻¹ := by
        rw [swPow10Int_real (by lia), ← zpow_natCast, ← zpow_neg]; congr 1; lia
      have hdiv := div_le_div_of_nonneg_right h1 SW22_real_pos.le
      have hLHS : (((coeff : ℤ) * SW22 * swPow10Int (-eLo).toNat : ℤ) : ℝ) / (mLo : ℝ) / (SW22 : ℝ) =
          (coeff : ℝ) * (1 / ((mLo : ℝ) * (10 : ℝ) ^ eLo)) := by
        push_cast; rw [hpow]; field_simp [SW22_real_pos.ne', hmR.ne', (zpow_pos (by norm_num : (0 : ℝ) < 10) eLo).ne']
      rw [hLHS] at hdiv
      exact (mul_le_mul_of_nonneg_left he_inv (Nat.cast_nonneg coeff)).trans hdiv

/-- Pure-`Nat` `normPrimePowerNat18` soundness (`1 ≤ k ≤ 6`, `r = rNum / fsiR ≥ 8`). -/
theorem normPrimePowerNat18_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {rNum fsiR k eHalfHi eM8PowHi : ℕ}
    (hfsi : 0 < fsiR) (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hr8 : 8 * fsiR ≤ rNum)
    (heHalf : Real.exp (-((rNum : ℝ) / (fsiR : ℝ)) / 2) ≤ (eHalfHi : ℝ) / (S18N : ℝ))
    (heM8 : Real.exp (-(((k + 1 : ℕ) : ℝ) * ((rNum : ℝ) / (fsiR : ℝ) - 8))) ≤ (eM8PowHi : ℝ) / (S18N : ℝ)) :
    let r : ℝ := (rNum : ℝ) / (fsiR : ℝ)
    let res := normPrimePowerNat18 rNum fsiR k eHalfHi eM8PowHi
    (res.1 : ℝ) / (S18N : ℝ) ≤ max 0 (nppMainLo k r - nppErr k r) ∧
      nppMainHi k r + nppErr k r ≤ (res.2 : ℝ) / (S18N : ℝ) ∧
      (res.1 : ℝ) / (S18N : ℝ) ≤ normPrimePowerReal k r ∧
      normPrimePowerReal k r ≤ (res.2 : ℝ) / (S18N : ℝ) := by
  intro r res
  have hS : (0 : ℝ) < (S18N : ℝ) := S18N_real_pos
  have hrR8 : (8 : ℝ) ≤ r := by
    dsimp [r]; rw [le_div_iff₀ (Nat.cast_pos.mpr hfsi)]; exact_mod_cast hr8
  have hd_pos : 0 < (k + 1) * rNum := by lia
  set dNum := (k + 1) * rNum
  set invDLo := (fsiR * S18N) / dNum
  set invDHi := ceilDivN (fsiR * S18N) dNum
  set invD : ℝ := 1 / (((k + 1 : ℕ) : ℝ) * r)
  have hinvD_eq : invD = (fsiR : ℝ) / (dNum : ℝ) := by
    dsimp [invD, r, dNum]; push_cast; field_simp [(Nat.cast_pos.mpr hfsi).ne', (Nat.cast_pos.mpr (show 0 < rNum by lia)).ne']
  have hinvD_nn : 0 ≤ invD := by dsimp [invD]; positivity
  have h1Lo : (invDLo : ℝ) / (S18N : ℝ) ≤ invD := by
    rw [hinvD_eq, div_le_iff₀ hS]
    have h := floorDivN_le (fsiR * S18N) hd_pos
    push_cast at h; rwa [mul_div_right_comm] at h
  have h1Hi : invD ≤ (invDHi : ℝ) / (S18N : ℝ) := by
    rw [hinvD_eq, le_div_iff₀ hS]
    have h := le_ceilDivN (fsiR * S18N) hd_pos
    push_cast at h; rwa [mul_div_right_comm] at h
  have h2Lo : (mulLoN invDLo invDLo : ℝ) / (S18N : ℝ) ≤ invD ^ 2 := by
    rw [sq]; exact mulLoN_sound h1Lo h1Lo
  have h2Hi : invD ^ 2 ≤ (mulHiN invDHi invDHi : ℝ) / (S18N : ℝ) := by
    rw [sq]; exact mulHiN_sound hinvD_nn hinvD_nn h1Hi h1Hi
  have h3Lo : (mulLoN (mulLoN invDLo invDLo) invDLo : ℝ) / (S18N : ℝ) ≤ invD ^ 3 := by
    rw [show invD ^ 3 = invD ^ 2 * invD by ring]; exact mulLoN_sound h2Lo h1Lo
  have h3Hi : invD ^ 3 ≤ (mulHiN (mulHiN invDHi invDHi) invDHi : ℝ) / (S18N : ℝ) := by
    rw [show invD ^ 3 = invD ^ 2 * invD by ring]; exact mulHiN_sound (sq_nonneg _) hinvD_nn h2Hi h1Hi
  have h4Lo : (mulLoN (mulLoN invDLo invDLo) (mulLoN invDLo invDLo) : ℝ) / (S18N : ℝ) ≤ invD ^ 4 := by
    rw [show invD ^ 4 = invD ^ 2 * invD ^ 2 by ring]; exact mulLoN_sound h2Lo h2Lo
  have h4Hi : invD ^ 4 ≤ (mulHiN (mulHiN invDHi invDHi) (mulHiN invDHi invDHi) : ℝ) / (S18N : ℝ) := by
    rw [show invD ^ 4 = invD ^ 2 * invD ^ 2 by ring]; exact mulHiN_sound (sq_nonneg _) (sq_nonneg _) h2Hi h2Hi
  have hmainLo_le : ((invDLo + mulLoN invDLo invDLo + 2 * mulLoN (mulLoN invDLo invDLo) invDLo +
      6 * mulLoN (mulLoN invDLo invDLo) (mulLoN invDLo invDLo) : ℕ) : ℝ) / (S18N : ℝ) ≤ nppMainLo k r := by
    unfold nppMainLo; dsimp only
    have hpow : ∀ (c : ℝ) (n : ℕ), c / (((k + 1 : ℕ) : ℝ) * r) ^ n = c * invD ^ n := fun c n => by
      dsimp [invD]; rw [div_pow, one_pow]; ring
    rw [hpow 1 2, hpow 2 3, hpow 6 4]; change _ ≤ invD + 1 * invD ^ 2 + 2 * invD ^ 3 + 6 * invD ^ 4
    push_cast; simp only [add_div, mul_div_assoc]; linarith
  have hmainHi_ge : nppMainHi k r ≤ ((invDHi + mulHiN invDHi invDHi + 2 * mulHiN (mulHiN invDHi invDHi) invDHi +
      8 * mulHiN (mulHiN invDHi invDHi) (mulHiN invDHi invDHi) : ℕ) : ℝ) / (S18N : ℝ) := by
    unfold nppMainHi; dsimp only
    have hpow : ∀ (c : ℝ) (n : ℕ), c / (((k + 1 : ℕ) : ℝ) * r) ^ n = c * invD ^ n := fun c n => by
      dsimp [invD]; rw [div_pow, one_pow]; ring
    rw [hpow 1 2, hpow 2 3, hpow 8 4]; change invD + 1 * invD ^ 2 + 2 * invD ^ 3 + 8 * invD ^ 4 ≤ _
    push_cast; simp only [add_div, mul_div_assoc]; linarith
  -- Error term upper bound
  set facRlHi := ceilDivN ((4 * k + 1) * rNum * S18N) (25 * (2 * k + 1) * fsiR)
  have hfac_ge : (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * r ≤ (facRlHi : ℝ) / (S18N : ℝ) := by
    have hden_pos : 0 < 25 * (2 * k + 1) * fsiR := by positivity
    have hc := le_ceilDivN ((4 * k + 1) * rNum * S18N) hden_pos
    rw [le_div_iff₀ hS]
    refine le_trans (le_of_eq ?_) hc
    dsimp [r]; push_cast; field_simp [(Nat.cast_pos.mpr hfsi).ne', (show (2 * (k : ℝ) + 1) ≠ 0 by positivity)]
  have herr_ge : nppErr k r ≤ ((mulHiN facRlHi eHalfHi + 2 * eM8PowHi : ℕ) : ℝ) / (S18N : ℝ) := by
    unfold nppErr
    have heH : Real.exp (-r / 2) ≤ (eHalfHi : ℝ) / (S18N : ℝ) := heHalf
    have heM : Real.exp (-(((k + 1 : ℕ) : ℝ) * (r - 8))) ≤ (eM8PowHi : ℝ) / (S18N : ℝ) := heM8
    have h1 := mulHiN_sound (by positivity) (Real.exp_pos _).le hfac_ge heH
    conv_rhs => rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
    linarith only [h1, heM]
  have hlo : (res.1 : ℝ) / (S18N : ℝ) ≤ max 0 (nppMainLo k r - nppErr k r) := by
    dsimp [res, normPrimePowerNat18]
    set mL := invDLo + mulLoN invDLo invDLo + 2 * mulLoN (mulLoN invDLo invDLo) invDLo +
      6 * mulLoN (mulLoN invDLo invDLo) (mulLoN invDLo invDLo)
    set eN := mulHiN facRlHi eHalfHi + 2 * eM8PowHi
    by_cases hsub : eN ≤ mL
    · rw [Nat.cast_sub hsub, sub_div]; exact le_trans (by linarith only [hmainLo_le, herr_ge]) (le_max_right _ _)
    · have h0 : mL - eN = 0 := Nat.sub_eq_zero_of_le (by lia)
      rw [h0, Nat.cast_zero, zero_div]; exact le_max_left _ _
  have hhi : nppMainHi k r + nppErr k r ≤ (res.2 : ℝ) / (S18N : ℝ) := by
    dsimp [res, normPrimePowerNat18]
    set mH := invDHi + mulHiN invDHi invDHi + 2 * mulHiN (mulHiN invDHi invDHi) invDHi +
      8 * mulHiN (mulHiN invDHi invDHi) (mulHiN invDHi invDHi)
    set eN := mulHiN facRlHi eHalfHi + 2 * eM8PowHi
    rw [Nat.cast_add, add_div]; linarith only [hmainHi_ge, herr_ge]
  have hbds := normPrimePowerReal_bounds hGRH hk1 hk6 hrR8
  have hnn_real : 0 ≤ normPrimePowerReal k r := by
    unfold normPrimePowerReal
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) k) (Real.exp_pos _).le
  exact ⟨hlo, hhi, hlo.trans (max_le hnn_real hbds.1), hbds.2.trans hhi⟩

/-- Tightness gap of `normPrimePowerNat18` for `k ∈ {1, 2}` and `19 ≤ r ≤ 10000`:
    within `10⁻¹⁰` of the exact analytic `nppMainLo - nppErr` / `nppMainHi + nppErr`. -/
theorem normPrimePowerNat18_gap
    {rNum fsiR k eHalfHi eM8PowHi : ℕ}
    (hfsi : 0 < fsiR) (hk : k = 1 ∨ k = 2)
    (hr19 : 19 * fsiR ≤ rNum) (hr10k : rNum ≤ 10000 * fsiR)
    (heHalf : (eHalfHi : ℝ) / (S18N : ℝ) ≤ Real.exp (-((rNum : ℝ) / (fsiR : ℝ)) / 2) + 1 / (10 : ℝ) ^ 13)
    (heM8 : (eM8PowHi : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) * ((rNum : ℝ) / (fsiR : ℝ) - 8))) + 1 / (10 : ℝ) ^ 15) :
    let r : ℝ := (rNum : ℝ) / (fsiR : ℝ)
    let res := normPrimePowerNat18 rNum fsiR k eHalfHi eM8PowHi
    nppMainLo k r - nppErr k r - 1 / (10 : ℝ) ^ 10 ≤ (res.1 : ℝ) / (S18N : ℝ) ∧
      (res.2 : ℝ) / (S18N : ℝ) ≤ nppMainHi k r + nppErr k r + 1 / (10 : ℝ) ^ 10 := by
  intro r res
  have hS : (0 : ℝ) < (S18N : ℝ) := S18N_real_pos
  have hS_eq : (S18N : ℝ) = (10 : ℝ) ^ 18 := by unfold S18N; norm_num
  have hrR19 : (19 : ℝ) ≤ r := by
    dsimp [r]; rw [le_div_iff₀ (Nat.cast_pos.mpr hfsi)]; exact_mod_cast hr19
  have hrR10k : r ≤ 10000 := by
    dsimp [r]; rw [div_le_iff₀ (Nat.cast_pos.mpr hfsi)]; exact_mod_cast hr10k
  have hd_pos : 0 < (k + 1) * rNum := by rcases hk with rfl | rfl <;> lia
  set dNum := (k + 1) * rNum
  set invDLo := (fsiR * S18N) / dNum
  set invDHi := ceilDivN (fsiR * S18N) dNum
  set invD : ℝ := 1 / (((k + 1 : ℕ) : ℝ) * r)
  have hinvD_eq : invD = (fsiR : ℝ) / (dNum : ℝ) := by
    dsimp [invD, r, dNum]; push_cast
    field_simp [(Nat.cast_pos.mpr hfsi).ne', (Nat.cast_pos.mpr (show 0 < rNum by lia)).ne']
  have hinvD_nn : 0 ≤ invD := by dsimp [invD]; positivity
  have hinvD_le : invD ≤ 1 / 38 := by
    dsimp [invD]; rw [one_div_le_one_div (by positivity) (by norm_num)]
    have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by rcases hk with rfl | rfl <;> norm_num
    nlinarith
  have h1Lo_le : (invDLo : ℝ) / (S18N : ℝ) ≤ invD := by
    rw [hinvD_eq, div_le_iff₀ hS]
    have h := floorDivN_le (fsiR * S18N) hd_pos; push_cast at h; rwa [mul_div_right_comm] at h
  have h1Lo_ge : invD - 1 / (S18N : ℝ) ≤ (invDLo : ℝ) / (S18N : ℝ) := by
    rw [hinvD_eq, sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (Nat.cast_pos.mpr hd_pos) hS]
    have hmod := Nat.div_add_mod (fsiR * S18N) dNum
    have hlt := Nat.mod_lt (fsiR * S18N) hd_pos
    have hR : (dNum : ℝ) * (invDLo : ℝ) + (((fsiR * S18N) % dNum : ℕ) : ℝ) = (fsiR : ℝ) * (S18N : ℝ) := by
      exact_mod_cast hmod
    have hltR : (((fsiR * S18N) % dNum : ℕ) : ℝ) < (dNum : ℝ) := by exact_mod_cast hlt
    nlinarith
  have h1Hi_ge : invD ≤ (invDHi : ℝ) / (S18N : ℝ) := by
    rw [hinvD_eq, le_div_iff₀ hS]
    have h := le_ceilDivN (fsiR * S18N) hd_pos; push_cast at h; rwa [mul_div_right_comm] at h
  have h1Hi_le : (invDHi : ℝ) / (S18N : ℝ) ≤ invD + 1 / (S18N : ℝ) := by
    rw [hinvD_eq, div_le_iff₀ hS, add_mul, div_mul_cancel₀ _ hS.ne']
    have h := floorDivN_le (fsiR * S18N + dNum - 1) hd_pos
    have h1 : ((fsiR * S18N + dNum - 1 : ℕ) : ℝ) ≤ (fsiR : ℝ) * (S18N : ℝ) + (dNum : ℝ) := by
      have : fsiR * S18N + dNum - 1 ≤ fsiR * S18N + dNum := Nat.sub_le _ _
      exact_mod_cast this
    have h2 : (invDHi : ℝ) ≤ ((fsiR : ℝ) * (S18N : ℝ) + (dNum : ℝ)) / (dNum : ℝ) :=
      h.trans (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _))
    rw [add_div, div_self (Nat.cast_pos.mpr hd_pos).ne'] at h2
    rwa [mul_div_right_comm] at h2
  have hmulLo_ge : ∀ a b : ℕ, ((a : ℝ) / (S18N : ℝ)) * ((b : ℝ) / (S18N : ℝ)) - 1 / (S18N : ℝ) ≤
      (mulLoN a b : ℝ) / (S18N : ℝ) := by
    intro a b; unfold mulLoN
    have hmod := Nat.div_add_mod (a * b) S18N
    have hlt := Nat.mod_lt (a * b) S18N_pos
    have hR : (S18N : ℝ) * (((a * b) / S18N : ℕ) : ℝ) + (((a * b) % S18N : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := by
      exact_mod_cast hmod
    have hltR : (((a * b) % S18N : ℕ) : ℝ) < (S18N : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_mul_div_comm, div_le_iff₀ (mul_pos hS hS)]
    have hmul : (((a * b) / S18N : ℕ) : ℝ) / (S18N : ℝ) * ((S18N : ℝ) * (S18N : ℝ)) =
        (((a * b) / S18N : ℕ) : ℝ) * (S18N : ℝ) := by field_simp [hS.ne']
    have hmul1 : (1 / (S18N : ℝ)) * ((S18N : ℝ) * (S18N : ℝ)) = (S18N : ℝ) := by field_simp [hS.ne']
    rw [add_mul, hmul, hmul1]; linarith
  have hmulHi_le : ∀ a b : ℕ, (mulHiN a b : ℝ) / (S18N : ℝ) ≤
      ((a : ℝ) / (S18N : ℝ)) * ((b : ℝ) / (S18N : ℝ)) + 1 / (S18N : ℝ) := by
    intro a b; unfold mulHiN
    have h := floorDivN_le (a * b + S18N - 1) S18N_pos
    have h1 : ((a * b + S18N - 1 : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) + (S18N : ℝ) := by
      have : a * b + S18N - 1 ≤ a * b + S18N := Nat.sub_le _ _
      exact_mod_cast this
    have h2 : (((a * b + S18N - 1) / S18N : ℕ) : ℝ) ≤ ((a : ℝ) * (b : ℝ) + (S18N : ℝ)) / (S18N : ℝ) :=
      h.trans (div_le_div_of_nonneg_right h1 hS.le)
    have h3 := div_le_div_of_nonneg_right h2 hS.le
    refine h3.trans (le_of_eq ?_); field_simp [hS.ne']
  have hS_inv_eq : 1 / (S18N : ℝ) = 1 / (10 : ℝ) ^ 18 := by rw [hS_eq]
  have hinvD_ge : 1 / (30000 : ℝ) ≤ invD := by
    have hr0 : 0 < r := by linarith
    dsimp [invD]; rw [one_div_le_one_div (by norm_num) (mul_pos (Nat.cast_pos.mpr (show 0 < k + 1 by lia)) hr0)]
    have hk3 : ((k + 1 : ℕ) : ℝ) ≤ 3 := by rcases hk with rfl | rfl <;> norm_num
    nlinarith only [hk3, hrR10k, hrR19]
  have hinv2_le : invD ^ 2 ≤ 1 / 38 := by nlinarith only [hinvD_nn, hinvD_le]
  have hinv2_ge : 1 / (10 : ℝ) ^ 9 ≤ invD ^ 2 := by nlinarith only [hinvD_ge]
  have h2Lo_ge : invD ^ 2 - 2 / (S18N : ℝ) ≤ (mulLoN invDLo invDLo : ℝ) / (S18N : ℝ) := by
    have h1 := hmulLo_ge invDLo invDLo
    have h1pos : 0 ≤ invD - 1 / (S18N : ℝ) := by linarith only [hinvD_ge, hS_inv_eq]
    have hprod := mul_le_mul h1Lo_ge h1Lo_ge h1pos (by positivity)
    have h2S : 2 / (S18N : ℝ) = 2 * (1 / (S18N : ℝ)) := by ring
    nlinarith only [h1, hprod, hinvD_nn, hinvD_le, hS_inv_eq, h2S]
  have h2Lo_le : (mulLoN invDLo invDLo : ℝ) / (S18N : ℝ) ≤ invD ^ 2 := by rw [sq]; exact mulLoN_sound h1Lo_le h1Lo_le
  have h3Lo_ge : invD ^ 3 - 2 / (S18N : ℝ) ≤ (mulLoN (mulLoN invDLo invDLo) invDLo : ℝ) / (S18N : ℝ) := by
    have h1 := hmulLo_ge (mulLoN invDLo invDLo) invDLo
    have h1pos : 0 ≤ invD - 1 / (S18N : ℝ) := by linarith only [hinvD_ge, hS_inv_eq]
    have hprod := mul_le_mul h2Lo_ge h1Lo_ge h1pos (by positivity)
    have h2S : 2 / (S18N : ℝ) = 2 * (1 / (S18N : ℝ)) := by ring
    have hpow3 : invD ^ 3 = invD ^ 2 * invD := by ring
    nlinarith only [h1, hprod, hinvD_nn, hinvD_le, hinv2_le, hS_inv_eq, h2S, hpow3]
  have h4Lo_ge : invD ^ 4 - 2 / (S18N : ℝ) ≤ (mulLoN (mulLoN invDLo invDLo) (mulLoN invDLo invDLo) : ℝ) / (S18N : ℝ) := by
    have h1 := hmulLo_ge (mulLoN invDLo invDLo) (mulLoN invDLo invDLo)
    have h2S : 2 / (S18N : ℝ) = 2 * (1 / (S18N : ℝ)) := by ring
    have h2pos : 0 ≤ invD ^ 2 - 2 / (S18N : ℝ) := by linarith only [hinv2_ge, hS_inv_eq, h2S]
    have hprod := mul_le_mul h2Lo_ge h2Lo_ge h2pos (by positivity)
    have hpow4 : invD ^ 4 = invD ^ 2 * invD ^ 2 := by ring
    nlinarith only [h1, hprod, hinvD_nn, hinv2_le, hS_inv_eq, h2S, hpow4]
  have h2Hi_le : (mulHiN invDHi invDHi : ℝ) / (S18N : ℝ) ≤ invD ^ 2 + 2 / (S18N : ℝ) := by
    have h1 := hmulHi_le invDHi invDHi
    have hprod := mul_le_mul h1Hi_le h1Hi_le (by positivity) (by positivity)
    have h2S : 2 / (S18N : ℝ) = 2 * (1 / (S18N : ℝ)) := by ring
    nlinarith only [h1, hprod, hinvD_nn, hinvD_le, hS_inv_eq, h2S]
  have h3Hi_le : (mulHiN (mulHiN invDHi invDHi) invDHi : ℝ) / (S18N : ℝ) ≤ invD ^ 3 + 2 / (S18N : ℝ) := by
    have h1 := hmulHi_le (mulHiN invDHi invDHi) invDHi
    have hprod := mul_le_mul h2Hi_le h1Hi_le (by positivity) (by positivity)
    have h2S : 2 / (S18N : ℝ) = 2 * (1 / (S18N : ℝ)) := by ring
    have hpow3 : invD ^ 3 = invD ^ 2 * invD := by ring
    nlinarith only [h1, hprod, hinvD_nn, hinvD_le, hinv2_le, hS_inv_eq, h2S, hpow3]
  have h4Hi_le : (mulHiN (mulHiN invDHi invDHi) (mulHiN invDHi invDHi) : ℝ) / (S18N : ℝ) ≤ invD ^ 4 + 2 / (S18N : ℝ) := by
    have h1 := hmulHi_le (mulHiN invDHi invDHi) (mulHiN invDHi invDHi)
    have hprod := mul_le_mul h2Hi_le h2Hi_le (by positivity) (by positivity)
    have h2S : 2 / (S18N : ℝ) = 2 * (1 / (S18N : ℝ)) := by ring
    have hpow4 : invD ^ 4 = invD ^ 2 * invD ^ 2 := by ring
    nlinarith only [h1, hprod, hinvD_nn, hinv2_le, hS_inv_eq, h2S, hpow4]
  set facRlHi := ceilDivN ((4 * k + 1) * rNum * S18N) (25 * (2 * k + 1) * fsiR)
  have hfac_le : (facRlHi : ℝ) / (S18N : ℝ) ≤
      (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * r + 1 / (S18N : ℝ) := by
    have hden_pos : 0 < 25 * (2 * k + 1) * fsiR := by positivity
    have h := floorDivN_le ((4 * k + 1) * rNum * S18N + 25 * (2 * k + 1) * fsiR - 1) hden_pos
    have h1 : (((4 * k + 1) * rNum * S18N + 25 * (2 * k + 1) * fsiR - 1 : ℕ) : ℝ) ≤
        ((4 * k + 1 : ℕ) : ℝ) * (rNum : ℝ) * (S18N : ℝ) + ((25 * (2 * k + 1) * fsiR : ℕ) : ℝ) := by
      have : (4 * k + 1) * rNum * S18N + 25 * (2 * k + 1) * fsiR - 1 ≤
          (4 * k + 1) * rNum * S18N + 25 * (2 * k + 1) * fsiR := Nat.sub_le _ _
      exact_mod_cast this
    have h2 : (facRlHi : ℝ) ≤ (((4 * k + 1 : ℕ) : ℝ) * (rNum : ℝ) * (S18N : ℝ) + ((25 * (2 * k + 1) * fsiR : ℕ) : ℝ)) /
        ((25 * (2 * k + 1) * fsiR : ℕ) : ℝ) :=
      h.trans (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _))
    have h3 := div_le_div_of_nonneg_right h2 hS.le
    refine h3.trans (le_of_eq ?_)
    dsimp [r]; push_cast
    field_simp [hS.ne', (Nat.cast_pos.mpr hfsi).ne', (show (2 * (k : ℝ) + 1) ≠ 0 by positivity)]
  have hfac_num : (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * r ≤ 720 := by
    have hc : (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) ≤ 9 / 125 := by
      rcases hk with rfl | rfl <;> norm_num
    nlinarith
  have herr_le : ((mulHiN facRlHi eHalfHi + 2 * eM8PowHi : ℕ) : ℝ) / (S18N : ℝ) ≤
      nppErr k r + 9 / (10 : ℝ) ^ 11 := by
    unfold nppErr
    have h1 := hmulHi_le facRlHi eHalfHi
    have he_le1 : Real.exp (-r / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have heH : (eHalfHi : ℝ) / (S18N : ℝ) ≤ Real.exp (-r / 2) + 1 / (10 : ℝ) ^ 13 := heHalf
    have heM : (eM8PowHi : ℝ) / (S18N : ℝ) ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) * (r - 8))) + 1 / (10 : ℝ) ^ 15 := heM8
    have hprod : ((facRlHi : ℝ) / (S18N : ℝ)) * ((eHalfHi : ℝ) / (S18N : ℝ)) ≤
        (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * r * Real.exp (-r / 2) + 8 / (10 : ℝ) ^ 11 := by
      have hp := mul_le_mul hfac_le heH (by positivity) (by positivity)
      refine hp.trans ?_
      rw [hS_eq] at *; nlinarith [Real.exp_pos (-r / 2), hfac_num, he_le1]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]; rw [hS_eq] at *; linarith only [h1, hprod, heM]
  have hmainLo_ge : nppMainLo k r - 19 / (S18N : ℝ) ≤
      ((invDLo + mulLoN invDLo invDLo + 2 * mulLoN (mulLoN invDLo invDLo) invDLo +
        6 * mulLoN (mulLoN invDLo invDLo) (mulLoN invDLo invDLo) : ℕ) : ℝ) / (S18N : ℝ) := by
    unfold nppMainLo; dsimp only
    have hpow : ∀ (c : ℝ) (n : ℕ), c / (((k + 1 : ℕ) : ℝ) * r) ^ n = c * invD ^ n := fun c n => by
      dsimp [invD]; rw [div_pow, one_pow]; ring
    rw [hpow 1 2, hpow 2 3, hpow 6 4]; change invD + 1 * invD ^ 2 + 2 * invD ^ 3 + 6 * invD ^ 4 - _ ≤ _
    have h19 : (19 : ℝ) / (S18N : ℝ) = 1 / (S18N : ℝ) + 2 / (S18N : ℝ) + 2 * (2 / (S18N : ℝ)) + 6 * (2 / (S18N : ℝ)) := by ring
    push_cast; simp only [add_div, mul_div_assoc]; linarith only [h1Lo_ge, h2Lo_ge, h3Lo_ge, h4Lo_ge, h19]
  have hmainHi_le :
      ((invDHi + mulHiN invDHi invDHi + 2 * mulHiN (mulHiN invDHi invDHi) invDHi +
        8 * mulHiN (mulHiN invDHi invDHi) (mulHiN invDHi invDHi) : ℕ) : ℝ) / (S18N : ℝ) ≤
      nppMainHi k r + 23 / (S18N : ℝ) := by
    unfold nppMainHi; dsimp only
    have hpow : ∀ (c : ℝ) (n : ℕ), c / (((k + 1 : ℕ) : ℝ) * r) ^ n = c * invD ^ n := fun c n => by
      dsimp [invD]; rw [div_pow, one_pow]; ring
    rw [hpow 1 2, hpow 2 3, hpow 8 4]; change _ ≤ invD + 1 * invD ^ 2 + 2 * invD ^ 3 + 8 * invD ^ 4 + _
    have h23 : (23 : ℝ) / (S18N : ℝ) = 1 / (S18N : ℝ) + 2 / (S18N : ℝ) + 2 * (2 / (S18N : ℝ)) + 8 * (2 / (S18N : ℝ)) := by ring
    push_cast; simp only [add_div, mul_div_assoc]; linarith only [h1Hi_le, h2Hi_le, h3Hi_le, h4Hi_le, h23]
  constructor
  · dsimp [res, normPrimePowerNat18]
    set mL := invDLo + mulLoN invDLo invDLo + 2 * mulLoN (mulLoN invDLo invDLo) invDLo +
      6 * mulLoN (mulLoN invDLo invDLo) (mulLoN invDLo invDLo)
    set eN := mulHiN facRlHi eHalfHi + 2 * eM8PowHi
    have hsub_ge : ((mL : ℝ) - (eN : ℝ)) / (S18N : ℝ) ≤ ((mL - eN : ℕ) : ℝ) / (S18N : ℝ) := by
      by_cases hle : eN ≤ mL
      · rw [Nat.cast_sub hle]
      · rw [Nat.sub_eq_zero_of_le (by lia), Nat.cast_zero, zero_div]
        have hleR : (mL : ℝ) ≤ (eN : ℝ) := Nat.cast_le.mpr (by lia)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le
    rw [sub_div] at hsub_ge
    have hnum1 : (19 : ℝ) / (10 : ℝ) ^ 18 + 9 / (10 : ℝ) ^ 11 ≤ 1 / (10 : ℝ) ^ 10 := by norm_num
    rw [hS_eq] at hmainLo_ge herr_le hsub_ge ⊢; linarith only [hsub_ge, hmainLo_ge, herr_le, hnum1]
  · dsimp [res, normPrimePowerNat18]
    set mH := invDHi + mulHiN invDHi invDHi + 2 * mulHiN (mulHiN invDHi invDHi) invDHi +
      8 * mulHiN (mulHiN invDHi invDHi) (mulHiN invDHi invDHi)
    set eN := mulHiN facRlHi eHalfHi + 2 * eM8PowHi
    rw [Nat.cast_add, add_div]
    have hnum2 : (23 : ℝ) / (10 : ℝ) ^ 18 + 9 / (10 : ℝ) ^ 11 ≤ 1 / (10 : ℝ) ^ 10 := by norm_num
    rw [hS_eq] at hmainHi_le herr_le ⊢; linarith only [hmainHi_le, herr_le, hnum2]

/-- Soundness of `SwitchedCertCheck.normPrimePowerBounds18` (`1 ≤ k ≤ 6`, `8 ≤ t.val`). -/
theorem normPrimePowerBounds18_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {t : RatQ} (ht : t.WF) (ht8 : 8 ≤ t.val) {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    let res := normPrimePowerBounds18 t k
    (res.1 : ℝ) / (SW18 : ℝ) ≤ max 0 (nppMainLo k t.val - nppErr k t.val) ∧
      nppMainHi k t.val + nppErr k t.val ≤ (res.2 : ℝ) / (SW18 : ℝ) ∧
      (res.1 : ℝ) / (SW18 : ℝ) ≤ normPrimePowerReal k t.val ∧
      normPrimePowerReal k t.val ≤ (res.2 : ℝ) / (SW18 : ℝ) := by
  intro res
  have hS := SW18_real_pos
  have ht_pos : 0 < t.val := by linarith
  have ht_num_pos : 0 < t.num := by
    unfold RatQ.val at ht_pos
    have hden : (0 : ℝ) < (t.den : ℝ) := Nat.cast_pos.mpr ht
    have h1 : (0 : ℝ) < (t.num : ℝ) := (div_pos_iff_of_pos_right hden).mp ht_pos
    exact_mod_cast h1
  set d := t.mul (RatQ.ofNat (k + 1))
  have hd_wf : d.WF := RatQ.mul_wf _ _
  have hd_val : d.val = ((k + 1 : ℕ) : ℝ) * t.val := by
    dsimp [d]; rw [RatQ.mul_val ht (RatQ.ofNat_wf _), RatQ.ofNat_val]; ring
  have hd_pos : 0 < d.val := by rw [hd_val]; positivity
  have hd_num0 : d.num ≠ 0 := by
    intro h0; unfold RatQ.val at hd_pos; rw [h0] at hd_pos; simp at hd_pos
  set d2 := d.mul d
  have hd2_wf : d2.WF := RatQ.mul_wf _ _
  have hd2_val : d2.val = d.val ^ 2 := by dsimp [d2]; rw [RatQ.mul_val hd_wf hd_wf, sq]
  have hd2_num0 : d2.num ≠ 0 := by
    intro h0; have : d2.val = 0 := by unfold RatQ.val; rw [h0]; simp
    rw [hd2_val] at this; exact pow_ne_zero 2 hd_pos.ne' this
  set d4 := d2.mul d2
  have hd4_wf : d4.WF := RatQ.mul_wf _ _
  have hd4_val : d4.val = d.val ^ 4 := by dsimp [d4]; rw [RatQ.mul_val hd2_wf hd2_wf, hd2_val]; ring
  have hd4_num0 : d4.num ≠ 0 := by
    intro h0; have : d4.val = 0 := by unfold RatQ.val; rw [h0]; simp
    rw [hd4_val] at this; exact pow_ne_zero 4 hd_pos.ne' this
  set commonQ := ((RatQ.ofNat 1).add ((RatQ.ofNat 1).div d)).add ((RatQ.ofNat 2).div d2) |>.div d
  have hcomm_wf : commonQ.WF := RatQ.div_wf _ _
  have hcomm_val : commonQ.val = 1 / d.val + 1 / d.val ^ 2 + 2 / d.val ^ 3 := by
    dsimp [commonQ]
    rw [RatQ.div_val (RatQ.add_wf _ _) hd_wf hd_num0,
        RatQ.add_val (RatQ.add_wf _ _) (RatQ.div_wf _ _),
        RatQ.add_val (RatQ.ofNat_wf _) (RatQ.div_wf _ _),
        RatQ.div_val (RatQ.ofNat_wf _) hd_wf hd_num0,
        RatQ.div_val (RatQ.ofNat_wf _) hd2_wf hd2_num0,
        RatQ.ofNat_val, RatQ.ofNat_val, hd2_val]
    field_simp [hd_pos.ne']; ring
  have hml_le : ((commonQ.add ((RatQ.ofNat 6).div d4)).to18Lo : ℝ) / (SW18 : ℝ) ≤ nppMainLo k t.val := by
    refine (RatQ.to18Lo_le (RatQ.add_wf _ _)).trans (le_of_eq ?_)
    rw [RatQ.add_val hcomm_wf (RatQ.div_wf _ _), RatQ.div_val (RatQ.ofNat_wf _) hd4_wf hd4_num0,
        RatQ.ofNat_val, hcomm_val, hd4_val, hd_val]; rfl
  have hmh_ge : nppMainHi k t.val ≤ ((commonQ.add ((RatQ.ofNat 8).div d4)).to18Hi : ℝ) / (SW18 : ℝ) := by
    refine le_trans (le_of_eq ?_) (RatQ.le_to18Hi (RatQ.add_wf _ _))
    rw [RatQ.add_val hcomm_wf (RatQ.div_wf _ _), RatQ.div_val (RatQ.ofNat_wf _) hd4_wf hd4_num0,
        RatQ.ofNat_val, hcomm_val, hd4_val, hd_val]; rfl
  set fac : RatQ := (RatQ.ofNat 1).add ⟨(2 * k : ℤ), 2 * k + 1⟩
  have hfac_wf : fac.WF := RatQ.add_wf _ _
  have hfac_val : ((fac.mul t).div (RatQ.ofNat 25)).val =
      (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * t.val := by
    rw [RatQ.div_val (RatQ.mul_wf _ _) (RatQ.ofNat_wf 25) (by unfold RatQ.ofNat; decide),
        RatQ.mul_val hfac_wf ht, RatQ.ofNat_val]
    dsimp [fac]
    rw [RatQ.add_val (RatQ.ofNat_wf 1) (show (⟨(2 * k : ℤ), 2 * k + 1⟩ : RatQ).WF by unfold RatQ.WF; lia),
        RatQ.ofNat_val]
    unfold RatQ.val; dsimp; push_cast
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]; ring
  have herr1 : (((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ)) * t.val * Real.exp (-t.val / 2) ≤
      (mulHi18 ((fac.mul t).div (RatQ.ofNat 25)).to18Hi (expNegHi18 t.num.toNat (2 * t.den)) : ℝ) / (SW18 : ℝ) := by
    refine mulHi18_sound (by positivity) (Real.exp_pos _).le ?_ ?_
    · rw [← hfac_val]; exact RatQ.le_to18Hi (RatQ.div_wf _ _)
    · have h1 := expNegHi18_sound t.num.toNat (den := 2 * t.den) (Nat.mul_pos (by decide) ht)
      have harg : -((t.num.toNat : ℝ) / ((2 * t.den : ℕ) : ℝ)) = -t.val / 2 := by
        unfold RatQ.val
        have htn : (t.num.toNat : ℝ) = (t.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht_num_pos.le
        rw [htn]; push_cast; ring
      rwa [harg] at h1
  set tSub8 := t.sub (RatQ.ofNat 8)
  have htSub8_wf : tSub8.WF := RatQ.sub_wf _ _
  have htSub8_val : tSub8.val = t.val - 8 := by dsimp [tSub8]; rw [RatQ.sub_val ht (RatQ.ofNat_wf 8), RatQ.ofNat_val]; push_cast; rfl
  have htSub8_nn : tSub8.isNonneg = true := by
    rw [RatQ.isNonneg_iff]; refine ⟨?_, htSub8_wf⟩
    have h0 : 0 ≤ tSub8.val := by linarith
    unfold RatQ.val at h0
    have h1 : (0 : ℝ) ≤ (tSub8.num : ℝ) := (div_nonneg_iff.mp h0).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr htSub8_wf)))
    exact_mod_cast h1
  have herr2 : 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * (t.val - 8))) ≤
      ((if tSub8.isNonneg then 2 * expNegHi18 ((k + 1) * tSub8.num.toNat) tSub8.den else 2 * SW18 : ℤ) : ℝ) / (SW18 : ℝ) := by
    simp only [htSub8_nn, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := expNegHi18_sound ((k + 1) * tSub8.num.toNat) htSub8_wf
    have harg : -((((k + 1) * tSub8.num.toNat : ℕ) : ℝ) / (tSub8.den : ℝ)) = -(((k + 1 : ℕ) : ℝ) * (t.val - 8)) := by
      rw [← htSub8_val]; unfold RatQ.val
      have hn : (tSub8.num.toNat : ℝ) = (tSub8.num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (RatQ.isNonneg_iff.mp htSub8_nn).1
      push_cast; rw [hn]; ring
    rwa [harg] at h1
  have herr_tot : nppErr k t.val ≤
      ((mulHi18 ((fac.mul t).div (RatQ.ofNat 25)).to18Hi (expNegHi18 t.num.toNat (2 * t.den)) +
        (if tSub8.isNonneg then 2 * expNegHi18 ((k + 1) * tSub8.num.toNat) tSub8.den else 2 * SW18) : ℤ) : ℝ) / (SW18 : ℝ) := by
    unfold nppErr; rw [Int.cast_add, add_div]; linarith only [herr1, herr2]
  have hlo : (res.1 : ℝ) / (SW18 : ℝ) ≤ max 0 (nppMainLo k t.val - nppErr k t.val) := by
    dsimp [res, normPrimePowerBounds18]
    set mLo := (commonQ.add ((RatQ.ofNat 6).div d4)).to18Lo
    set eTot := mulHi18 ((fac.mul t).div (RatQ.ofNat 25)).to18Hi (expNegHi18 t.num.toNat (2 * t.den)) +
        (if tSub8.isNonneg then 2 * expNegHi18 ((k + 1) * tSub8.num.toNat) tSub8.den else 2 * SW18)
    split_ifs with hle
    · rw [Int.cast_sub, sub_div]; exact le_trans (by linarith only [hml_le, herr_tot]) (le_max_right _ _)
    · simp only [Int.cast_zero, zero_div]; exact le_max_left _ _
  have hhi : nppMainHi k t.val + nppErr k t.val ≤ (res.2 : ℝ) / (SW18 : ℝ) := by
    dsimp [res, normPrimePowerBounds18]
    set mHi := (commonQ.add ((RatQ.ofNat 8).div d4)).to18Hi
    set eTot := mulHi18 ((fac.mul t).div (RatQ.ofNat 25)).to18Hi (expNegHi18 t.num.toNat (2 * t.den)) +
        (if tSub8.isNonneg then 2 * expNegHi18 ((k + 1) * tSub8.num.toNat) tSub8.den else 2 * SW18)
    rw [Int.cast_add, add_div]; linarith only [hmh_ge, herr_tot]
  have hbds := normPrimePowerReal_bounds hGRH hk1 hk6 ht8
  have hnn_real : 0 ≤ normPrimePowerReal k t.val := by
    unfold normPrimePowerReal
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) k) (Real.exp_pos _).le
  exact ⟨hlo, hhi, hlo.trans (max_le hnn_real hbds.1), hbds.2.trans hhi⟩

/-- `betaMomentUpper18 t b 0` upper-bounds `normPrimePowerReal 1 u - normPrimePowerReal 2 u` for all `u ≥ t ≥ 8`. -/
theorem betaMomentUpper18_zero_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {t b : RatQ} (ht : t.WF) (ht8 : 8 ≤ t.val) {u : ℝ} (htu : t.val ≤ u) :
    normPrimePowerReal 1 u - normPrimePowerReal 2 u ≤ (betaMomentUpper18 t b 0 : ℝ) / (SW18 : ℝ) := by
  have hu8 : 8 ≤ u := ht8.trans htu
  have h1 := (normPrimePowerReal_bounds hGRH (k := 1) (by decide) (by decide) hu8).2
  have h2 := (normPrimePowerReal_bounds hGRH (k := 2) (by decide) (by decide) hu8).1
  have ht1 := normPrimePowerBounds18_sound hGRH ht ht8 (k := 1) (by decide) (by decide)
  have ht2 := normPrimePowerBounds18_sound hGRH ht ht8 (k := 2) (by decide) (by decide)
  have hmain_anti : nppMainHi 1 u - nppMainLo 2 u ≤ nppMainHi 1 t.val - nppMainLo 2 t.val := by
    have hform : ∀ x : ℝ, 0 < x → nppMainHi 1 x - nppMainLo 2 x =
        (1 / 6 : ℝ) * (1 / x) + (5 / 36 : ℝ) * (1 / x) ^ 2 + (19 / 108 : ℝ) * (1 / x) ^ 3 + (23 / 54 : ℝ) * (1 / x) ^ 4 := by
      intro x hx; unfold nppMainHi nppMainLo; push_cast; field_simp [hx.ne']; ring
    rw [hform u (by linarith), hform t.val (by linarith)]
    have hinv : 1 / u ≤ 1 / t.val := one_div_le_one_div_of_le (by linarith) htu
    have h2p := pow_le_pow_left₀ (by positivity) hinv 2
    have h3p := pow_le_pow_left₀ (by positivity) hinv 3
    have h4p := pow_le_pow_left₀ (by positivity) hinv 4
    linarith
  have herr_anti : ∀ k : ℕ, nppErr k u ≤ nppErr k t.val := by
    intro k; unfold nppErr
    have hdec := mul_exp_neg_le_of_ge (r := u) (r0 := t.val) (c := 1 / 2) (by norm_num) (by linarith) htu
    have he1 : u * Real.exp (-u / 2) ≤ t.val * Real.exp (-t.val / 2) := by
      rw [show -(1 / 2 * u) = -u / 2 by ring, show -(1 / 2 * t.val) = -t.val / 2 by ring] at hdec; exact hdec
    have he2 : Real.exp (-(((k + 1 : ℕ) : ℝ) * (u - 8))) ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) * (t.val - 8))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ ((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ))
    nlinarith
  have hbm_eq : betaMomentUpper18 t b 0 =
      if bleInt 0 ((normPrimePowerBounds18 t 1).2 - (normPrimePowerBounds18 t 2).1) then
        (normPrimePowerBounds18 t 1).2 - (normPrimePowerBounds18 t 2).1
      else 0 := rfl
  rw [hbm_eq]
  set p1Hi := (normPrimePowerBounds18 t 1).2
  set p2Lo := (normPrimePowerBounds18 t 2).1
  have hdiff_le : normPrimePowerReal 1 u - normPrimePowerReal 2 u ≤ ((p1Hi - p2Lo : ℤ) : ℝ) / (SW18 : ℝ) := by
    rw [Int.cast_sub, sub_div]
    by_cases hneg : nppMainLo 2 t.val - nppErr 2 t.val ≤ 0
    · have hp2_le0 : (p2Lo : ℝ) / (SW18 : ℝ) ≤ 0 := by
        have := ht2.1; rwa [max_eq_left hneg] at this
      have hpr2_nn : 0 ≤ normPrimePowerReal 2 u := by
        unfold normPrimePowerReal
        exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) 2) (Real.exp_pos _).le
      have hm1_anti : nppMainHi 1 u ≤ nppMainHi 1 t.val := by
        unfold nppMainHi; dsimp only
        have hinv : 1 / (((1 + 1 : ℕ) : ℝ) * u) ≤ 1 / (((1 + 1 : ℕ) : ℝ) * t.val) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h2p := pow_le_pow_left₀ (by positivity) hinv 2
        have h3p := pow_le_pow_left₀ (by positivity) hinv 3
        have h4p := pow_le_pow_left₀ (by positivity) hinv 4
        simp only [div_pow, one_pow] at h2p h3p h4p
        have h23 : ∀ x : ℝ, 2 / x ^ 3 = 2 * (1 / x ^ 3) := fun _ => by ring
        have h84 : ∀ x : ℝ, 8 / x ^ 4 = 8 * (1 / x ^ 4) := fun _ => by ring
        rw [h23, h23, h84, h84]; linarith
      have he1 := herr_anti 1
      linarith [ht1.2.1]
    · push Not at hneg
      have hp2 := ht2.1; rw [max_eq_right hneg.le] at hp2
      have he1 := herr_anti 1; have he2 := herr_anti 2
      linarith [ht1.2.1]
  split_ifs with h0
  · exact hdiff_le
  · have hlt : p1Hi - p2Lo < 0 := by
      by_contra hge; push Not at hge; exact h0 (bleInt_iff.mpr hge)
    have hltR : ((p1Hi - p2Lo : ℤ) : ℝ) / (SW18 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hlt.le) SW18_real_pos.le
    simp only [Int.cast_zero, zero_div]; linarith

/-- Soundness of `SwitchedCertCheck.primeMomentCeiling22` (`8 ≤ t.val ≤ u`). -/
theorem primeMomentCeiling22_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {t : RatQ} (ht : t.WF) (ht8 : 8 ≤ t.val) {u : ℝ} (htu : t.val ≤ u) :
    normPrimePowerReal 1 u ≤ (primeMomentCeiling22 t : ℝ) / (SW22 : ℝ) := by
  have hu8 : 8 ≤ u := ht8.trans htu
  have hlin := (normPrimePowerReal_one_lin_bounds hGRH hu8).2
  have hkl_anti : klExact u ≤ klExact t.val := by
    unfold klExact
    have hinv : 1 / u ≤ 1 / t.val := one_div_le_one_div_of_le (by linarith) htu
    have h2p := pow_le_pow_left₀ (by positivity) hinv 2
    have h3p := pow_le_pow_left₀ (by positivity) hinv 3
    simp only [div_pow, one_pow] at h2p h3p
    have hdec := mul_exp_neg_le_of_ge (r := u) (r0 := t.val) (c := 1 / 2) (by norm_num) (by linarith) htu
    have he1 : u * Real.exp (-u / 2) ≤ t.val * Real.exp (-t.val / 2) := by
      rw [show -(1 / 2 * u) = -u / 2 by ring, show -(1 / 2 * t.val) = -t.val / 2 by ring] at hdec; exact hdec
    have he2 : Real.exp (-(2 * u)) ≤ Real.exp (-(2 * t.val)) := Real.exp_le_exp.mpr (by linarith)
    have hr1 : 1 / (2 * u) = (1 / 2) * (1 / u) := by ring
    have hr2 : 1 / (4 * u ^ 2) = (1 / 4) * (1 / u ^ 2) := by ring
    have hr3 : 13 / (40 * u ^ 3) = (13 / 40) * (1 / u ^ 3) := by ring
    have ht1 : 1 / (2 * t.val) = (1 / 2) * (1 / t.val) := by ring
    have ht2 : 1 / (4 * t.val ^ 2) = (1 / 4) * (1 / t.val ^ 2) := by ring
    have ht3 : 13 / (40 * t.val ^ 3) = (13 / 40) * (1 / t.val ^ 3) := by ring
    rw [hr1, hr2, hr3, ht1, ht2, ht3]; linarith
  refine (hlin.trans hkl_anti).trans ?_
  unfold primeMomentCeiling22 klExact
  have ht_pos : 0 < t.val := by linarith
  have ht_num_pos : 0 < t.num := by
    unfold RatQ.val at ht_pos
    have h1 : (0 : ℝ) < (t.num : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr ht)).mp ht_pos
    exact_mod_cast h1
  have ht_num0 : t.num ≠ 0 := ht_num_pos.ne'
  set t2 := t.mul t
  have ht2_wf : t2.WF := RatQ.mul_wf _ _
  have ht2_val : t2.val = t.val ^ 2 := by dsimp [t2]; rw [RatQ.mul_val ht ht, sq]
  have ht2_num0 : t2.num ≠ 0 := by
    intro h0; have : t2.val = 0 := by unfold RatQ.val; rw [h0]; simp
    rw [ht2_val] at this; exact pow_ne_zero 2 ht_pos.ne' this
  set t2x := t.mul (RatQ.ofNat 2)
  have ht2x_wf : t2x.WF := RatQ.mul_wf _ _
  have ht2x_val : t2x.val = 2 * t.val := by dsimp [t2x]; rw [RatQ.mul_val ht (RatQ.ofNat_wf 2), RatQ.ofNat_val]; ring
  have ht2x_num0 : t2x.num ≠ 0 := by
    intro h0; have : t2x.val = 0 := by unfold RatQ.val; rw [h0]; simp
    rw [ht2x_val] at this; linarith
  set mainQ := (((RatQ.ofNat 1).add ((⟨1, 2⟩ : RatQ).div t)).add ((⟨13, 20⟩ : RatQ).div t2)).div t2x
  have hmain_wf : mainQ.WF := RatQ.div_wf _ _
  have hmain_val : mainQ.val = 1 / (2 * t.val) + 1 / (4 * t.val ^ 2) + 13 / (40 * t.val ^ 3) := by
    dsimp [mainQ]
    rw [RatQ.div_val (RatQ.add_wf _ _) ht2x_wf ht2x_num0,
        RatQ.add_val (RatQ.add_wf _ _) (RatQ.div_wf _ _),
        RatQ.add_val (RatQ.ofNat_wf 1) (RatQ.div_wf _ _),
        RatQ.div_val (show (⟨1, 2⟩ : RatQ).WF by unfold RatQ.WF; decide) ht ht_num0,
        RatQ.div_val (show (⟨13, 20⟩ : RatQ).WF by unfold RatQ.WF; decide) ht2_wf ht2_num0,
        RatQ.ofNat_val, ht2_val, ht2x_val]
    have h12 : (⟨1, 2⟩ : RatQ).val = 1 / 2 := by unfold RatQ.val; norm_num
    have h13 : (⟨13, 20⟩ : RatQ).val = 13 / 20 := by unfold RatQ.val; norm_num
    rw [h12, h13]; field_simp [ht_pos.ne']; ring
  have hmain22 : mainQ.val ≤ (ceilDiv (mainQ.num * SW22) (mainQ.den : ℤ) : ℝ) / (SW22 : ℝ) := by
    have h := le_to22Hi hmain_wf; unfold to22Hi at h; simp only [beq_false_of_ne hmain_wf.ne', Bool.false_eq_true, ↓reduceIte] at h; exact h
  set t15Q := t.div (RatQ.ofNat 15)
  have ht15_wf : t15Q.WF := RatQ.div_wf _ _
  have ht15_val : t15Q.val = t.val / 15 := by
    dsimp [t15Q]; rw [RatQ.div_val ht (RatQ.ofNat_wf 15) (by unfold RatQ.ofNat; decide), RatQ.ofNat_val]; push_cast; rfl
  have herr1 : (t.val / 15) * Real.exp (-t.val / 2) ≤
      (mulHi22 (ceilDiv (t15Q.num * SW22) (t15Q.den : ℤ)) (expNegHi22 t.num.toNat (2 * t.den)) : ℝ) / (SW22 : ℝ) := by
    refine mulHi22_sound (by positivity) (Real.exp_pos _).le ?_ ?_
    · rw [← ht15_val]; have h := le_to22Hi ht15_wf; unfold to22Hi at h; simp only [beq_false_of_ne ht15_wf.ne', Bool.false_eq_true, ↓reduceIte] at h; exact h
    · have h1 := expNegHi22_sound t.num.toNat (den := 2 * t.den) (Nat.mul_pos (by decide) ht)
      have harg : -((t.num.toNat : ℝ) / ((2 * t.den : ℕ) : ℝ)) = -t.val / 2 := by
        unfold RatQ.val
        have hn : (t.num.toNat : ℝ) = (t.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht_num_pos.le
        rw [hn]; push_cast; ring
      rwa [harg] at h1
  have herr2 : 8000000 * Real.exp (-(2 * t.val)) ≤ (mulExpNegHi22 8000000 (2 * t.num.toNat) t.den : ℝ) / (SW22 : ℝ) := by
    have h1 := mulExpNegHi22_sound (coeff := 8000000) (num := 2 * t.num.toNat) ht (by norm_num)
    have harg : -(((2 * t.num.toNat : ℕ) : ℝ) / (t.den : ℝ)) = -(2 * t.val) := by
      unfold RatQ.val
      have hn : (t.num.toNat : ℝ) = (t.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht_num_pos.le
      push_cast; rw [hn]; ring
    rw [harg] at h1; norm_num at h1; exact h1
  push_cast; simp only [add_div]; linarith

/-- Soundness of `SwitchedCertCheck.primeMomentFloor18` (`8 ≤ t.val`). -/
theorem primeMomentFloor18_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {t : RatQ} (ht : t.WF) (ht8 : 8 ≤ t.val) :
    0 ≤ primeMomentFloor18 t ∧
      (primeMomentFloor18 t : ℝ) / (SW18 : ℝ) ≤ normPrimePowerReal 1 t.val := by
  have hlin := (normPrimePowerReal_one_lin_bounds hGRH ht8).1
  unfold primeMomentFloor18; dsimp only
  have ht_pos : 0 < t.val := by linarith
  have ht_num_pos : 0 < t.num := by
    unfold RatQ.val at ht_pos
    have h1 : (0 : ℝ) < (t.num : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr ht)).mp ht_pos
    exact_mod_cast h1
  have ht_num0 : t.num ≠ 0 := ht_num_pos.ne'
  set t2 := t.mul t
  have ht2_wf : t2.WF := RatQ.mul_wf _ _
  have ht2_val : t2.val = t.val ^ 2 := by dsimp [t2]; rw [RatQ.mul_val ht ht, sq]
  have ht2_num0 : t2.num ≠ 0 := by
    intro h0; have : t2.val = 0 := by unfold RatQ.val; rw [h0]; simp
    rw [ht2_val] at this; exact pow_ne_zero 2 ht_pos.ne' this
  set t2x := t.mul (RatQ.ofNat 2)
  have ht2x_wf : t2x.WF := RatQ.mul_wf _ _
  have ht2x_val : t2x.val = 2 * t.val := by dsimp [t2x]; rw [RatQ.mul_val ht (RatQ.ofNat_wf 2), RatQ.ofNat_val]; ring
  have ht2x_num0 : t2x.num ≠ 0 := by
    intro h0; have : t2x.val = 0 := by unfold RatQ.val; rw [h0]; simp
    rw [ht2x_val] at this; linarith
  set mainQ := (((RatQ.ofNat 1).add ((⟨1, 2⟩ : RatQ).div t)).add ((⟨1, 2⟩ : RatQ).div t2)).div t2x
  have hmain_wf : mainQ.WF := RatQ.div_wf _ _
  have hmain_val : mainQ.val = 1 / (2 * t.val) + 1 / (4 * t.val ^ 2) + 1 / (4 * t.val ^ 3) := by
    dsimp [mainQ]
    rw [RatQ.div_val (RatQ.add_wf _ _) ht2x_wf ht2x_num0,
        RatQ.add_val (RatQ.add_wf _ _) (RatQ.div_wf _ _),
        RatQ.add_val (RatQ.ofNat_wf 1) (RatQ.div_wf _ _),
        RatQ.div_val (show (⟨1, 2⟩ : RatQ).WF by unfold RatQ.WF; decide) ht ht_num0,
        RatQ.div_val (show (⟨1, 2⟩ : RatQ).WF by unfold RatQ.WF; decide) ht2_wf ht2_num0,
        RatQ.ofNat_val, ht2_val, ht2x_val]
    have h12 : (⟨1, 2⟩ : RatQ).val = 1 / 2 := by unfold RatQ.val; norm_num
    rw [h12]; field_simp [ht_pos.ne']; ring
  have hmainLo : (mainQ.to18Lo : ℝ) / (SW18 : ℝ) ≤ 1 / (2 * t.val) + 1 / (4 * t.val ^ 2) + 1 / (4 * t.val ^ 3) := by
    rw [← hmain_val]; exact RatQ.to18Lo_le hmain_wf
  have herr1 : (t.val / 15) * Real.exp (-t.val / 2) ≤
      (mulHi18 (t.div (RatQ.ofNat 15)).to18Hi (expNegHi18 t.num.toNat (2 * t.den)) : ℝ) / (SW18 : ℝ) := by
    refine mulHi18_sound (by positivity) (Real.exp_pos _).le ?_ ?_
    · have hv : (t.div (RatQ.ofNat 15)).val = t.val / 15 := by
        rw [RatQ.div_val ht (RatQ.ofNat_wf 15) (by unfold RatQ.ofNat; decide), RatQ.ofNat_val]; push_cast; rfl
      rw [← hv]; exact RatQ.le_to18Hi (RatQ.div_wf _ _)
    · have h1 := expNegHi18_sound t.num.toNat (den := 2 * t.den) (Nat.mul_pos (by decide) ht)
      have harg : -((t.num.toNat : ℝ) / ((2 * t.den : ℕ) : ℝ)) = -t.val / 2 := by
        unfold RatQ.val
        have hn : (t.num.toNat : ℝ) = (t.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht_num_pos.le
        rw [hn]; push_cast; ring
      rwa [harg] at h1
  have herr2 : 8000000 * Real.exp (-(2 * t.val)) ≤
      ((8000000 * expNegHi18 (2 * t.num.toNat) t.den : ℤ) : ℝ) / (SW18 : ℝ) := by
    push_cast; rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := expNegHi18_sound (2 * t.num.toNat) ht
    have harg : -(((2 * t.num.toNat : ℕ) : ℝ) / (t.den : ℝ)) = -(2 * t.val) := by
      unfold RatQ.val
      have hn : (t.num.toNat : ℝ) = (t.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht_num_pos.le
      push_cast; rw [hn]; ring
    rwa [harg] at h1
  split_ifs with h0
  · refine ⟨bleInt_iff.mp h0, ?_⟩
    unfold flExact at hlin
    rw [Int.cast_sub, Int.cast_sub, sub_div, sub_div]; linarith only [hlin, hmainLo, herr1, herr2]
  · refine ⟨le_rfl, ?_⟩
    simp only [Int.cast_zero, zero_div]
    unfold normPrimePowerReal
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) 1) (Real.exp_pos _).le

/-- Unimodality endpoint minimum for `t ↦ a * t^2 - b * t^3` (`a ≥ 0, b ≥ 0`) on `[x1, x2] ⊆ [0, ∞)`:
    for every `t ∈ [x1, x2]`, `min (a * x1^2 - b * x1^3) (a * x2^2 - b * x2^3) ≤ a * t^2 - b * t^3`. -/
lemma cubic_min_at_endpoints {a b x1 x2 t : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hx1 : 0 ≤ x1) (h1t : x1 ≤ t) (ht2 : t ≤ x2) :
    min (a * x1 ^ 2 - b * x1 ^ 3) (a * x2 ^ 2 - b * x2 ^ 3) ≤ a * t ^ 2 - b * t ^ 3 := by
  by_cases hpk : 3 * b * t ≤ 2 * a
  · refine (min_le_left _ _).trans ?_
    have hdiff : (a * t ^ 2 - b * t ^ 3) - (a * x1 ^ 2 - b * x1 ^ 3) =
        (t - x1) * (a * (t + x1) - b * (t ^ 2 + t * x1 + x1 ^ 2)) := by ring
    have h1 : b * (t ^ 2 + t * x1 + x1 ^ 2) ≤ a * (t + x1) := by
      have : 3 * b * (t ^ 2 + t * x1 + x1 ^ 2) ≤ 3 * b * t * ((3 / 2 : ℝ) * (t + x1)) := by
        nlinarith [sq_nonneg (t - x1), mul_nonneg (show 0 ≤ t - x1 by linarith) hx1]
      nlinarith
    nlinarith
  · push Not at hpk
    refine (min_le_right _ _).trans ?_
    have hdiff : (a * t ^ 2 - b * t ^ 3) - (a * x2 ^ 2 - b * x2 ^ 3) =
        (x2 - t) * (b * (x2 ^ 2 + x2 * t + t ^ 2) - a * (x2 + t)) := by ring
    have h1 : a * (x2 + t) ≤ b * (x2 ^ 2 + x2 * t + t ^ 2) := by
      have : 3 * b * t * ((3 / 2 : ℝ) * (x2 + t)) ≤ 3 * b * (x2 ^ 2 + x2 * t + t ^ 2) := by
        nlinarith [sq_nonneg (x2 - t), mul_nonneg (show 0 ≤ x2 - t by linarith) (hx1.trans h1t)]
      nlinarith
    nlinarith

/-- Soundness of `SwitchedCertCheck.betaPrefixLower18` (`terms = 4`) for `r.val ≤ u ∈ [uLo.val, uHi.val]`,
    `8 ≤ r.val`, `0 < b.val ≤ L`, `harmonicSum 4 ≤ L`. -/
theorem betaPrefixLower18_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {r uLo uHi b : RatQ} (hr : r.WF) (hr8 : 8 ≤ r.val)
    (huLo : uLo.WF) (huHi : uHi.WF) (hb : b.WF) (hb_pos : 0 < b.val)
    (hr_le : r.val ≤ uLo.val) (huHi_bd : uHi.val - r.val ≤ 1000000)
    {u L : ℝ} (hu1 : uLo.val ≤ u) (hu2 : u ≤ uHi.val) (hL : b.val ≤ L) (hHL : harmonicSum 4 ≤ L) :
    0 ≤ betaPrefixLower18 r uLo uHi b 4 ∧
      (betaPrefixLower18 r uLo uHi b 4 : ℝ) / (SW18 : ℝ) ≤
        (1 / Real.exp u) * ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp r.val))).filter Nat.Prime,
          quadMajorant 4 L ((p : ℝ) / Real.exp u) / L := by
  have hS := SW18_real_pos
  have hL_pos : 0 < L := lt_of_lt_of_le hb_pos hL
  have hru : r.val ≤ u := hr_le.trans hu1
  have hsum_nn : 0 ≤ (1 / Real.exp u) * ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp r.val))).filter Nat.Prime,
      quadMajorant 4 L ((p : ℝ) / Real.exp u) / L := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_le : (p : ℝ) ≤ Real.exp u :=
      ((Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (Real.exp_pos _).le)).trans (Real.exp_le_exp.mpr hru)
    have hx0 : 0 ≤ (p : ℝ) / Real.exp u := by positivity
    have hx1 : (p : ℝ) / Real.exp u ≤ 1 := (div_le_one (Real.exp_pos u)).mpr hp_le
    have hlb := quadMajorant_lower_bound 4 hL_pos hx0 hx1
    have hnn : 0 ≤ ((p : ℝ) / Real.exp u) * (1 - (p : ℝ) / Real.exp u) * (1 - harmonicSum 4 / L) :=
      mul_nonneg (mul_nonneg hx0 (by linarith)) (sub_nonneg.mpr ((div_le_one hL_pos).mpr hHL))
    exact hnn.trans hlb
  have hsum_ge :
      (1 - harmonicSum 4 / b.val) *
        (Real.exp (-(2 * (u - r.val))) * normPrimePowerReal 1 r.val -
         Real.exp (-(3 * (u - r.val))) * normPrimePowerReal 2 r.val) ≤
      (1 / Real.exp u) * ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp r.val))).filter Nat.Prime,
        quadMajorant 4 L ((p : ℝ) / Real.exp u) / L := by
    have hpt : ∀ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp r.val))).filter Nat.Prime,
        ((p : ℝ) / Real.exp u) * (1 - (p : ℝ) / Real.exp u) * (1 - harmonicSum 4 / b.val) ≤
          quadMajorant 4 L ((p : ℝ) / Real.exp u) / L := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_le_eu : (p : ℝ) ≤ Real.exp u :=
        ((Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (Real.exp_pos _).le)).trans (Real.exp_le_exp.mpr hru)
      have hx0 : 0 ≤ (p : ℝ) / Real.exp u := by positivity
      have hx1 : (p : ℝ) / Real.exp u ≤ 1 := (div_le_one (Real.exp_pos u)).mpr hp_le_eu
      have hlb := quadMajorant_lower_bound 4 hL_pos hx0 hx1
      have hfac : 1 - harmonicSum 4 / b.val ≤ 1 - harmonicSum 4 / L := by
        have := div_le_div_of_nonneg_left (harmonicSum_nonneg 4) hb_pos hL; linarith
      exact (mul_le_mul_of_nonneg_left hfac (mul_nonneg hx0 (by linarith))).trans hlb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity))
    have hrew : (1 / Real.exp u) *
        ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp r.val))).filter Nat.Prime,
          ((p : ℝ) / Real.exp u) * (1 - (p : ℝ) / Real.exp u) * (1 - harmonicSum 4 / b.val) =
        (1 - harmonicSum 4 / b.val) *
          (Real.exp (-(2 * (u - r.val))) * normPrimePowerReal 1 r.val -
           Real.exp (-(3 * (u - r.val))) * normPrimePowerReal 2 r.val) := by
      rw [← Finset.sum_mul, ← mul_assoc, mul_comm (1 / Real.exp u * _)]
      congr 1; unfold normPrimePowerReal
      simp only [mul_sub, mul_one, ← sq, div_pow, Finset.sum_sub_distrib, Finset.mul_sum]
      conv_rhs => rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
      have he2 : Real.exp (-(2 * u - 2 * r.val)) / Real.exp (((1 + 1 : ℕ) : ℝ) * r.val) = 1 / (Real.exp u) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub, one_div, ← Real.exp_neg]; congr 1; push_cast; ring
      have he3 : Real.exp (-(3 * u - 3 * r.val)) / Real.exp (((2 + 1 : ℕ) : ℝ) * r.val) = 1 / (Real.exp u) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub, one_div, ← Real.exp_neg]; congr 1; push_cast; ring
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        have : Real.exp (-(2 * u - 2 * r.val)) * (p : ℝ) ^ 1 / Real.exp (((1 + 1 : ℕ) : ℝ) * r.val) =
            (p : ℝ) * (Real.exp (-(2 * u - 2 * r.val)) / Real.exp (((1 + 1 : ℕ) : ℝ) * r.val)) := by ring
        rw [this, he2]; ring
      · refine Finset.sum_congr rfl fun p _ => ?_
        have : Real.exp (-(3 * u - 3 * r.val)) * (p : ℝ) ^ 2 / Real.exp (((2 + 1 : ℕ) : ℝ) * r.val) =
            (p : ℝ) ^ 2 * (Real.exp (-(3 * u - 3 * r.val)) / Real.exp (((2 + 1 : ℕ) : ℝ) * r.val)) := by ring
        rw [this, he3]; ring
    exact hrew.symm.le
  unfold betaPrefixLower18; dsimp only
  set p1Lo := (normPrimePowerBounds18 r 1).1
  set p2Hi := (normPrimePowerBounds18 r 2).2
  have hp1 := normPrimePowerBounds18_sound hGRH hr hr8 (k := 1) (by decide) (by decide)
  have hp2 := normPrimePowerBounds18_sound hGRH hr hr8 (k := 2) (by decide) (by decide)
  have hp1_nn : 0 ≤ (p1Lo : ℝ) / (SW18 : ℝ) := by
    have : 0 ≤ p1Lo := by
      dsimp only [p1Lo, normPrimePowerBounds18]
      split_ifs with h1 h2 h3
      · have := bleInt_iff.mp h2; lia
      · exact le_rfl
      · have := bleInt_iff.mp h3; lia
      · exact le_rfl
    exact div_nonneg (int_cast_nonneg_r this) hS.le
  have hp2_nn : 0 ≤ (p2Hi : ℝ) / (SW18 : ℝ) := by
    have hnn : 0 ≤ normPrimePowerReal 2 r.val := by
      unfold normPrimePowerReal
      exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) 2) (Real.exp_pos _).le
    exact hnn.trans hp2.2.2.2
  have hhSum : (betaPrefixLower18.hSum 4 1 (RatQ.ofNat 0)).val = harmonicSum 4 := by
    have hval : betaPrefixLower18.hSum 4 1 (RatQ.ofNat 0) = ⟨25, 12⟩ := by decide +kernel
    rw [hval]; unfold RatQ.val harmonicSum
    rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]; simp; norm_num
  have hfac_le : (((RatQ.ofNat 1).sub ((betaPrefixLower18.hSum 4 1 (RatQ.ofNat 0)).div b)).to18Lo : ℝ) / (SW18 : ℝ) ≤
      1 - harmonicSum 4 / b.val := by
    have hb0 : b.num ≠ 0 := by
      intro h0; unfold RatQ.val at hb_pos; rw [h0] at hb_pos; simp at hb_pos
    have hhwf : (betaPrefixLower18.hSum 4 1 (RatQ.ofNat 0)).WF := by
      have : betaPrefixLower18.hSum 4 1 (RatQ.ofNat 0) = ⟨25, 12⟩ := by decide +kernel
      rw [this]; unfold RatQ.WF; decide
    refine (RatQ.to18Lo_le (RatQ.sub_wf _ _)).trans (le_of_eq ?_)
    rw [RatQ.sub_val (RatQ.ofNat_wf 1) (RatQ.div_wf _ _), RatQ.ofNat_val,
        RatQ.div_val hhwf hb hb0, hhSum]; push_cast; rfl
  set evalEnd : RatQ → ℤ := fun v =>
    let diff := v.sub r
    if !diff.isNonneg then 0
    else
      let xLo := expNegLo18 diff.num.toNat diff.den
      let xHi := expNegHi18 diff.num.toNat diff.den
      let inner := p1Lo - mulHi18 xHi p2Hi
      if bleInt inner 0 then 0
      else mulLo18 (mulLo18 xLo xLo) inner
  set lo := if bleInt (evalEnd uLo) (evalEnd uHi) then evalEnd uLo else evalEnd uHi
  set facLo := ((RatQ.ofNat 1).sub ((betaPrefixLower18.hSum 4 1 (RatQ.ofNat 0)).div b)).to18Lo
  change 0 ≤ (if bleInt lo 0 || bleInt facLo 0 then 0 else mulLo18 lo facLo) ∧
      ((if bleInt lo 0 || bleInt facLo 0 then 0 else mulLo18 lo facLo : ℤ) : ℝ) / (SW18 : ℝ) ≤ _
  by_cases hguard : (bleInt lo 0 || bleInt facLo 0) = true
  · simp only [hguard, ↓reduceIte, Int.cast_zero, zero_div]
    exact ⟨le_rfl, hsum_nn⟩
  · have hgf : (bleInt lo 0 || bleInt facLo 0) = false := Bool.eq_false_iff.mpr hguard
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have hlo_pos : 0 < lo := by
      by_contra hle; push Not at hle
      have h1 : bleInt lo 0 = true := bleInt_iff.mpr hle
      exact hguard (by rw [h1]; rfl)
    have hfac_pos : 0 < facLo := by
      by_contra hle; push Not at hle
      have h1 : bleInt facLo 0 = true := bleInt_iff.mpr hle
      exact hguard (by rw [h1]; simp)
    have he1_pos : 0 < evalEnd uLo := by
      dsimp [lo] at hlo_pos; split_ifs at hlo_pos with h
      · exact hlo_pos
      · have : evalEnd uHi < evalEnd uLo := by
          by_contra hge; push Not at hge; exact h (bleInt_iff.mpr hge)
        lia
    have he2_pos : 0 < evalEnd uHi := by
      dsimp [lo] at hlo_pos; split_ifs at hlo_pos with h
      · have := bleInt_iff.mp h; lia
      · exact hlo_pos
    have hend_eval : ∀ v : RatQ, v.WF → r.val ≤ v.val → v.val - r.val ≤ 1000000 → 0 < evalEnd v →
        (evalEnd v : ℝ) / (SW18 : ℝ) ≤
          ((p1Lo : ℝ) / (SW18 : ℝ)) * (Real.exp (-(v.val - r.val))) ^ 2 -
          ((p2Hi : ℝ) / (SW18 : ℝ)) * (Real.exp (-(v.val - r.val))) ^ 3 := by
      intro v hv hrv hbd hpos
      dsimp [evalEnd] at hpos ⊢
      set diff := v.sub r
      have hdwf : diff.WF := RatQ.sub_wf _ _
      have hdval : diff.val = v.val - r.val := RatQ.sub_val hv hr
      have hdnn : diff.isNonneg = true := by
        rw [RatQ.isNonneg_iff]; refine ⟨?_, hdwf⟩
        have h0 : 0 ≤ diff.val := by linarith
        unfold RatQ.val at h0
        have h1 : (0 : ℝ) ≤ (diff.num : ℝ) := (div_nonneg_iff.mp h0).elim (fun h => h.1)
          (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr hdwf)))
        exact_mod_cast h1
      simp only [hdnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      have hin_pos : 0 < p1Lo - mulHi18 (expNegHi18 diff.num.toNat diff.den) p2Hi := by
        by_contra hle; push Not at hle
        simp only [bleInt_iff.mpr hle, ↓reduceIte] at hpos; lia
      have hbin : bleInt (p1Lo - mulHi18 (expNegHi18 diff.num.toNat diff.den) p2Hi) 0 = false := by
        cases h : bleInt (p1Lo - mulHi18 (expNegHi18 diff.num.toNat diff.den) p2Hi) 0
        · rfl
        · have := bleInt_iff.mp h; lia
      simp only [hbin, Bool.false_eq_true, ↓reduceIte]
      have hsmall : 16 * diff.num.toNat ≤ diff.den * 2 ^ 64 := by
        have hd_le : diff.val ≤ 1000000 := by linarith
        unfold RatQ.val at hd_le
        have hn : (diff.num.toNat : ℝ) = (diff.num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (RatQ.isNonneg_iff.mp hdnn).1
        rw [div_le_iff₀ (Nat.cast_pos.mpr hdwf), ← hn] at hd_le
        have hN : diff.num.toNat ≤ 1000000 * diff.den := by exact_mod_cast hd_le
        lia
      have hxLo := expNegLo18_sound hdwf hsmall
      have hxHi := expNegHi18_sound diff.num.toNat hdwf
      have harg : -((diff.num.toNat : ℝ) / (diff.den : ℝ)) = -(v.val - r.val) := by
        rw [← hdval]; unfold RatQ.val
        have hn : (diff.num.toNat : ℝ) = (diff.num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (RatQ.isNonneg_iff.mp hdnn).1
        rw [hn]
      rw [harg] at hxLo hxHi
      set x := Real.exp (-(v.val - r.val))
      have hxx_nn : 0 ≤ mulLo18 (expNegLo18 diff.num.toNat diff.den) (expNegLo18 diff.num.toNat diff.den) := by
        unfold mulLo18; exact Int.ediv_nonneg (mul_nonneg hxLo.1 hxLo.1) SW18_pos.le
      have hxx_le : (mulLo18 (expNegLo18 diff.num.toNat diff.den) (expNegLo18 diff.num.toNat diff.den) : ℝ) / (SW18 : ℝ) ≤ x ^ 2 := by
        rw [sq]; exact mulLo18_sound hxLo.1 hxLo.1 hxLo.2 hxLo.2
      have hinner_le : ((p1Lo - mulHi18 (expNegHi18 diff.num.toNat diff.den) p2Hi : ℤ) : ℝ) / (SW18 : ℝ) ≤
          (p1Lo : ℝ) / (SW18 : ℝ) - x * ((p2Hi : ℝ) / (SW18 : ℝ)) := by
        rw [Int.cast_sub, sub_div]
        have hm := mulHi18_sound (Real.exp_pos _).le hp2_nn hxHi le_rfl
        linarith
      exact (mulLo18_sound hxx_nn hin_pos.le hxx_le hinner_le).trans (le_of_eq (by ring))
    have h1 := hend_eval uLo huLo hr_le (by linarith) he1_pos
    have h2 := hend_eval uHi huHi (by linarith) huHi_bd he2_pos
    have hlo_min : (lo : ℝ) / (SW18 : ℝ) ≤
        min (((p1Lo : ℝ) / (SW18 : ℝ)) * (Real.exp (-(uHi.val - r.val))) ^ 2 -
             ((p2Hi : ℝ) / (SW18 : ℝ)) * (Real.exp (-(uHi.val - r.val))) ^ 3)
            (((p1Lo : ℝ) / (SW18 : ℝ)) * (Real.exp (-(uLo.val - r.val))) ^ 2 -
             ((p2Hi : ℝ) / (SW18 : ℝ)) * (Real.exp (-(uLo.val - r.val))) ^ 3) := by
      refine le_min ?_ ?_
      · have hle : lo ≤ evalEnd uHi := by
          dsimp [lo]; split_ifs with h
          · exact bleInt_iff.mp h
          · exact le_rfl
        exact (div_le_div_of_nonneg_right (Int.cast_le.mpr hle) hS.le).trans h2
      · have hle : lo ≤ evalEnd uLo := by
          dsimp [lo]; split_ifs with h
          · exact le_rfl
          · by_contra hgt; push Not at hgt; exact h (bleInt_iff.mpr hgt.le)
        exact (div_le_div_of_nonneg_right (Int.cast_le.mpr hle) hS.le).trans h1
    have hcubic := cubic_min_at_endpoints hp1_nn hp2_nn (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (by linarith : -(uHi.val - r.val) ≤ -(u - r.val)))
      (Real.exp_le_exp.mpr (by linarith : -(u - r.val) ≤ -(uLo.val - r.val)))
    have hlo_u : (lo : ℝ) / (SW18 : ℝ) ≤
        Real.exp (-(2 * (u - r.val))) * normPrimePowerReal 1 r.val -
        Real.exp (-(3 * (u - r.val))) * normPrimePowerReal 2 r.val := by
      have hpow2 : (Real.exp (-(u - r.val))) ^ 2 = Real.exp (-(2 * (u - r.val))) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hpow3 : (Real.exp (-(u - r.val))) ^ 3 = Real.exp (-(3 * (u - r.val))) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hstep := hlo_min.trans hcubic
      rw [hpow2, hpow3] at hstep
      have hmono1 : ((p1Lo : ℝ) / (SW18 : ℝ)) * Real.exp (-(2 * (u - r.val))) ≤
          Real.exp (-(2 * (u - r.val))) * normPrimePowerReal 1 r.val := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hp1.2.2.1 (Real.exp_pos _).le
      have hmono2 : Real.exp (-(3 * (u - r.val))) * normPrimePowerReal 2 r.val ≤
          ((p2Hi : ℝ) / (SW18 : ℝ)) * Real.exp (-(3 * (u - r.val))) := by
        rw [mul_comm ((p2Hi : ℝ) / (SW18 : ℝ))]; exact mul_le_mul_of_nonneg_left hp2.2.2.2 (Real.exp_pos _).le
      linarith
    refine ⟨by unfold mulLo18; exact Int.ediv_nonneg (mul_nonneg hlo_pos.le hfac_pos.le) SW18_pos.le, ?_⟩
    have hmul := mulLo18_sound hlo_pos.le hfac_pos.le hlo_u hfac_le
    rw [mul_comm] at hmul
    exact hmul.trans hsum_ge


end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
