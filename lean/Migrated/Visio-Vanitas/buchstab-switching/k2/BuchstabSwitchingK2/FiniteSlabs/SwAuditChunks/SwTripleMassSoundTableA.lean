import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundMomentsB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `poly7Coeffs`, `evalPoly7Diff`, `buildRTable`, `seek*`, and `RemBlkExp` (`SwTripleMassSoundTableA.lean (Sections 0-4.5)`)

Layer 3 of the `SwTripleMassCore` soundness bridge:
1. Unified surrogate bin measure `binSurrMass` and `gridBinMassBoundsN_sound`.
2. Degree-6 Taylor remainder bounds (`poly7Coeffs_sound`, `evalPoly7Diff_sound`, `evalPoly7Diff_sum_le`).
3. Stepped block removal exponentials (`RemBlkExpValid`, `initRemBlkExpNat_valid`,
   `stepRemBlkExpNat_valid`, `evalBlockRemFromExp_lin_sound`, `evalBlockRemFromExp_quad_sound`).
4. Stepped decaying exponential contraction (`fsiR ∣ 128`), `RTable` prefix/block invariants
   (`buildRTable_spec`), exact pointer lookup (`seekFwd_spec`, `seekRev_spec`), and global
   across-block monotonicity of the removal integrand on `(19 * fsiR, kEnd]`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

noncomputable section

/-! ## Section 0: Small Pure Arithmetic Helpers -/

private lemma bleInt_iff_t {a b : ℤ} : bleInt a b = true ↔ a ≤ b := by
  unfold bleInt; cases a <;> cases b <;> simp <;> lia

private lemma int_cast_nonneg_t {x : ℤ} (h : 0 ≤ x) : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h

private lemma ratQ_neg_wf {q : RatQ} (hq : q.WF) : (⟨-q.num, q.den⟩ : RatQ).WF := hq

private lemma ratQ_neg_val (q : RatQ) : (⟨-q.num, q.den⟩ : RatQ).val = -q.val := by
  unfold RatQ.val; dsimp only; rw [Int.cast_neg, neg_div]

private lemma ratQ_num_ne_zero_of_pos {q : RatQ} (hq : 0 < q.val) : q.num ≠ 0 := by
  intro h0; unfold RatQ.val at hq; rw [h0] at hq; simp at hq

lemma mulHiN_le_exact_add (a b : ℕ) :
    (mulHiN a b : ℝ) / (S18N : ℝ) ≤ ((a : ℝ) / (S18N : ℝ)) * ((b : ℝ) / (S18N : ℝ)) + 1 / (S18N : ℝ) := by
  unfold mulHiN
  have hS := S18N_real_pos
  have h := floorDivN_le (a * b + S18N - 1) S18N_pos
  have h1 : ((a * b + S18N - 1 : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) + (S18N : ℝ) := by
    have : a * b + S18N - 1 ≤ a * b + S18N := Nat.sub_le _ _
    exact_mod_cast this
  have h2 : (((a * b + S18N - 1) / S18N : ℕ) : ℝ) ≤ ((a : ℝ) * (b : ℝ) + (S18N : ℝ)) / (S18N : ℝ) :=
    h.trans (div_le_div_of_nonneg_right h1 hS.le)
  have h3 := div_le_div_of_nonneg_right h2 hS.le
  refine h3.trans (le_of_eq ?_); field_simp [hS.ne']

lemma expPosLo18_toNat_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30) :
    ((expPosLo18 num den).toNat : ℝ) / (S18N : ℝ) ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  have h := expPosLo18_tm_sound hden hsmall
  have hcast : ((expPosLo18 num den).toNat : ℝ) = (expPosLo18 num den : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h.1
  rw [hcast, S18N_real_eq]; exact h.2

lemma expPosHi18_toNat_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ ((expPosHi18 num den).toNat : ℝ) / (S18N : ℝ) := by
  have h := expPosHi18_tm_sound hden hsmall
  have hcast : ((expPosHi18 num den).toNat : ℝ) = (expPosHi18 num den : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h.1
  rw [hcast, S18N_real_eq]; exact h.2

lemma expNegHi18_toNat_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ ((expNegHi18 num den).toNat : ℝ) / (S18N : ℝ) := by
  have h := expNegHi18_sound num hden
  have hnn : (0 : ℤ) ≤ expNegHi18 num den := by
    have h1 : (0 : ℝ) ≤ (expNegHi18 num den : ℝ) := by
      have := mul_nonneg ((Real.exp_pos _).le.trans h) SW18_real_pos.le
      rwa [div_mul_cancel₀ _ SW18_real_pos.ne'] at this
    exact_mod_cast h1
  have hcast : ((expNegHi18 num den).toNat : ℝ) = (expNegHi18 num den : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hcast, S18N_real_eq]; exact h

lemma expNegLo18_toNat_sound {num den : ℕ} (hden : 0 < den) (hsmall : num ≤ 1000000 * den) :
    ((expNegLo18 num den).toNat : ℝ) / (S18N : ℝ) ≤ Real.exp (-((num : ℝ) / (den : ℝ))) := by
  have h := expNegLo18_sound hden (by lia : 16 * num ≤ den * 2 ^ 64)
  have hcast : ((expNegLo18 num den).toNat : ℝ) = (expNegLo18 num den : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h.1
  rw [hcast, S18N_real_eq]; exact h.2

lemma expNegHi18_toNat_le_add {num den : ℕ} (hden : 0 < den) (hbd : num ≤ 10000 * den) :
    ((expNegHi18 num den).toNat : ℝ) / (S18N : ℝ) ≤
      Real.exp (-((num : ℝ) / (den : ℝ))) + 1 / (10 : ℝ) ^ 14 := by
  have h1 := expNegHi18_sound num hden
  have h2 := expNegHi18_le_exp_add hden hbd
  have hnn : (0 : ℤ) ≤ expNegHi18 num den := by
    have hp : (0 : ℝ) ≤ (expNegHi18 num den : ℝ) := by
      have := mul_nonneg ((Real.exp_pos _).le.trans h1) SW18_real_pos.le
      rwa [div_mul_cancel₀ _ SW18_real_pos.ne'] at this
    exact_mod_cast hp
  have hcast : ((expNegHi18 num den).toNat : ℝ) = (expNegHi18 num den : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hcast, S18N_real_eq]; exact h2

/-! ## Section 1: Unified Surrogate Bin Measure `binSurrMass` & `gridBinMassBoundsN` -/

/-- Unified per-bin surrogate mass: exact certified reciprocal upper bound on `k ≤ 19 * fsi`,
    exact `log(k / (k - 1))` on `k > 19 * fsi`. -/
def binSurrMass (fsi k : ℕ) : ℝ :=
  if k ≤ 19 * fsi then
    (sumInv128GroupNat inv128Val ((k - 1) * (128 / fsi) + 1) (128 / fsi) 0 : ℝ) / (S18N : ℝ)
  else
    binLogMass k

theorem binSurrMass_nonneg {fsi k : ℕ} (hk : 2 ≤ k) : 0 ≤ binSurrMass fsi k := by
  unfold binSurrMass
  split_ifs
  · positivity
  · unfold binLogMass
    refine Real.log_nonneg ?_
    rw [one_le_div (Nat.cast_pos.mpr (by lia))]
    exact_mod_cast (show k - 1 ≤ k by lia)

theorem binPrimeMass_le_binSurrMass_of_le {fsi k : ℕ}
    (hfsi : 0 < fsi) (hdiv : fsi ∣ 128) (hlo : 4 * fsi < k) (hhi : k ≤ 19 * fsi) :
    binPrimeMass fsi k ≤ binSurrMass fsi k := by
  unfold binSurrMass binPrimeMass
  simp only [hhi, ↓reduceIte]
  exact sumInv128GroupNat_valid hfsi hdiv hlo hhi

theorem gridBinMassBoundsN_sound {fsi k : ℕ} (hk : 2 ≤ k) :
    let b := gridBinMassBoundsN inv128Val fsi k
    (b.1 : ℝ) / (S18N : ℝ) ≤ binSurrMass fsi k ∧
      binSurrMass fsi k ≤ (b.2 : ℝ) / (S18N : ℝ) := by
  dsimp only [gridBinMassBoundsN, binSurrMass]
  split_ifs with h
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨fastLogRatioLo18_sound hk, fastLogRatioHi18_sound hk⟩

/-! ## Section 2: `poly7Coeffs` & `evalPoly7Diff` Soundness -/

theorem ratPow_spec {x : RatQ} (hx : x.WF) :
    ∀ n : ℕ, (ratPow x n).WF ∧ (ratPow x n).val = x.val ^ n
  | 0 => ⟨by unfold ratPow RatQ.WF; decide, by unfold ratPow RatQ.val; norm_num⟩
  | n + 1 => by
    obtain ⟨hwf, hval⟩ := ratPow_spec hx n
    refine ⟨RatQ.mul_wf _ _, ?_⟩
    unfold ratPow
    rw [RatQ.mul_val hwf hx, hval, pow_succ]

private lemma taylor6_inv_le {δ y : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hyLo : -δ ≤ y) (hyHi : y ≤ δ) :
    (1 / (1 + y) ≤ (1 - y + y ^ 2 - y ^ 3 + y ^ 4 - y ^ 5) + y ^ 6 * (1 / (1 - δ))) ∧
    (1 / (1 + y) ^ 2 ≤ (1 - 2 * y + 3 * y ^ 2 - 4 * y ^ 3 + 5 * y ^ 4 - 6 * y ^ 5) +
      y ^ 6 * ((7 + 6 * δ) / (1 - δ) ^ 2)) ∧
    (1 / (1 + y) ^ 3 ≤ (1 - 3 * y + 6 * y ^ 2 - 10 * y ^ 3 + 15 * y ^ 4 - 21 * y ^ 5) +
      y ^ 6 * ((28 + 48 * δ + 21 * δ ^ 2) / (1 - δ) ^ 3)) ∧
    (1 / (1 + y) ^ 4 ≤ (1 - 4 * y + 10 * y ^ 2 - 20 * y ^ 3 + 35 * y ^ 4 - 56 * y ^ 5) +
      y ^ 6 * ((84 + 216 * δ + 189 * δ ^ 2 + 56 * δ ^ 3) / (1 - δ) ^ 4)) := by
  have h1d : 0 < 1 - δ := by linarith
  have h1y : 1 - δ ≤ 1 + y := by linarith
  have h1y_pos : 0 < 1 + y := h1d.trans_le h1y
  have hy6 : 0 ≤ y ^ 6 := by positivity
  have hy2 : y ^ 2 ≤ δ ^ 2 := by nlinarith
  have hy3 : y ^ 3 ≤ δ ^ 3 := by
    by_cases hy0 : 0 ≤ y
    · nlinarith
    · have : y ^ 3 ≤ 0 := by nlinarith [sq_nonneg y]
      have : 0 ≤ δ ^ 3 := by positivity
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hid : 1 / (1 + y) - (1 - y + y ^ 2 - y ^ 3 + y ^ 4 - y ^ 5) = y ^ 6 * (1 / (1 + y)) := by
      field_simp [h1y_pos.ne']; ring
    have hdiv : 1 / (1 + y) ≤ 1 / (1 - δ) := one_div_le_one_div_of_le h1d h1y
    have := mul_le_mul_of_nonneg_left hdiv hy6
    linarith only [hid, this]
  · have hid : 1 / (1 + y) ^ 2 - (1 - 2 * y + 3 * y ^ 2 - 4 * y ^ 3 + 5 * y ^ 4 - 6 * y ^ 5) =
        y ^ 6 * ((7 + 6 * y) / (1 + y) ^ 2) := by
      field_simp [h1y_pos.ne']; ring
    have hnum_nn : 0 ≤ 7 + 6 * y := by linarith
    have hnum_le : 7 + 6 * y ≤ 7 + 6 * δ := by linarith
    have hden_le : (1 - δ) ^ 2 ≤ (1 + y) ^ 2 := pow_le_pow_left₀ h1d.le h1y 2
    have hdiv : (7 + 6 * y) / (1 + y) ^ 2 ≤ (7 + 6 * δ) / (1 - δ) ^ 2 :=
      div_le_div₀ (by linarith) hnum_le (pow_pos h1d 2) hden_le
    have := mul_le_mul_of_nonneg_left hdiv hy6
    linarith only [hid, this]
  · have hid : 1 / (1 + y) ^ 3 - (1 - 3 * y + 6 * y ^ 2 - 10 * y ^ 3 + 15 * y ^ 4 - 21 * y ^ 5) =
        y ^ 6 * ((28 + 48 * y + 21 * y ^ 2) / (1 + y) ^ 3) := by
      field_simp [h1y_pos.ne']; ring
    have hnum_nn : 0 ≤ 28 + 48 * y + 21 * y ^ 2 := by
      have : 28 + 48 * y + 21 * y ^ 2 = 21 * (y + 8 / 7) ^ 2 + 4 / 7 := by ring
      nlinarith [sq_nonneg (y + 8 / 7)]
    have hnum_le : 28 + 48 * y + 21 * y ^ 2 ≤ 28 + 48 * δ + 21 * δ ^ 2 := by linarith
    have hden_le : (1 - δ) ^ 3 ≤ (1 + y) ^ 3 := pow_le_pow_left₀ h1d.le h1y 3
    have hdiv : (28 + 48 * y + 21 * y ^ 2) / (1 + y) ^ 3 ≤ (28 + 48 * δ + 21 * δ ^ 2) / (1 - δ) ^ 3 :=
      div_le_div₀ (by positivity) hnum_le (pow_pos h1d 3) hden_le
    have := mul_le_mul_of_nonneg_left hdiv hy6
    linarith only [hid, this]
  · have hid : 1 / (1 + y) ^ 4 - (1 - 4 * y + 10 * y ^ 2 - 20 * y ^ 3 + 35 * y ^ 4 - 56 * y ^ 5) =
        y ^ 6 * ((84 + 216 * y + 189 * y ^ 2 + 56 * y ^ 3) / (1 + y) ^ 4) := by
      field_simp [h1y_pos.ne']; ring
    have hnum_nn : 0 ≤ 84 + 216 * y + 189 * y ^ 2 + 56 * y ^ 3 := by
      set w := 1 + y
      have hw : 84 + 216 * y + 189 * y ^ 2 + 56 * y ^ 3 = 1 + 6 * w + 21 * w ^ 2 + 56 * w ^ 3 := by
        dsimp [w]; ring
      rw [hw]; positivity
    have hnum_le : 84 + 216 * y + 189 * y ^ 2 + 56 * y ^ 3 ≤ 84 + 216 * δ + 189 * δ ^ 2 + 56 * δ ^ 3 := by
      linarith
    have hden_le : (1 - δ) ^ 4 ≤ (1 + y) ^ 4 := pow_le_pow_left₀ h1d.le h1y 4
    have hdiv : (84 + 216 * y + 189 * y ^ 2 + 56 * y ^ 3) / (1 + y) ^ 4 ≤
        (84 + 216 * δ + 189 * δ ^ 2 + 56 * δ ^ 3) / (1 - δ) ^ 4 :=
      div_le_div₀ (by positivity) hnum_le (pow_pos h1d 4) hden_le
    have := mul_le_mul_of_nonneg_left hdiv hy6
    linarith only [hid, this]

/-- Soundness of `poly7Coeffs`: produces 7 real coefficients enclosed by `cs.c0 .. cs.c6` whose
    degree-6 polynomial in `(x - t)` upper-bounds `∑_{j=1}^4 A_j / u^j` for all `u ∈ [uMin, uMax]`. -/
private lemma poly7_rew_algebra (isLin : Bool) {a1 a2 a3 a4 u0 r dx δ : ℝ}
    (hu0 : u0 ≠ 0) (h1d : 1 - δ ≠ 0) :
    let y := r * dx / u0
    let c (m : ℕ) :=
      let s := a1 * (combNat 1 m : ℝ) * r ^ m / u0 ^ (1 + m) +
               a2 * (combNat 2 m : ℝ) * r ^ m / u0 ^ (2 + m) +
               a3 * (combNat 3 m : ℝ) * r ^ m / u0 ^ (3 + m) +
               (if isLin then 0 else a4 * (combNat 4 m : ℝ) * r ^ m / u0 ^ (4 + m))
      if m % 2 = 0 then s else -s
    a1 / u0 * ((1 - y + y ^ 2 - y ^ 3 + y ^ 4 - y ^ 5) + y ^ 6 * (1 / (1 - δ))) +
    a2 / u0 ^ 2 * ((1 - 2 * y + 3 * y ^ 2 - 4 * y ^ 3 + 5 * y ^ 4 - 6 * y ^ 5) +
      y ^ 6 * ((7 + 6 * δ) / (1 - δ) ^ 2)) +
    a3 / u0 ^ 3 * ((1 - 3 * y + 6 * y ^ 2 - 10 * y ^ 3 + 15 * y ^ 4 - 21 * y ^ 5) +
      y ^ 6 * ((28 + 48 * δ + 21 * δ ^ 2) / (1 - δ) ^ 3)) +
    (if isLin then 0 else a4 / u0 ^ 4 *
      ((1 - 4 * y + 10 * y ^ 2 - 20 * y ^ 3 + 35 * y ^ 4 - 56 * y ^ 5) +
        y ^ 6 * ((84 + 216 * δ + 189 * δ ^ 2 + 56 * δ ^ 3) / (1 - δ) ^ 4))) =
    c 0 + c 1 * dx + c 2 * dx ^ 2 + c 3 * dx ^ 3 + c 4 * dx ^ 4 + c 5 * dx ^ 5 +
    (a1 * 1 * r ^ 6 / (u0 ^ 7 * (1 - δ)) +
     a2 * (7 + 6 * δ) * r ^ 6 / (u0 ^ 8 * (1 - δ) ^ 2) +
     a3 * (28 + 48 * δ + 21 * δ ^ 2) * r ^ 6 / (u0 ^ 9 * (1 - δ) ^ 3) +
     if isLin then 0 else
       a4 * (84 + 216 * δ + 189 * δ ^ 2 + 56 * δ ^ 3) * r ^ 6 / (u0 ^ 10 * (1 - δ) ^ 4)) * dx ^ 6 := by
  intro y c
  have hrew1 : a1 / u0 * ((1 - y + y ^ 2 - y ^ 3 + y ^ 4 - y ^ 5) + y ^ 6 * (1 / (1 - δ))) =
      a1 / u0 - a1 * r / u0 ^ 2 * dx + a1 * r ^ 2 / u0 ^ 3 * dx ^ 2 -
      a1 * r ^ 3 / u0 ^ 4 * dx ^ 3 + a1 * r ^ 4 / u0 ^ 5 * dx ^ 4 -
      a1 * r ^ 5 / u0 ^ 6 * dx ^ 5 + a1 * r ^ 6 / (u0 ^ 7 * (1 - δ)) * dx ^ 6 := by
    dsimp only [y]; field_simp [hu0, h1d]
  have hrew2 : a2 / u0 ^ 2 * ((1 - 2 * y + 3 * y ^ 2 - 4 * y ^ 3 + 5 * y ^ 4 - 6 * y ^ 5) +
        y ^ 6 * ((7 + 6 * δ) / (1 - δ) ^ 2)) =
      a2 / u0 ^ 2 - a2 * 2 * r / u0 ^ 3 * dx + a2 * 3 * r ^ 2 / u0 ^ 4 * dx ^ 2 -
      a2 * 4 * r ^ 3 / u0 ^ 5 * dx ^ 3 + a2 * 5 * r ^ 4 / u0 ^ 6 * dx ^ 4 -
      a2 * 6 * r ^ 5 / u0 ^ 7 * dx ^ 5 + a2 * (7 + 6 * δ) * r ^ 6 / (u0 ^ 8 * (1 - δ) ^ 2) * dx ^ 6 := by
    dsimp only [y]; field_simp [hu0, h1d]
  have hrew3 : a3 / u0 ^ 3 * ((1 - 3 * y + 6 * y ^ 2 - 10 * y ^ 3 + 15 * y ^ 4 - 21 * y ^ 5) +
        y ^ 6 * ((28 + 48 * δ + 21 * δ ^ 2) / (1 - δ) ^ 3)) =
      a3 / u0 ^ 3 - a3 * 3 * r / u0 ^ 4 * dx + a3 * 6 * r ^ 2 / u0 ^ 5 * dx ^ 2 -
      a3 * 10 * r ^ 3 / u0 ^ 6 * dx ^ 3 + a3 * 15 * r ^ 4 / u0 ^ 7 * dx ^ 4 -
      a3 * 21 * r ^ 5 / u0 ^ 8 * dx ^ 5 + a3 * (28 + 48 * δ + 21 * δ ^ 2) * r ^ 6 / (u0 ^ 9 * (1 - δ) ^ 3) * dx ^ 6 := by
    dsimp only [y]; field_simp [hu0, h1d]
  have hrew4 : a4 / u0 ^ 4 * ((1 - 4 * y + 10 * y ^ 2 - 20 * y ^ 3 + 35 * y ^ 4 - 56 * y ^ 5) +
        y ^ 6 * ((84 + 216 * δ + 189 * δ ^ 2 + 56 * δ ^ 3) / (1 - δ) ^ 4)) =
      a4 / u0 ^ 4 - a4 * 4 * r / u0 ^ 5 * dx + a4 * 10 * r ^ 2 / u0 ^ 6 * dx ^ 2 -
      a4 * 20 * r ^ 3 / u0 ^ 7 * dx ^ 3 + a4 * 35 * r ^ 4 / u0 ^ 8 * dx ^ 4 -
      a4 * 56 * r ^ 5 / u0 ^ 9 * dx ^ 5 + a4 * (84 + 216 * δ + 189 * δ ^ 2 + 56 * δ ^ 3) * r ^ 6 / (u0 ^ 10 * (1 - δ) ^ 4) * dx ^ 6 := by
    dsimp only [y]; field_simp [hu0, h1d]
  dsimp only [c, combNat]
  cases isLin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    norm_num only
    simp only [↓reduceIte]
    rw [hrew1, hrew2, hrew3, hrew4]
    ring
  · simp only [↓reduceIte, add_zero]
    norm_num only
    simp only [↓reduceIte]
    rw [hrew1, hrew2, hrew3]
    ring

theorem poly7Coeffs_sound {A : QuadCoeff4} {isLin : Bool} {uMin uMax rScale : RatQ}
    (ha1w : A.a1.WF) (ha2w : A.a2.WF) (ha3w : A.a3.WF) (ha4w : A.a4.WF)
    (ha1 : 0 ≤ A.a1.val) (ha2 : 0 ≤ A.a2.val) (ha3 : 0 ≤ A.a3.val) (ha4 : 0 ≤ A.a4.val)
    (huMinW : uMin.WF) (huMaxW : uMax.WF) (hrW : rScale.WF)
    (huMinPos : 0 < uMin.val) (huLe : uMin.val ≤ uMax.val) (_hrPos : 0 < rScale.val) :
    let u0 := (uMin.val + uMax.val) / 2
    let cs := poly7Coeffs A isLin uMin uMax rScale
    ∃ c0 c1 c2 c3 c4 c5 c6 : ℝ,
      cs.c0.Mem c0 ∧ cs.c1.Mem c1 ∧ cs.c2.Mem c2 ∧ cs.c3.Mem c3 ∧
      cs.c4.Mem c4 ∧ cs.c5.Mem c5 ∧ cs.c6.Mem c6 ∧
      ∀ u x t : ℝ, uMin.val ≤ u → u ≤ uMax.val → u = u0 + rScale.val * (x - t) →
        A.a1.val / u + A.a2.val / u ^ 2 + A.a3.val / u ^ 3 + (if isLin then 0 else A.a4.val / u ^ 4) ≤
          c0 + c1 * (x - t) + c2 * (x - t) ^ 2 + c3 * (x - t) ^ 3 +
          c4 * (x - t) ^ 4 + c5 * (x - t) ^ 5 + c6 * (x - t) ^ 6 := by
  intro u0R cs
  have hu0R_pos : 0 < u0R := by dsimp [u0R]; linarith
  have hsum_pos : 0 < uMin.val + uMax.val := by linarith
  set u0Q := (uMin.add uMax).div (RatQ.ofNat 2)
  have hu0Q_wf : u0Q.WF := RatQ.div_wf _ _
  have hu0Q_val : u0Q.val = u0R := by
    dsimp [u0Q, u0R]
    rw [RatQ.div_val (RatQ.add_wf _ _) (RatQ.ofNat_wf 2) (by unfold RatQ.ofNat; decide),
        RatQ.add_val huMinW huMaxW, RatQ.ofNat_val]; push_cast; rfl
  have hu0Q_pos : 0 < u0Q.val := by rw [hu0Q_val]; exact hu0R_pos
  set deltaQ := (uMax.sub uMin).div (uMax.add uMin)
  have hdeltaQ_wf : deltaQ.WF := RatQ.div_wf _ _
  have hadd_pos : 0 < (uMax.add uMin).val := by rw [RatQ.add_val huMaxW huMinW]; linarith
  have hdeltaQ_val : deltaQ.val = (uMax.val - uMin.val) / (uMax.val + uMin.val) := by
    dsimp [deltaQ]
    rw [RatQ.div_val (RatQ.sub_wf _ _) (RatQ.add_wf _ _) (ratQ_num_ne_zero_of_pos hadd_pos),
        RatQ.sub_val huMaxW huMinW, RatQ.add_val huMaxW huMinW]
  have hδ0 : 0 ≤ deltaQ.val := by rw [hdeltaQ_val]; exact div_nonneg (by linarith) (by linarith)
  have hδ1 : deltaQ.val < 1 := by
    rw [hdeltaQ_val, div_lt_one (by linarith)]; linarith
  set omdQ := (RatQ.ofNat 1).sub deltaQ
  have homdQ_wf : omdQ.WF := RatQ.sub_wf _ _
  have homdQ_val : omdQ.val = 1 - deltaQ.val := by
    dsimp [omdQ]; rw [RatQ.sub_val (RatQ.ofNat_wf 1) hdeltaQ_wf, RatQ.ofNat_val]; push_cast; rfl
  have homdQ_pos : 0 < omdQ.val := by rw [homdQ_val]; linarith
  -- Coefficient real values for m = 0..5
  let cmR : ℕ → ℝ := fun m =>
    let s := A.a1.val * (combNat 1 m : ℝ) * rScale.val ^ m / u0R ^ (1 + m) +
             A.a2.val * (combNat 2 m : ℝ) * rScale.val ^ m / u0R ^ (2 + m) +
             A.a3.val * (combNat 3 m : ℝ) * rScale.val ^ m / u0R ^ (3 + m) +
             if isLin then 0 else A.a4.val * (combNat 4 m : ℝ) * rScale.val ^ m / u0R ^ (4 + m)
    if m % 2 = 0 then s else -s
  -- Helper showing each `coeffM m` encloses `cmR m`
  have hcoeff_mem : ∀ m : ℕ,
      let rsM := ratPow rScale m
      let t1 := ((A.a1.mul (RatQ.ofNat (combNat 1 m))).mul rsM).div (ratPow u0Q (1 + m))
      let t2 := ((A.a2.mul (RatQ.ofNat (combNat 2 m))).mul rsM).div (ratPow u0Q (2 + m))
      let t3 := ((A.a3.mul (RatQ.ofNat (combNat 3 m))).mul rsM).div (ratPow u0Q (3 + m))
      let t4 := if isLin then ⟨0, 1⟩ else ((A.a4.mul (RatQ.ofNat (combNat 4 m))).mul rsM).div (ratPow u0Q (4 + m))
      let sumQ := ((t1.add t2).add t3).add t4
      let signedQ : RatQ := if m % 2 == 0 then sumQ else ⟨-sumQ.num, sumQ.den⟩
      (⟨signedQ.to18Lo, signedQ.to18Hi⟩ : IntIv).Mem (cmR m) := by
    intro m
    dsimp only
    have hrs := ratPow_spec hrW m
    have hp_val : ∀ j : ℕ, (ratPow u0Q (j + m)).WF ∧ (ratPow u0Q (j + m)).val = u0R ^ (j + m) ∧ (ratPow u0Q (j + m)).num ≠ 0 := by
      intro j
      obtain ⟨hw, hv⟩ := ratPow_spec hu0Q_wf (j + m)
      rw [hu0Q_val] at hv
      exact ⟨hw, hv, ratQ_num_ne_zero_of_pos (by rw [hv]; exact pow_pos hu0R_pos _)⟩
    have ht1w : (((A.a1.mul (RatQ.ofNat (combNat 1 m))).mul (ratPow rScale m)).div (ratPow u0Q (1 + m))).WF := RatQ.div_wf _ _
    have ht2w : (((A.a2.mul (RatQ.ofNat (combNat 2 m))).mul (ratPow rScale m)).div (ratPow u0Q (2 + m))).WF := RatQ.div_wf _ _
    have ht3w : (((A.a3.mul (RatQ.ofNat (combNat 3 m))).mul (ratPow rScale m)).div (ratPow u0Q (3 + m))).WF := RatQ.div_wf _ _
    have ht4w : (if isLin then (⟨0, 1⟩ : RatQ) else ((A.a4.mul (RatQ.ofNat (combNat 4 m))).mul (ratPow rScale m)).div (ratPow u0Q (4 + m))).WF := by
      cases isLin
      · exact RatQ.div_wf _ _
      · simp [RatQ.WF]
    have hsum_wf : ((((((A.a1.mul (RatQ.ofNat (combNat 1 m))).mul (ratPow rScale m)).div (ratPow u0Q (1 + m))).add
        (((A.a2.mul (RatQ.ofNat (combNat 2 m))).mul (ratPow rScale m)).div (ratPow u0Q (2 + m)))).add
        (((A.a3.mul (RatQ.ofNat (combNat 3 m))).mul (ratPow rScale m)).div (ratPow u0Q (3 + m)))).add
        (if isLin then ⟨0, 1⟩ else ((A.a4.mul (RatQ.ofNat (combNat 4 m))).mul (ratPow rScale m)).div (ratPow u0Q (4 + m)))).WF :=
      RatQ.add_wf _ _
    have hsum_val : ((((((A.a1.mul (RatQ.ofNat (combNat 1 m))).mul (ratPow rScale m)).div (ratPow u0Q (1 + m))).add
        (((A.a2.mul (RatQ.ofNat (combNat 2 m))).mul (ratPow rScale m)).div (ratPow u0Q (2 + m)))).add
        (((A.a3.mul (RatQ.ofNat (combNat 3 m))).mul (ratPow rScale m)).div (ratPow u0Q (3 + m)))).add
        (if isLin then ⟨0, 1⟩ else ((A.a4.mul (RatQ.ofNat (combNat 4 m))).mul (ratPow rScale m)).div (ratPow u0Q (4 + m)))).val =
        A.a1.val * (combNat 1 m : ℝ) * rScale.val ^ m / u0R ^ (1 + m) +
        A.a2.val * (combNat 2 m : ℝ) * rScale.val ^ m / u0R ^ (2 + m) +
        A.a3.val * (combNat 3 m : ℝ) * rScale.val ^ m / u0R ^ (3 + m) +
        if isLin then 0 else A.a4.val * (combNat 4 m : ℝ) * rScale.val ^ m / u0R ^ (4 + m) := by
      rw [RatQ.add_val (RatQ.add_wf _ _) ht4w, RatQ.add_val (RatQ.add_wf _ _) ht3w, RatQ.add_val ht1w ht2w]
      rw [RatQ.div_val (RatQ.mul_wf _ _) (hp_val 1).1 (hp_val 1).2.2, RatQ.mul_val (RatQ.mul_wf _ _) hrs.1,
          RatQ.mul_val ha1w (RatQ.ofNat_wf _), RatQ.ofNat_val, hrs.2, (hp_val 1).2.1]
      rw [RatQ.div_val (RatQ.mul_wf _ _) (hp_val 2).1 (hp_val 2).2.2, RatQ.mul_val (RatQ.mul_wf _ _) hrs.1,
          RatQ.mul_val ha2w (RatQ.ofNat_wf _), RatQ.ofNat_val, hrs.2, (hp_val 2).2.1]
      rw [RatQ.div_val (RatQ.mul_wf _ _) (hp_val 3).1 (hp_val 3).2.2, RatQ.mul_val (RatQ.mul_wf _ _) hrs.1,
          RatQ.mul_val ha3w (RatQ.ofNat_wf _), RatQ.ofNat_val, hrs.2, (hp_val 3).2.1]
      congr 1
      cases isLin
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [RatQ.div_val (RatQ.mul_wf _ _) (hp_val 4).1 (hp_val 4).2.2, RatQ.mul_val (RatQ.mul_wf _ _) hrs.1,
            RatQ.mul_val ha4w (RatQ.ofNat_wf _), RatQ.ofNat_val, hrs.2, (hp_val 4).2.1]
      · simp only [↓reduceIte]; unfold RatQ.val; norm_num
    unfold IntIv.Mem; dsimp only [cmR]
    by_cases hev : m % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte]
      rw [S18N_real_eq, ← hsum_val]
      exact ⟨RatQ.to18Lo_le hsum_wf, RatQ.le_to18Hi hsum_wf⟩
    · simp only [hev, beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte]
      rw [S18N_real_eq, ← hsum_val, ← ratQ_neg_val]
      exact ⟨RatQ.to18Lo_le (ratQ_neg_wf hsum_wf), RatQ.le_to18Hi (ratQ_neg_wf hsum_wf)⟩
  -- Degree-6 upper bound coefficient
  set c6 : ℝ := (cs.c6.hi : ℝ) / (S18N : ℝ)
  have hc6_mem : cs.c6.Mem c6 := by
    unfold IntIv.Mem; dsimp [cs, poly7Coeffs, c6]; exact ⟨le_rfl, le_rfl⟩
  have hc6_ge :
      (A.a1.val * 1 * rScale.val ^ 6 / (u0R ^ 7 * (1 - deltaQ.val)) +
       A.a2.val * (7 + 6 * deltaQ.val) * rScale.val ^ 6 / (u0R ^ 8 * (1 - deltaQ.val) ^ 2) +
       A.a3.val * (28 + 48 * deltaQ.val + 21 * deltaQ.val ^ 2) * rScale.val ^ 6 / (u0R ^ 9 * (1 - deltaQ.val) ^ 3) +
       if isLin then 0 else
         A.a4.val * (84 + 216 * deltaQ.val + 189 * deltaQ.val ^ 2 + 56 * deltaQ.val ^ 3) * rScale.val ^ 6 /
           (u0R ^ 10 * (1 - deltaQ.val) ^ 4)) ≤ c6 := by
    dsimp only [c6, cs, poly7Coeffs]
    rw [S18N_real_eq]
    have hrs6 := ratPow_spec hrW 6
    have hd2_wf : (deltaQ.mul deltaQ).WF := RatQ.mul_wf _ _
    have hd2_val : (deltaQ.mul deltaQ).val = deltaQ.val ^ 2 := by rw [RatQ.mul_val hdeltaQ_wf hdeltaQ_wf, sq]
    have hd3_wf : ((deltaQ.mul deltaQ).mul deltaQ).WF := RatQ.mul_wf _ _
    have hd3_val : ((deltaQ.mul deltaQ).mul deltaQ).val = deltaQ.val ^ 3 := by
      rw [RatQ.mul_val hd2_wf hdeltaQ_wf, hd2_val]; ring
    have hq1_wf : (⟨1, 1⟩ : RatQ).WF := by unfold RatQ.WF; decide
    have hq1_val : (⟨1, 1⟩ : RatQ).val = 1 := by unfold RatQ.val; norm_num
    have hq2_wf : ((RatQ.ofNat 7).add ((RatQ.ofNat 6).mul deltaQ)).WF := RatQ.add_wf _ _
    have hq2_val : ((RatQ.ofNat 7).add ((RatQ.ofNat 6).mul deltaQ)).val = 7 + 6 * deltaQ.val := by
      rw [RatQ.add_val (RatQ.ofNat_wf 7) (RatQ.mul_wf _ _), RatQ.mul_val (RatQ.ofNat_wf 6) hdeltaQ_wf,
          RatQ.ofNat_val, RatQ.ofNat_val]; push_cast; rfl
    have hq3_wf : (((RatQ.ofNat 28).add ((RatQ.ofNat 48).mul deltaQ)).add ((RatQ.ofNat 21).mul (deltaQ.mul deltaQ))).WF :=
      RatQ.add_wf _ _
    have hq3_val : (((RatQ.ofNat 28).add ((RatQ.ofNat 48).mul deltaQ)).add ((RatQ.ofNat 21).mul (deltaQ.mul deltaQ))).val =
        28 + 48 * deltaQ.val + 21 * deltaQ.val ^ 2 := by
      rw [RatQ.add_val (RatQ.add_wf _ _) (RatQ.mul_wf _ _), RatQ.add_val (RatQ.ofNat_wf 28) (RatQ.mul_wf _ _),
          RatQ.mul_val (RatQ.ofNat_wf 48) hdeltaQ_wf, RatQ.mul_val (RatQ.ofNat_wf 21) hd2_wf,
          RatQ.ofNat_val, RatQ.ofNat_val, RatQ.ofNat_val, hd2_val]; push_cast; rfl
    have hq4_wf : ((((RatQ.ofNat 84).add ((RatQ.ofNat 216).mul deltaQ)).add ((RatQ.ofNat 189).mul (deltaQ.mul deltaQ))).add
        ((RatQ.ofNat 56).mul ((deltaQ.mul deltaQ).mul deltaQ))).WF := RatQ.add_wf _ _
    have hq4_val : ((((RatQ.ofNat 84).add ((RatQ.ofNat 216).mul deltaQ)).add ((RatQ.ofNat 189).mul (deltaQ.mul deltaQ))).add
        ((RatQ.ofNat 56).mul ((deltaQ.mul deltaQ).mul deltaQ))).val =
        84 + 216 * deltaQ.val + 189 * deltaQ.val ^ 2 + 56 * deltaQ.val ^ 3 := by
      rw [RatQ.add_val (RatQ.add_wf _ _) (RatQ.mul_wf _ _), RatQ.add_val (RatQ.add_wf _ _) (RatQ.mul_wf _ _),
          RatQ.add_val (RatQ.ofNat_wf 84) (RatQ.mul_wf _ _),
          RatQ.mul_val (RatQ.ofNat_wf 216) hdeltaQ_wf, RatQ.mul_val (RatQ.ofNat_wf 189) hd2_wf,
          RatQ.mul_val (RatQ.ofNat_wf 56) hd3_wf,
          RatQ.ofNat_val, RatQ.ofNat_val, RatQ.ofNat_val, RatQ.ofNat_val, hd2_val, hd3_val]; push_cast; rfl
    have hden_spec : ∀ a b : ℕ,
        ((ratPow u0Q a).mul (ratPow omdQ b)).WF ∧
        ((ratPow u0Q a).mul (ratPow omdQ b)).val = u0R ^ a * (1 - deltaQ.val) ^ b ∧
        ((ratPow u0Q a).mul (ratPow omdQ b)).num ≠ 0 := by
      intro a b
      obtain ⟨hwa, hva⟩ := ratPow_spec hu0Q_wf a
      obtain ⟨hwb, hvb⟩ := ratPow_spec homdQ_wf b
      rw [hu0Q_val] at hva; rw [homdQ_val] at hvb
      have hval : ((ratPow u0Q a).mul (ratPow omdQ b)).val = u0R ^ a * (1 - deltaQ.val) ^ b := by
        rw [RatQ.mul_val hwa hwb, hva, hvb]
      exact ⟨RatQ.mul_wf _ _, hval, ratQ_num_ne_zero_of_pos (by rw [hval]; positivity)⟩
    have hden1_wf : ((ratPow u0Q 7).mul omdQ).WF := RatQ.mul_wf _ _
    have hden1_val : ((ratPow u0Q 7).mul omdQ).val = u0R ^ 7 * (1 - deltaQ.val) := by
      obtain ⟨hw, hv⟩ := ratPow_spec hu0Q_wf 7; rw [hu0Q_val] at hv
      rw [RatQ.mul_val hw homdQ_wf, hv, homdQ_val]
    have hden1_ne : ((ratPow u0Q 7).mul omdQ).num ≠ 0 :=
      ratQ_num_ne_zero_of_pos (by rw [hden1_val]; positivity)
    refine le_trans (le_of_eq ?_) (RatQ.le_to18Hi (RatQ.add_wf _ _))
    have hs4w : (if isLin then (⟨0, 1⟩ : RatQ) else
        ((A.a4.mul ((((RatQ.ofNat 84).add ((RatQ.ofNat 216).mul deltaQ)).add
          ((RatQ.ofNat 189).mul (deltaQ.mul deltaQ))).add
          ((RatQ.ofNat 56).mul ((deltaQ.mul deltaQ).mul deltaQ)))).mul (ratPow rScale 6)).div
          ((ratPow u0Q 10).mul (ratPow omdQ 4))).WF := by
      cases isLin
      · exact RatQ.div_wf _ _
      · simp [RatQ.WF]
    rw [RatQ.add_val (RatQ.add_wf _ _) hs4w, RatQ.add_val (RatQ.add_wf _ _) (RatQ.div_wf _ _),
        RatQ.add_val (RatQ.div_wf _ _) (RatQ.div_wf _ _)]
    rw [RatQ.div_val (RatQ.mul_wf _ _) hden1_wf hden1_ne, RatQ.mul_val (RatQ.mul_wf _ _) hrs6.1,
        RatQ.mul_val ha1w hq1_wf, hq1_val, hrs6.2, hden1_val]
    rw [RatQ.div_val (RatQ.mul_wf _ _) (hden_spec 8 2).1 (hden_spec 8 2).2.2, RatQ.mul_val (RatQ.mul_wf _ _) hrs6.1,
        RatQ.mul_val ha2w hq2_wf, hq2_val, hrs6.2, (hden_spec 8 2).2.1]
    rw [RatQ.div_val (RatQ.mul_wf _ _) (hden_spec 9 3).1 (hden_spec 9 3).2.2, RatQ.mul_val (RatQ.mul_wf _ _) hrs6.1,
        RatQ.mul_val ha3w hq3_wf, hq3_val, hrs6.2, (hden_spec 9 3).2.1]
    symm; congr 1
    cases isLin
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [RatQ.div_val (RatQ.mul_wf _ _) (hden_spec 10 4).1 (hden_spec 10 4).2.2, RatQ.mul_val (RatQ.mul_wf _ _) hrs6.1,
          RatQ.mul_val ha4w hq4_wf, hq4_val, hrs6.2, (hden_spec 10 4).2.1]
    · simp only [↓reduceIte]; unfold RatQ.val; norm_num
  -- Package all 7 coefficients and prove the pointwise polynomial upper bound
  refine ⟨cmR 0, cmR 1, cmR 2, cmR 3, cmR 4, cmR 5, c6,
    hcoeff_mem 0, hcoeff_mem 1, hcoeff_mem 2, hcoeff_mem 3, hcoeff_mem 4, hcoeff_mem 5, hc6_mem, ?_⟩
  intro u x t huLo huHi hu_eq
  set y : ℝ := rScale.val * (x - t) / u0R
  have hu_y : u = u0R * (1 + y) := by
    dsimp [y]; rw [hu_eq]; field_simp [hu0R_pos.ne']
  have hrxt : rScale.val * (x - t) = u - (uMin.val + uMax.val) / 2 := by
    dsimp [u0R] at hu_eq; linarith
  have hyLo : -deltaQ.val ≤ y := by
    dsimp [y]; rw [hdeltaQ_val, hrxt]; dsimp [u0R]
    rw [← neg_div, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hyHi : y ≤ deltaQ.val := by
    dsimp [y]; rw [hdeltaQ_val, hrxt]; dsimp [u0R]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  obtain ⟨ht1, ht2, ht3, ht4⟩ := taylor6_inv_le hδ0 hδ1 hyLo hyHi
  have h1y_pos : 0 < 1 + y := by linarith
  have hterm1 : A.a1.val / u ≤ A.a1.val / u0R * ((1 - y + y ^ 2 - y ^ 3 + y ^ 4 - y ^ 5) + y ^ 6 * (1 / (1 - deltaQ.val))) := by
    rw [hu_y, div_mul_eq_div_div, ← mul_one_div (A.a1.val / u0R)]
    exact mul_le_mul_of_nonneg_left ht1 (div_nonneg ha1 hu0R_pos.le)
  have hterm2 : A.a2.val / u ^ 2 ≤ A.a2.val / u0R ^ 2 *
      ((1 - 2 * y + 3 * y ^ 2 - 4 * y ^ 3 + 5 * y ^ 4 - 6 * y ^ 5) + y ^ 6 * ((7 + 6 * deltaQ.val) / (1 - deltaQ.val) ^ 2)) := by
    rw [hu_y, mul_pow, div_mul_eq_div_div, ← mul_one_div (A.a2.val / u0R ^ 2)]
    exact mul_le_mul_of_nonneg_left ht2 (div_nonneg ha2 (pow_nonneg hu0R_pos.le 2))
  have hterm3 : A.a3.val / u ^ 3 ≤ A.a3.val / u0R ^ 3 *
      ((1 - 3 * y + 6 * y ^ 2 - 10 * y ^ 3 + 15 * y ^ 4 - 21 * y ^ 5) +
        y ^ 6 * ((28 + 48 * deltaQ.val + 21 * deltaQ.val ^ 2) / (1 - deltaQ.val) ^ 3)) := by
    rw [hu_y, mul_pow, div_mul_eq_div_div, ← mul_one_div (A.a3.val / u0R ^ 3)]
    exact mul_le_mul_of_nonneg_left ht3 (div_nonneg ha3 (pow_nonneg hu0R_pos.le 3))
  have hterm4 : (if isLin then 0 else A.a4.val / u ^ 4) ≤
      if isLin then 0 else A.a4.val / u0R ^ 4 *
        ((1 - 4 * y + 10 * y ^ 2 - 20 * y ^ 3 + 35 * y ^ 4 - 56 * y ^ 5) +
          y ^ 6 * ((84 + 216 * deltaQ.val + 189 * deltaQ.val ^ 2 + 56 * deltaQ.val ^ 3) / (1 - deltaQ.val) ^ 4)) := by
    cases isLin
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hu_y, mul_pow, div_mul_eq_div_div, ← mul_one_div (A.a4.val / u0R ^ 4)]
      exact mul_le_mul_of_nonneg_left ht4 (div_nonneg ha4 (pow_nonneg hu0R_pos.le 4))
    · simp only [↓reduceIte, le_rfl]
  have hsum_le := add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
  have hxt6 : 0 ≤ (x - t) ^ 6 := by positivity
  have hc6_term := mul_le_mul_of_nonneg_right hc6_ge hxt6
  have hrew : A.a1.val / u0R * ((1 - y + y ^ 2 - y ^ 3 + y ^ 4 - y ^ 5) + y ^ 6 * (1 / (1 - deltaQ.val))) +
      A.a2.val / u0R ^ 2 * ((1 - 2 * y + 3 * y ^ 2 - 4 * y ^ 3 + 5 * y ^ 4 - 6 * y ^ 5) +
        y ^ 6 * ((7 + 6 * deltaQ.val) / (1 - deltaQ.val) ^ 2)) +
      A.a3.val / u0R ^ 3 * ((1 - 3 * y + 6 * y ^ 2 - 10 * y ^ 3 + 15 * y ^ 4 - 21 * y ^ 5) +
        y ^ 6 * ((28 + 48 * deltaQ.val + 21 * deltaQ.val ^ 2) / (1 - deltaQ.val) ^ 3)) +
      (if isLin then 0 else A.a4.val / u0R ^ 4 *
        ((1 - 4 * y + 10 * y ^ 2 - 20 * y ^ 3 + 35 * y ^ 4 - 56 * y ^ 5) +
          y ^ 6 * ((84 + 216 * deltaQ.val + 189 * deltaQ.val ^ 2 + 56 * deltaQ.val ^ 3) / (1 - deltaQ.val) ^ 4))) =
      cmR 0 + cmR 1 * (x - t) + cmR 2 * (x - t) ^ 2 + cmR 3 * (x - t) ^ 3 +
      cmR 4 * (x - t) ^ 4 + cmR 5 * (x - t) ^ 5 +
      (A.a1.val * 1 * rScale.val ^ 6 / (u0R ^ 7 * (1 - deltaQ.val)) +
       A.a2.val * (7 + 6 * deltaQ.val) * rScale.val ^ 6 / (u0R ^ 8 * (1 - deltaQ.val) ^ 2) +
       A.a3.val * (28 + 48 * deltaQ.val + 21 * deltaQ.val ^ 2) * rScale.val ^ 6 / (u0R ^ 9 * (1 - deltaQ.val) ^ 3) +
       if isLin then 0 else
         A.a4.val * (84 + 216 * deltaQ.val + 189 * deltaQ.val ^ 2 + 56 * deltaQ.val ^ 3) * rScale.val ^ 6 /
           (u0R ^ 10 * (1 - deltaQ.val) ^ 4)) * (x - t) ^ 6 :=
    poly7_rew_algebra isLin (a1 := A.a1.val) (a2 := A.a2.val) (a3 := A.a3.val)
      (a4 := A.a4.val) (u0 := u0R) (r := rScale.val) (dx := x - t) (δ := deltaQ.val)
      hu0R_pos.ne' (by linarith)
  linarith only [hsum_le, hrew, hc6_term]

lemma evalPoly7_pick_sound {cdHi : ℤ} {dH dL : ℕ} {C M : ℝ}
    (hC : C ≤ (cdHi : ℝ) / (S18N : ℝ)) (hM0 : 0 ≤ M)
    (hML : (dL : ℝ) / (S18N : ℝ) ≤ M) (hMH : M ≤ (dH : ℝ) / (S18N : ℝ)) :
    C * M ≤ ((match (generalizing := false) cdHi with | .ofNat v => Int.ofNat (mulHiN v dH) | .negSucc v => -(Int.ofNat (mulLoN (v + 1) dL)) : ℤ) : ℝ) / (S18N : ℝ) := by
  cases cdHi with
  | ofNat v =>
    dsimp only
    change C * M ≤ (mulHiN v dH : ℝ) / (S18N : ℝ)
    have hC' : C ≤ (v : ℝ) / (S18N : ℝ) := by simpa using hC
    have h1 : C * M ≤ ((v : ℝ) / (S18N : ℝ)) * ((dH : ℝ) / (S18N : ℝ)) := by
      have h1a : C * M ≤ ((v : ℝ) / (S18N : ℝ)) * M := mul_le_mul_of_nonneg_right hC' hM0
      have h1b : ((v : ℝ) / (S18N : ℝ)) * M ≤ ((v : ℝ) / (S18N : ℝ)) * ((dH : ℝ) / (S18N : ℝ)) :=
        mul_le_mul_of_nonneg_left hMH (by positivity)
      exact h1a.trans h1b
    exact h1.trans (exact_le_mulHiN v dH)
  | negSucc v =>
    dsimp only
    change C * M ≤ (-((mulLoN (v + 1) dL : ℕ) : ℝ)) / (S18N : ℝ)
    have hC' : C ≤ -(((v + 1 : ℕ) : ℝ) / (S18N : ℝ)) := by
      have : ((Int.negSucc v : ℤ) : ℝ) = -((v + 1 : ℕ) : ℝ) := by simp [Int.cast_negSucc]
      rw [this, neg_div] at hC; exact hC
    have h1 : C * M ≤ (-(((v + 1 : ℕ) : ℝ) / (S18N : ℝ))) * M := mul_le_mul_of_nonneg_right hC' hM0
    have h2 : (-(((v + 1 : ℕ) : ℝ) / (S18N : ℝ))) * M ≤ (-(((v + 1 : ℕ) : ℝ) / (S18N : ℝ))) * ((dL : ℝ) / (S18N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hML (by positivity : (0 : ℝ) ≤ ((v + 1 : ℕ) : ℝ) / (S18N : ℝ))
      linarith
    have h3 := mulLoN_le_exact (v + 1) dL
    rw [neg_div]; linarith only [h1, h2, h3]

/-- Soundness of `evalPoly7Diff` on any finite sum `∑ k ∈ S, w k * P(x - t k)`. -/
theorem evalPoly7Diff_sum_le {cs : Poly7Iv} {xIv : IntIv}
    {c0 c1 c2 c3 c4 c5 c6 x : ℝ}
    (h0 : cs.c0.Mem c0) (h1 : cs.c1.Mem c1) (h2 : cs.c2.Mem c2)
    (h3 : cs.c3.Mem c3) (h4 : cs.c4.Mem c4) (h5 : cs.c5.Mem c5) (h6 : cs.c6.Mem c6)
    (hx : xIv.Mem x)
    {pmHiSp pmHi0 pmLoSp pmLo0 : Pm7}
    {S : Finset ℕ} {w t : ℕ → ℝ} (hw : ∀ k ∈ S, 0 ≤ w k) (ht : ∀ k ∈ S, 0 ≤ t k)
    (hm0 : ((pmLoSp.p0 - pmLo0.p0 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ k ∈ S, w k ∧
           ∑ k ∈ S, w k ≤ ((pmHiSp.p0 - pmHi0.p0 : ℕ) : ℝ) / (S18N : ℝ))
    (hm1 : ((pmLoSp.p1 - pmLo0.p1 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ k ∈ S, w k * t k ∧
           ∑ k ∈ S, w k * t k ≤ ((pmHiSp.p1 - pmHi0.p1 : ℕ) : ℝ) / (S18N : ℝ))
    (hm2 : ((pmLoSp.p2 - pmLo0.p2 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ k ∈ S, w k * t k ^ 2 ∧
           ∑ k ∈ S, w k * t k ^ 2 ≤ ((pmHiSp.p2 - pmHi0.p2 : ℕ) : ℝ) / (S18N : ℝ))
    (hm3 : ((pmLoSp.p3 - pmLo0.p3 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ k ∈ S, w k * t k ^ 3 ∧
           ∑ k ∈ S, w k * t k ^ 3 ≤ ((pmHiSp.p3 - pmHi0.p3 : ℕ) : ℝ) / (S18N : ℝ))
    (hm4 : ((pmLoSp.p4 - pmLo0.p4 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ k ∈ S, w k * t k ^ 4 ∧
           ∑ k ∈ S, w k * t k ^ 4 ≤ ((pmHiSp.p4 - pmHi0.p4 : ℕ) : ℝ) / (S18N : ℝ))
    (hm5 : ((pmLoSp.p5 - pmLo0.p5 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ k ∈ S, w k * t k ^ 5 ∧
           ∑ k ∈ S, w k * t k ^ 5 ≤ ((pmHiSp.p5 - pmHi0.p5 : ℕ) : ℝ) / (S18N : ℝ))
    (hm6 : ((pmLoSp.p6 - pmLo0.p6 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ k ∈ S, w k * t k ^ 6 ∧
           ∑ k ∈ S, w k * t k ^ 6 ≤ ((pmHiSp.p6 - pmHi0.p6 : ℕ) : ℝ) / (S18N : ℝ)) :
    ∑ k ∈ S, w k * (c0 + c1 * (x - t k) + c2 * (x - t k) ^ 2 + c3 * (x - t k) ^ 3 +
        c4 * (x - t k) ^ 4 + c5 * (x - t k) ^ 5 + c6 * (x - t k) ^ 6) ≤
      (evalPoly7Diff cs xIv pmHiSp pmHi0 pmLoSp pmLo0 : ℝ) / (S18N : ℝ) := by
  set D0 := c0 + x * (c1 + x * (c2 + x * (c3 + x * (c4 + x * (c5 + x * c6)))))
  set P1 := c1 + x * (2 * c2 + x * (3 * c3 + x * (4 * c4 + x * (5 * c5 + x * (6 * c6)))))
  set D2 := c2 + x * (3 * c3 + x * (6 * c4 + x * (10 * c5 + x * (15 * c6))))
  set P3 := c3 + x * (4 * c4 + x * (10 * c5 + x * (20 * c6)))
  set D4 := c4 + x * (5 * c5 + x * (15 * c6))
  set P5 := c5 + x * (6 * c6)
  have hexpand : ∑ k ∈ S, w k * (c0 + c1 * (x - t k) + c2 * (x - t k) ^ 2 + c3 * (x - t k) ^ 3 +
      c4 * (x - t k) ^ 4 + c5 * (x - t k) ^ 5 + c6 * (x - t k) ^ 6) =
      D0 * (∑ k ∈ S, w k) + (-P1) * (∑ k ∈ S, w k * t k) + D2 * (∑ k ∈ S, w k * t k ^ 2) +
      (-P3) * (∑ k ∈ S, w k * t k ^ 3) + D4 * (∑ k ∈ S, w k * t k ^ 4) +
      (-P5) * (∑ k ∈ S, w k * t k ^ 5) + c6 * (∑ k ∈ S, w k * t k ^ 6) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [D0, P1, D2, P3, D4, P5]; ring
  rw [hexpand]
  unfold evalPoly7Diff; dsimp only
  set z0 : ℤ := (cs.c0.add (xIv.mul18 (cs.c1.add (xIv.mul18 (cs.c2.add (xIv.mul18
      (cs.c3.add (xIv.mul18 (cs.c4.add (xIv.mul18 (cs.c5.add (xIv.mul18 cs.c6)))))))))))).hi
  set z1 : ℤ := -(cs.c1.add (xIv.mul18 ((cs.c2.scaleNat 2).add (xIv.mul18 ((cs.c3.scaleNat 3).add (xIv.mul18
      ((cs.c4.scaleNat 4).add (xIv.mul18 ((cs.c5.scaleNat 5).add (xIv.mul18 (cs.c6.scaleNat 6))))))))))).lo
  set z2 : ℤ := (cs.c2.add (xIv.mul18 ((cs.c3.scaleNat 3).add (xIv.mul18 ((cs.c4.scaleNat 6).add (xIv.mul18
      ((cs.c5.scaleNat 10).add (xIv.mul18 (cs.c6.scaleNat 15))))))))).hi
  set z3 : ℤ := -(cs.c3.add (xIv.mul18 ((cs.c4.scaleNat 4).add (xIv.mul18
      ((cs.c5.scaleNat 10).add (xIv.mul18 (cs.c6.scaleNat 20))))))).lo
  set z4 : ℤ := (cs.c4.add (xIv.mul18 ((cs.c5.scaleNat 5).add (xIv.mul18 (cs.c6.scaleNat 15))))).hi
  set z5 : ℤ := -(cs.c5.add (xIv.mul18 (cs.c6.scaleNat 6))).lo
  set z6 : ℤ := cs.c6.hi
  have hD0 : D0 ≤ (z0 : ℝ) / (S18N : ℝ) :=
    (IntIv.add_mem h0 (IntIv.mul18_mem hx (IntIv.add_mem h1 (IntIv.mul18_mem hx (IntIv.add_mem h2 (IntIv.mul18_mem hx
      (IntIv.add_mem h3 (IntIv.mul18_mem hx (IntIv.add_mem h4 (IntIv.mul18_mem hx (IntIv.add_mem h5 (IntIv.mul18_mem hx h6)))))))))))).2
  have hP1 : -P1 ≤ (z1 : ℝ) / (S18N : ℝ) := by
    have hm := (IntIv.add_mem h1 (IntIv.mul18_mem hx (IntIv.add_mem (IntIv.scaleNat_mem h2 2) (IntIv.mul18_mem hx (IntIv.add_mem (IntIv.scaleNat_mem h3 3)
      (IntIv.mul18_mem hx (IntIv.add_mem (IntIv.scaleNat_mem h4 4) (IntIv.mul18_mem hx (IntIv.add_mem (IntIv.scaleNat_mem h5 5)
      (IntIv.mul18_mem hx (IntIv.scaleNat_mem h6 6))))))))))).1
    dsimp only [z1, P1]; rw [Int.cast_neg, neg_div]; norm_num at hm ⊢; linarith
  have hD2 : D2 ≤ (z2 : ℝ) / (S18N : ℝ) := by
    have hm := (IntIv.add_mem h2 (IntIv.mul18_mem hx (IntIv.add_mem (IntIv.scaleNat_mem h3 3) (IntIv.mul18_mem hx (IntIv.add_mem (IntIv.scaleNat_mem h4 6)
      (IntIv.mul18_mem hx (IntIv.add_mem (IntIv.scaleNat_mem h5 10) (IntIv.mul18_mem hx (IntIv.scaleNat_mem h6 15))))))))).2
    dsimp only [z2, D2]; norm_num at hm ⊢; exact hm
  have hP3 : -P3 ≤ (z3 : ℝ) / (S18N : ℝ) := by
    have hm := (IntIv.add_mem h3 (IntIv.mul18_mem hx (IntIv.add_mem (IntIv.scaleNat_mem h4 4) (IntIv.mul18_mem hx
      (IntIv.add_mem (IntIv.scaleNat_mem h5 10) (IntIv.mul18_mem hx (IntIv.scaleNat_mem h6 20))))))).1
    dsimp only [z3, P3]; rw [Int.cast_neg, neg_div]; norm_num at hm ⊢; linarith
  have hD4 : D4 ≤ (z4 : ℝ) / (S18N : ℝ) := by
    have hm := (IntIv.add_mem h4 (IntIv.mul18_mem hx (IntIv.add_mem (IntIv.scaleNat_mem h5 5) (IntIv.mul18_mem hx (IntIv.scaleNat_mem h6 15))))).2
    dsimp only [z4, D4]; norm_num at hm ⊢; exact hm
  have hP5 : -P5 ≤ (z5 : ℝ) / (S18N : ℝ) := by
    have hm := (IntIv.add_mem h5 (IntIv.mul18_mem hx (IntIv.scaleNat_mem h6 6))).1
    dsimp only [z5, P5]; rw [Int.cast_neg, neg_div]; norm_num at hm ⊢; linarith
  have hnn : ∀ d : ℕ, 0 ≤ ∑ k ∈ S, w k * t k ^ d := fun d =>
    Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (pow_nonneg (ht k hk) d)
  have hM0 := evalPoly7_pick_sound hD0 (Finset.sum_nonneg hw) hm0.1 hm0.2
  have hM1 := evalPoly7_pick_sound hP1 (by simpa using hnn 1) hm1.1 hm1.2
  have hM2 := evalPoly7_pick_sound hD2 (hnn 2) hm2.1 hm2.2
  have hM3 := evalPoly7_pick_sound hP3 (hnn 3) hm3.1 hm3.2
  have hM4 := evalPoly7_pick_sound hD4 (hnn 4) hm4.1 hm4.2
  have hM5 := evalPoly7_pick_sound hP5 (hnn 5) hm5.1 hm5.2
  have hM6 := evalPoly7_pick_sound h6.2 (hnn 6) hm6.1 hm6.2
  simp only [Int.cast_add, add_div]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hM0 hM1) hM2) hM3) hM4) hM5) hM6).trans_eq ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> congr 2

/-! ## Section 3: Stepped Block Removal Exponentials (`RemBlkExp`) -/

/-- Soundness invariant for `RemBlkExp` at parameter `bSubQ = bSubQNum / bDenF`. -/
def RemBlkExpValid (isLin : Bool) (bMax : ℕ) (bSubQ : ℝ) (st : RemBlkExp) : Prop :=
  st.bMax = bMax ∧
  (let d1 := bSubQ - 4 * (bMax : ℝ)
   (0 ≤ d1 → (st.e2Lo1 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * d1)) ∧
             (st.e2Lo1 ≠ 0 → isLin = false → Real.exp (-(3 * d1)) ≤ (st.e3Hi1 : ℝ) / (S18N : ℝ)) ∧
             Real.exp (-(2 * d1)) ≤ (st.e2HiB0 : ℝ) / (S18N : ℝ)) ∧
   (d1 < 0 → st.e2Lo1 = 0 ∧ st.e3Hi1 = 0 ∧ (st.e2HiB0 : ℝ) / (S18N : ℝ) = 1)) ∧
  (if bMax > 0 then
    let d0 := bSubQ - 4 * ((bMax - 1 : ℕ) : ℝ)
    (0 ≤ d0 → (st.e2Lo0 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * d0)) ∧
              (st.e2Lo0 ≠ 0 → isLin = false → Real.exp (-(3 * d0)) ≤ (st.e3Hi0 : ℝ) / (S18N : ℝ))) ∧
    (d0 < 0 → st.e2Lo0 = 0 ∧ st.e3Hi0 = 0)
   else st.e2Lo0 = 0 ∧ st.e3Hi0 = 0)

private lemma computeBlkPairNat_valid (isLin : Bool) (dNum : ℤ) {dDen : ℕ} (hd : 0 < dDen) :
    let d : ℝ := (dNum : ℝ) / (dDen : ℝ)
    let p := computeBlkPairNat isLin dNum dDen
    (0 ≤ d → (p.1 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * d)) ∧
             (p.1 ≠ 0 → isLin = false → Real.exp (-(3 * d)) ≤ (p.2 : ℝ) / (S18N : ℝ))) ∧
    (d < 0 → p.1 = 0 ∧ p.2 = 0) := by
  intro d p
  unfold p computeBlkPairNat
  cases dNum with
  | negSucc m =>
    have hd_neg : d < 0 := by
      dsimp [d]
      exact div_neg_of_neg_of_pos (by simp [Int.cast_negSucc]; linarith) (Nat.cast_pos.mpr hd)
    exact ⟨fun h => absurd h (not_le.mpr hd_neg), fun _ => ⟨rfl, rfl⟩⟩
  | ofNat n =>
    have hd_nn : 0 ≤ d := by dsimp [d]; simp only [Int.cast_natCast]; positivity
    refine ⟨fun _ => ?_, fun h => absurd h (not_lt.mpr hd_nn)⟩
    dsimp only
    by_cases h30 : 30 * dDen ≤ n
    · simp only [h30, ↓reduceIte]
      exact ⟨by rw [Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le, fun h => absurd rfl h⟩
    · simp only [h30, ↓reduceIte]
      refine ⟨?_, fun _ hlin => ?_⟩
      · have hlo := expNegLo18_toNat_sound (num := 2 * n) hd (by lia)
        have harg : -(((2 * n : ℕ) : ℝ) / (dDen : ℝ)) = -(2 * d) := by
          dsimp [d]; simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]; ring
        rwa [harg] at hlo
      · simp only [hlin, Bool.false_eq_true, ↓reduceIte]
        have hhi := expNegHi18_toNat_sound (3 * n) hd
        have harg : -(((3 * n : ℕ) : ℝ) / (dDen : ℝ)) = -(3 * d) := by
          dsimp [d]; simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]; ring
        rwa [harg] at hhi

theorem initRemBlkExpNat_valid (isLin : Bool) (bMax : ℕ) (bSubQNum : ℤ) {bDenF : ℕ} (hb : 0 < bDenF) :
    RemBlkExpValid isLin bMax ((bSubQNum : ℝ) / (bDenF : ℝ)) (initRemBlkExpNat isLin bMax bSubQNum bDenF) := by
  unfold RemBlkExpValid initRemBlkExpNat
  refine ⟨rfl, ?_, ?_⟩
  · set d1Num : ℤ := bSubQNum - (4 * bMax * bDenF : ℕ)
    have hd1_eq : (d1Num : ℝ) / (bDenF : ℝ) = (bSubQNum : ℝ) / (bDenF : ℝ) - 4 * (bMax : ℝ) := by
      dsimp [d1Num]; push_cast; field_simp [(Nat.cast_pos.mpr hb).ne']
    have hp1 := computeBlkPairNat_valid isLin d1Num hb
    rw [hd1_eq] at hp1
    refine ⟨fun hnn => ?_, fun hneg => ?_⟩
    · refine ⟨(hp1.1 hnn).1, (hp1.1 hnn).2, ?_⟩
      cases hd1c : d1Num with
      | negSucc m =>
        exfalso
        have : (d1Num : ℝ) / (bDenF : ℝ) < 0 := by
          rw [hd1c]
          exact div_neg_of_neg_of_pos (by simp [Int.cast_negSucc]; linarith) (Nat.cast_pos.mpr hb)
        linarith
      | ofNat n =>
        dsimp only
        have hhi := expNegHi18_toNat_sound (2 * n) hb
        have harg : -(((2 * n : ℕ) : ℝ) / (bDenF : ℝ)) = -(2 * ((bSubQNum : ℝ) / (bDenF : ℝ) - 4 * (bMax : ℝ))) := by
          rw [← hd1_eq, hd1c]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]; ring
        rwa [harg] at hhi
    · refine ⟨(hp1.2 hneg).1, (hp1.2 hneg).2, ?_⟩
      cases hd1c : d1Num with
      | negSucc m => dsimp only; exact div_self S18N_real_pos.ne'
      | ofNat n =>
        exfalso
        have : 0 ≤ (d1Num : ℝ) / (bDenF : ℝ) := by
          rw [hd1c, Int.ofNat_eq_natCast, Int.cast_natCast]; positivity
        linarith
  · split_ifs with hb0
    · set d0Num : ℤ := bSubQNum - (4 * (bMax - 1) * bDenF : ℕ)
      have hd0_eq : (d0Num : ℝ) / (bDenF : ℝ) = (bSubQNum : ℝ) / (bDenF : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ) := by
        dsimp [d0Num]; push_cast; field_simp [(Nat.cast_pos.mpr hb).ne']
      have hp0 := computeBlkPairNat_valid isLin d0Num hb
      rw [hd0_eq] at hp0
      exact hp0
    · exact ⟨rfl, rfl⟩

/-- One step of `stepRemBlkExpNat` when `bSubQ` decreases by `1 / fsiQ` (`bDenF = bDen * fsiQ`). -/
theorem stepRemBlkExpNat_valid (isLin : Bool) {st : RemBlkExp} {bMax : ℕ}
    {bSubQNumOld bSubQNumNew : ℤ} {bDen fsiQ s2Lo s2Hi s3Hi : ℕ} (hb : 0 < bDen) (hf : 0 < fsiQ)
    (hstep : bSubQNumNew = bSubQNumOld - (bDen : ℤ))
    (hs2Lo : (s2Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (2 / (fsiQ : ℝ)))
    (hs2Hi : Real.exp (2 / (fsiQ : ℝ)) ≤ (s2Hi : ℝ) / (S18N : ℝ))
    (hs3Hi : Real.exp (3 / (fsiQ : ℝ)) ≤ (s3Hi : ℝ) / (S18N : ℝ))
    (hst : bMax = st.bMax → RemBlkExpValid isLin st.bMax ((bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ)) st) :
    RemBlkExpValid isLin bMax ((bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ))
      (stepRemBlkExpNat isLin st bMax bSubQNumNew (bDen * fsiQ) s2Lo s2Hi s3Hi) := by
  have hbDenF : 0 < bDen * fsiQ := Nat.mul_pos hb hf
  unfold stepRemBlkExpNat
  by_cases hsame : bMax = st.bMax
  · have hbne : (bMax != st.bMax) = false := by simp [hsame]
    simp only [hbne, Bool.false_eq_true, ↓reduceIte]
    have hprev := hst hsame
    rw [← hsame] at hprev
    have hdiff : (bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) =
        1 / (fsiQ : ℝ) := by
      rw [hstep]; push_cast; field_simp [(Nat.cast_pos.mpr hb).ne', (Nat.cast_pos.mpr hf).ne']; ring
    have h2f : (2 : ℝ) / (fsiQ : ℝ) = 2 * (1 / (fsiQ : ℝ)) := by ring
    have h3f : (3 : ℝ) / (fsiQ : ℝ) = 3 * (1 / (fsiQ : ℝ)) := by ring
    unfold RemBlkExpValid at hprev ⊢
    refine ⟨rfl, ?_, ?_⟩
    · set d1Num : ℤ := bSubQNumNew - (4 * bMax * (bDen * fsiQ) : ℕ)
      have hd1_eq : (d1Num : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) =
          (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ) := by
        dsimp [d1Num]; push_cast; field_simp [(Nat.cast_pos.mpr hbDenF).ne']
      have hd1_old_ge : (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ) + 1 / (fsiQ : ℝ) =
          (bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ) := by linarith
      cases hd1c : d1Num with
      | negSucc m =>
        have hneg : (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ) < 0 := by
          rw [← hd1_eq, hd1c]
          exact div_neg_of_neg_of_pos (by simp [Int.cast_negSucc]; linarith) (Nat.cast_pos.mpr hbDenF)
        exact ⟨fun h => absurd h (not_le.mpr hneg), fun _ => ⟨rfl, rfl, div_self S18N_real_pos.ne'⟩⟩
      | ofNat n =>
        have hnn : 0 ≤ (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ) := by
          rw [← hd1_eq, hd1c, Int.ofNat_eq_natCast, Int.cast_natCast]; positivity
        have hnnOld : 0 ≤ (bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ) := by
          linarith [show (0 : ℝ) < 1 / (fsiQ : ℝ) by positivity]
        refine ⟨fun _ => ?_, fun h => absurd h (not_lt.mpr hnn)⟩
        dsimp only
        by_cases hre : (st.e2Lo1 == 0 && decide (n < 30 * (bDen * fsiQ))) = true
        · simp only [hre, ↓reduceIte]
          have hp1 := computeBlkPairNat_valid isLin (Int.ofNat n) hbDenF
          have harg : ((Int.ofNat n : ℤ) : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) =
              (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ) := by rw [← hd1c, hd1_eq]
          rw [harg] at hp1
          refine ⟨(hp1.1 hnn).1, (hp1.1 hnn).2, ?_⟩
          have hhi := expNegHi18_toNat_sound (2 * n) hbDenF
          have harg2 : -(((2 * n : ℕ) : ℝ) / ((bDen * fsiQ : ℕ) : ℝ)) =
              -(2 * ((bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ))) := by
            rw [← harg]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]; ring
          rwa [harg2] at hhi
        · simp only [hre, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨he2L, he3H, he2H⟩ := hprev.2.1.1 hnnOld
          refine ⟨?_, ?_, ?_⟩
          · have hm := mulLoN_sound he2L hs2Lo
            have hexp : Real.exp (-(2 * ((bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ)))) *
                Real.exp (2 / (fsiQ : ℝ)) =
                Real.exp (-(2 * ((bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ)))) := by
              rw [← Real.exp_add]; congr 1; linarith
            rwa [hexp] at hm
          · intro hne hlin
            simp only [hlin, Bool.false_eq_true, ↓reduceIte]
            have hst_ne : st.e2Lo1 ≠ 0 := by
              intro h0; rw [h0] at hne; unfold mulLoN at hne; simp at hne
            have hm := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le (he3H hst_ne hlin) hs3Hi
            have hexp : Real.exp (-(3 * ((bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ)))) *
                Real.exp (3 / (fsiQ : ℝ)) =
                Real.exp (-(3 * ((bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ)))) := by
              rw [← Real.exp_add]; congr 1; linarith
            rwa [hexp] at hm
          · have hm := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le he2H hs2Hi
            have hexp : Real.exp (-(2 * ((bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ)))) *
                Real.exp (2 / (fsiQ : ℝ)) =
                Real.exp (-(2 * ((bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * (bMax : ℝ)))) := by
              rw [← Real.exp_add]; congr 1; linarith
            rwa [hexp] at hm
    · by_cases hb0 : bMax > 0
      · have hbeq0 : (bMax == 0) = false := beq_false_of_ne (by lia)
        simp only [hb0, ↓reduceIte] at hprev ⊢
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
        set d0Num : ℤ := bSubQNumNew - (4 * (bMax - 1) * (bDen * fsiQ) : ℕ)
        have hd0_eq : (d0Num : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) =
            (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ) := by
          dsimp [d0Num]; push_cast; field_simp [(Nat.cast_pos.mpr hbDenF).ne']
        cases hd0c : d0Num with
        | negSucc m =>
          have hneg : (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ) < 0 := by
            rw [← hd0_eq, hd0c]
            exact div_neg_of_neg_of_pos (by simp [Int.cast_negSucc]; linarith) (Nat.cast_pos.mpr hbDenF)
          exact ⟨fun h => absurd h (not_le.mpr hneg), fun _ => ⟨rfl, rfl⟩⟩
        | ofNat n =>
          have hnn : 0 ≤ (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ) := by
            rw [← hd0_eq, hd0c, Int.ofNat_eq_natCast, Int.cast_natCast]; positivity
          have hnnOld : 0 ≤ (bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ) := by
            linarith [show (0 : ℝ) < 1 / (fsiQ : ℝ) by positivity]
          refine ⟨fun _ => ?_, fun h => absurd h (not_lt.mpr hnn)⟩
          dsimp only
          by_cases hre : (st.e2Lo0 == 0 && decide (n < 30 * (bDen * fsiQ))) = true
          · simp only [hre, ↓reduceIte]
            have hp0 := computeBlkPairNat_valid isLin (Int.ofNat n) hbDenF
            have harg : ((Int.ofNat n : ℤ) : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) =
                (bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ) := by rw [← hd0c, hd0_eq]
            rw [harg] at hp0; exact hp0.1 hnn
          · simp only [hre, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨he2L, he3H⟩ := hprev.2.2.1 hnnOld
            refine ⟨?_, fun hne hlin => ?_⟩
            · have hm := mulLoN_sound he2L hs2Lo
              have hexp : Real.exp (-(2 * ((bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ)))) *
                  Real.exp (2 / (fsiQ : ℝ)) =
                  Real.exp (-(2 * ((bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ)))) := by
                rw [← Real.exp_add]; congr 1; linarith
              rwa [hexp] at hm
            · simp only [hlin, Bool.false_eq_true, ↓reduceIte]
              have hst_ne : st.e2Lo0 ≠ 0 := by
                intro h0; rw [h0] at hne; unfold mulLoN at hne; simp at hne
              have hm := mulHiN_sound (Real.exp_pos _).le (Real.exp_pos _).le (he3H hst_ne hlin) hs3Hi
              have hexp : Real.exp (-(3 * ((bSubQNumOld : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ)))) *
                  Real.exp (3 / (fsiQ : ℝ)) =
                  Real.exp (-(3 * ((bSubQNumNew : ℝ) / ((bDen * fsiQ : ℕ) : ℝ) - 4 * ((bMax - 1 : ℕ) : ℝ)))) := by
                rw [← Real.exp_add]; congr 1; linarith
              rwa [hexp] at hm
      · have hbeq0 : (bMax == 0) = true := by simp [show bMax = 0 by lia]
        simp only [hb0, hbeq0, ↓reduceIte]; exact ⟨trivial, trivial⟩
  · have hbne : (bMax != st.bMax) = true := by simp [hsame]
    simp only [hbne, ↓reduceIte]
    exact initRemBlkExpNat_valid isLin bMax bSubQNumNew hbDenF

/-- Linear-mode soundness of `evalBlockRemFromExp`. -/
theorem evalBlockRemFromExp_lin_sound {bIdx blkSize kStart loK hiK : ℕ}
    {rLoPrev rHi : RRow} {e2Lo e3Hi h4fLo h4fHi : ℕ} {d : ℝ} {S1 : ℝ}
    (hS1_nn : 0 ≤ S1)
    (he2 : (e2Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * d)))
    (hs1 : loK ≤ hiK →
      (((if (loK == bIdx * blkSize + 1) || (loK == kStart) then rHi.pr1B else rHi.pr1B - rLoPrev.pr1B : ℕ) : ℝ) / (S18N : ℝ)) ≤ S1) :
    (evalBlockRemFromExp true bIdx blkSize kStart loK hiK rLoPrev rHi e2Lo e3Hi h4fLo h4fHi : ℝ) / (S18N : ℝ) ≤
      Real.exp (-(2 * d)) * S1 := by
  unfold evalBlockRemFromExp
  by_cases hguard : (decide (hiK < loK) || e2Lo == 0) = true
  · simp only [hguard, ↓reduceIte, Nat.cast_zero, zero_div]
    exact mul_nonneg (Real.exp_pos _).le hS1_nn
  · simp only [hguard, ↓reduceIte]
    have hlo_le : loK ≤ hiK := by
      by_contra hlt; push Not at hlt
      exact hguard (by simp [hlt])
    exact mulLoN_sound he2 (hs1 hlo_le)

/-- Quad-mode soundness of `evalBlockRemFromExp`. -/
theorem evalBlockRemFromExp_quad_sound {bIdx blkSize kStart loK hiK : ℕ}
    {rLoPrev rHi : RRow} {e2Lo e3Hi h4fLo h4fHi : ℕ} {d h4f S1 S2 : ℝ}
    (hh4f_nn : 0 ≤ h4f) (_hS1_nn : 0 ≤ S1) (hS2_nn : 0 ≤ S2)
    (hh4fLo : (h4fLo : ℝ) / (S18N : ℝ) ≤ h4f)
    (hh4fHi : h4f ≤ (h4fHi : ℝ) / (S18N : ℝ))
    (he2 : (e2Lo : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * d)))
    (he3 : e2Lo ≠ 0 → Real.exp (-(3 * d)) ≤ (e3Hi : ℝ) / (S18N : ℝ))
    (hs1 : loK ≤ hiK →
      (((if (loK == bIdx * blkSize + 1) || (loK == kStart) then rHi.pr1B else rHi.pr1B - rLoPrev.pr1B : ℕ) : ℝ) / (S18N : ℝ)) ≤ S1)
    (hs2 : loK ≤ hiK →
      S2 ≤ (((if (loK == bIdx * blkSize + 1) || (loK == kStart) then rHi.pr2B else rHi.pr2B - rLoPrev.pr2B : ℕ) : ℝ) / (S18N : ℝ))) :
    (evalBlockRemFromExp false bIdx blkSize kStart loK hiK rLoPrev rHi e2Lo e3Hi h4fLo h4fHi : ℝ) / (S18N : ℝ) ≤
      max 0 (h4f * (Real.exp (-(2 * d)) * S1 - Real.exp (-(3 * d)) * S2)) := by
  unfold evalBlockRemFromExp
  by_cases hguard : (decide (hiK < loK) || e2Lo == 0) = true
  · simp only [hguard, ↓reduceIte, Nat.cast_zero, zero_div]; exact le_max_left _ _
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hlo_le : loK ≤ hiK := by
      by_contra hlt; push Not at hlt; exact hguard (by simp [hlt])
    have he2_ne : e2Lo ≠ 0 := by
      intro h0; exact hguard (by simp [h0])
    set a := mulLoN h4fLo (mulLoN e2Lo (if (loK == bIdx * blkSize + 1) || (loK == kStart) then rHi.pr1B else rHi.pr1B - rLoPrev.pr1B))
    set b := mulHiN h4fHi (mulHiN e3Hi (if (loK == bIdx * blkSize + 1) || (loK == kStart) then rHi.pr2B else rHi.pr2B - rLoPrev.pr2B))
    by_cases hab : b ≤ a
    · refine le_trans ?_ (le_max_right _ _)
      rw [Nat.cast_sub hab, sub_div]
      have ha_le : (a : ℝ) / (S18N : ℝ) ≤ h4f * (Real.exp (-(2 * d)) * S1) :=
        mulLoN_sound hh4fLo (mulLoN_sound he2 (hs1 hlo_le))
      have hb_ge : h4f * (Real.exp (-(3 * d)) * S2) ≤ (b : ℝ) / (S18N : ℝ) :=
        mulHiN_sound hh4f_nn (mul_nonneg (Real.exp_pos _).le hS2_nn) hh4fHi
          (mulHiN_sound (Real.exp_pos _).le hS2_nn (he3 he2_ne) (hs2 hlo_le))
      linarith only [ha_le, hb_ge]
    · rw [Nat.sub_eq_zero_of_le (by lia), Nat.cast_zero, zero_div]
      exact le_max_left _ _


/-! ## Section 4: `RTable` Prefix/Block Invariants, Contraction, Lookup & Global Monotonicity -/

/-! ### 4.1 Stepped Decaying Exponential Contraction (`fsiR ∣ 128`) -/

private lemma fsiR_dvd_128_mem {fsiR : ℕ} (hfsi : 0 < fsiR) (hdiv : fsiR ∣ 128) :
    fsiR = 1 ∨ fsiR = 2 ∨ fsiR = 4 ∨ fsiR = 8 ∨ fsiR = 16 ∨ fsiR = 32 ∨ fsiR = 64 ∨ fsiR = 128 := by
  have hle : fsiR ≤ 128 := Nat.le_of_dvd (by decide) hdiv
  have hall : ∀ n ∈ List.range 129, 0 < n → n ∣ 128 →
      n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128 := by decide +kernel
  exact hall fsiR (List.mem_range.mpr (by lia)) hfsi hdiv

lemma expNegHi18_step_tight {fsiR : ℕ} (hfsi : 0 < fsiR) (hdiv : fsiR ∣ 128) :
    ((expNegHi18 1 (2 * fsiR)).toNat : ℝ) / (S18N : ℝ) ≤ Real.exp (-(1 / (2 * (fsiR : ℝ)))) + 4 / (10 : ℝ) ^ 18 ∧
    ((expNegHi18 1 fsiR).toNat : ℝ) / (S18N : ℝ) ≤ Real.exp (-(1 / (fsiR : ℝ))) + 4 / (10 : ℝ) ^ 18 ∧
    ((expNegHi18 2 fsiR).toNat : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 / (fsiR : ℝ))) + 4 / (10 : ℝ) ^ 18 := by
  have hcheck : ∀ n ∈ ([1, 2, 4, 8, 16, 32, 64, 128] : List ℕ),
      expNegHi18 1 (2 * n) ≤ expNegLo18 1 (2 * n) + 4 ∧
      expNegHi18 1 n ≤ expNegLo18 1 n + 4 ∧
      expNegHi18 2 n ≤ expNegLo18 2 n + 4 ∧
      0 ≤ expNegHi18 1 (2 * n) ∧ 0 ≤ expNegHi18 1 n ∧ 0 ≤ expNegHi18 2 n := by decide +kernel
  have hmem : fsiR ∈ ([1, 2, 4, 8, 16, 32, 64, 128] : List ℕ) := by
    rcases fsiR_dvd_128_mem hfsi hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨h1, h2, h3, hn1, hn2, hn3⟩ := hcheck fsiR hmem
  have hS : (S18N : ℝ) = (10 : ℝ) ^ 18 := by unfold S18N; norm_num
  have hcast : ∀ z : ℤ, 0 ≤ z → (z.toNat : ℝ) = (z : ℝ) := fun z hz => by exact_mod_cast Int.toNat_of_nonneg hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast _ hn1, S18N_real_eq]
    have hlo := (expNegLo18_sound (num := 1) (den := 2 * fsiR) (by lia) (by lia)).2
    have hle : (expNegHi18 1 (2 * fsiR) : ℝ) ≤ (expNegLo18 1 (2 * fsiR) : ℝ) + 4 := by exact_mod_cast h1
    have hdiv_le := div_le_div_of_nonneg_right hle SW18_real_pos.le
    rw [add_div, ← S18N_real_eq, hS] at hdiv_le
    rw [← S18N_real_eq, hS] at hlo
    have harg : -(((1 : ℕ) : ℝ) / ((2 * fsiR : ℕ) : ℝ)) = -(1 / (2 * (fsiR : ℝ))) := by push_cast; rfl
    rw [harg] at hlo; rw [← S18N_real_eq, hS]; linarith only [hdiv_le, hlo]
  · rw [hcast _ hn2, S18N_real_eq]
    have hlo := (expNegLo18_sound (num := 1) (den := fsiR) hfsi (by lia)).2
    have hle : (expNegHi18 1 fsiR : ℝ) ≤ (expNegLo18 1 fsiR : ℝ) + 4 := by exact_mod_cast h2
    have hdiv_le := div_le_div_of_nonneg_right hle SW18_real_pos.le
    rw [add_div, ← S18N_real_eq, hS] at hdiv_le
    rw [← S18N_real_eq, hS, Nat.cast_one] at hlo
    rw [← S18N_real_eq, hS]; linarith only [hdiv_le, hlo]
  · rw [hcast _ hn3, S18N_real_eq]
    have hlo := (expNegLo18_sound (num := 2) (den := fsiR) hfsi (by lia)).2
    have hle : (expNegHi18 2 fsiR : ℝ) ≤ (expNegLo18 2 fsiR : ℝ) + 4 := by exact_mod_cast h3
    have hdiv_le := div_le_div_of_nonneg_right hle SW18_real_pos.le
    rw [add_div, ← S18N_real_eq, hS] at hdiv_le
    rw [← S18N_real_eq, hS, Nat.cast_ofNat] at hlo
    rw [← S18N_real_eq, hS]; linarith only [hdiv_le, hlo]

lemma exp_step_contract {a s : ℕ} {h E ε : ℝ}
    (hhLo : 1 / 256 ≤ h) (hhHi : h ≤ 1) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (hεLo : 1 / (10 : ℝ) ^ 14 ≤ ε) (_hεHi : ε ≤ 1 / (10 : ℝ) ^ 10)
    (ha : (a : ℝ) / (S18N : ℝ) ≤ E + ε)
    (hs : (s : ℝ) / (S18N : ℝ) ≤ Real.exp (-h) + 4 / (10 : ℝ) ^ 18) :
    (mulHiN a s : ℝ) / (S18N : ℝ) ≤ E * Real.exp (-h) + ε := by
  have hS : (S18N : ℝ) = (10 : ℝ) ^ 18 := by unfold S18N; norm_num
  have h1 := mulHiN_le_exact_add a s
  have hprod := mul_le_mul ha hs (by positivity) (by linarith)
  have hexp_le : Real.exp (-h) ≤ 1 - h / 2 := by
    have h1h : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
    have hinv : Real.exp (-h) ≤ 1 / (1 + h) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) h1h
    have hrat : 1 / (1 + h) ≤ 1 - h / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact hinv.trans hrat
  have hexp_512 : Real.exp (-h) ≤ 1 - 1 / 512 := by linarith
  have h1' : (mulHiN a s : ℝ) / (S18N : ℝ) ≤
      (E + ε) * (Real.exp (-h) + 4 / (10 : ℝ) ^ 18) + 1 / (10 : ℝ) ^ 18 := by
    rw [hS] at h1 hprod ⊢; linarith only [h1, hprod]
  have hrem : (E + ε) * (4 / (10 : ℝ) ^ 18) + 1 / (10 : ℝ) ^ 18 ≤ ε / 512 := by nlinarith
  have hεq : ε * Real.exp (-h) ≤ ε - ε / 512 := by nlinarith
  nlinarith only [h1', hrem, hεq]

private lemma exp_neg_11_le : Real.exp (-11 : ℝ) ≤ 2 / (10 : ℝ) ^ 5 := by
  have h1 : (50000 : ℝ) ≤ Real.exp 11 := by
    have h := (expPosLo18_tm_sound (num := 11) (den := 1) (by decide) (by decide)).2
    have hv : (50000 : ℤ) * SW18 ≤ expPosLo18 11 1 := by decide +kernel
    have hR : (50000 : ℝ) ≤ (expPosLo18 11 1 : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]; exact_mod_cast hv
    simpa using hR.trans h
  rw [Real.exp_neg, ← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) h1).trans (by norm_num)

lemma em8_pow2_pow3_tight {eM8 : ℕ} {r : ℝ} (hr19 : 19 ≤ r)
    (he : (eM8 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(r - 8)) + 1 / (10 : ℝ) ^ 12) :
    (mulHiN eM8 eM8 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(2 * (r - 8))) + 1 / (10 : ℝ) ^ 15 ∧
    (mulHiN (mulHiN eM8 eM8) eM8 : ℝ) / (S18N : ℝ) ≤ Real.exp (-(3 * (r - 8))) + 1 / (10 : ℝ) ^ 15 := by
  have hS : (S18N : ℝ) = (10 : ℝ) ^ 18 := by unfold S18N; norm_num
  set E := Real.exp (-(r - 8))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE_le : E ≤ 2 / (10 : ℝ) ^ 5 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_11_le
  have h2eq : Real.exp (-(2 * (r - 8))) = E * E := by rw [← Real.exp_add]; congr 1; ring
  have h3eq : Real.exp (-(3 * (r - 8))) = E * E * E := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hm2 : (mulHiN eM8 eM8 : ℝ) / (S18N : ℝ) ≤ E * E + 1 / (10 : ℝ) ^ 15 := by
    have h1 := mulHiN_le_exact_add eM8 eM8
    have hp := mul_le_mul he he (by positivity) (by positivity)
    rw [hS] at h1 hp ⊢
    nlinarith only [h1, hp, hE0, hE_le]
  refine ⟨by rwa [h2eq], ?_⟩
  rw [h3eq]
  have h1 := mulHiN_le_exact_add (mulHiN eM8 eM8) eM8
  have hp := mul_le_mul hm2 he (by positivity) (by positivity)
  rw [hS] at h1 hp ⊢
  have hE2_le : E * E ≤ 4 / (10 : ℝ) ^ 10 := by nlinarith only [hE0, hE_le]
  nlinarith only [h1, hp, hE0, hE_le, hE2_le]

/-! ### 4.2 Generic Telescoping & Exact `RRow` Lookup (`seekRev` / `seekFwd`) -/

private lemma nat_telescope_Ioc {f : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (hmono : ∀ m, a < m → m ≤ b → f (m - 1) ≤ f m) :
    f a ≤ f b ∧ f b - f a = ∑ m ∈ Finset.Ioc a b, (f m - f (m - 1)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by lia
    subst ha0; simp
  | succ b' ih =>
    by_cases hlt : a ≤ b'
    · obtain ⟨hfa, hsum⟩ := ih hlt (fun m hm1 hm2 => hmono m hm1 (by lia))
      have hstep := hmono (b' + 1) (by lia) le_rfl
      simp only [Nat.add_sub_cancel] at hstep
      have hIoc : Finset.Ioc a (b' + 1) = insert (b' + 1) (Finset.Ioc a b') := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; lia
      have hni : b' + 1 ∉ Finset.Ioc a b' := by simp only [Finset.mem_Ioc]; lia
      rw [hIoc, Finset.sum_insert hni, Nat.add_sub_cancel, ← hsum]
      exact ⟨hfa.trans hstep, by lia⟩
    · have heq : a = b' + 1 := by lia
      subst heq; simp

private lemma nat_block_telescope {f step : ℕ → ℕ} {bStart lo hi : ℕ}
    (hblo : bStart ≤ lo) (hlohi : lo ≤ hi)
    (hinit : f bStart = step bStart)
    (hstep : ∀ m, bStart < m → m ≤ hi → f m = f (m - 1) + step m) :
    (if lo = bStart then f hi else f hi - f (lo - 1)) = ∑ m ∈ Finset.Icc lo hi, step m := by
  have hprefix : ∀ k, bStart ≤ k → k ≤ hi → f k = ∑ m ∈ Finset.Icc bStart k, step m := by
    intro k hbk hkh
    induction k with
    | zero =>
      have hb0 : bStart = 0 := by lia
      subst hb0; simp [hinit]
    | succ k' ihk =>
      by_cases hle : bStart ≤ k'
      · have h1 := ihk hle (by lia)
        have h2 := hstep (k' + 1) (by lia) hkh
        simp only [Nat.add_sub_cancel] at h2
        have hIcc : Finset.Icc bStart (k' + 1) = insert (k' + 1) (Finset.Icc bStart k') := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
        have hni : k' + 1 ∉ Finset.Icc bStart k' := by simp only [Finset.mem_Icc]; lia
        rw [hIcc, Finset.sum_insert hni, h2, h1, add_comm]
      · have heq : bStart = k' + 1 := by lia
        subst heq; simp [hinit]
  split_ifs with hlo
  · subst hlo; exact hprefix hi hlohi le_rfl
  · have h1 := hprefix hi (hblo.trans hlohi) le_rfl
    have h2 := hprefix (lo - 1) (by lia) (by lia)
    have hdisj : Disjoint (Finset.Icc bStart (lo - 1)) (Finset.Icc lo hi) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; lia
    have hunion : Finset.Icc bStart hi = Finset.Icc bStart (lo - 1) ∪ Finset.Icc lo hi := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; lia
    rw [h1, h2, hunion, Finset.sum_union hdisj, Nat.add_sub_cancel_left]

/-- Exact descending row-index order invariant for `revRows` (`kCur` down to `kStart - 1`). -/
def RRevOrdered (kStart kCur : ℕ) (revRows : List RRow) : Prop :=
  revRows.length = kCur - (kStart - 1) + 1 ∧
  ∀ i (hi : i < revRows.length), revRows[i].k = kCur - i

/-- Retrieve row at index `k` (`kStart - 1 ≤ k ≤ kCur`) from descending `revRows`. -/
def rowAtRev (kCur : ℕ) (revRows : List RRow) (k : ℕ) : RRow :=
  revRows.getD (kCur - k) (RRow.zero 0)

theorem rowAtRev_k {kStart kCur : ℕ} {revRows : List RRow}
    (hord : RRevOrdered kStart kCur revRows) {k : ℕ} (hk1 : kStart - 1 ≤ k) (hk2 : k ≤ kCur) :
    (rowAtRev kCur revRows k).k = k := by
  have hi : kCur - k < revRows.length := by rw [hord.1]; lia
  unfold rowAtRev
  rw [List.getD_eq_getElem _ _ hi]
  rw [hord.2 (kCur - k) hi]; lia

theorem seekRev_drop_spec {kStart kCur : ℕ} {revRows : List RRow}
    (hord : RRevOrdered kStart kCur revRows) {d target : ℕ}
    (hd : d < revRows.length) (ht1 : kStart - 1 ≤ target) (ht2 : target ≤ kCur - d) :
    seekRev target (revRows.drop d) = revRows.drop (kCur - target) ∧
    headRow (seekRev target (revRows.drop d)) = rowAtRev kCur revRows target := by
  have hlen : revRows.length = kCur - (kStart - 1) + 1 := hord.1
  have hmain : ∀ n d, d < revRows.length → kCur - d - target = n → target ≤ kCur - d →
      seekRev target (revRows.drop d) = revRows.drop (kCur - target) := by
    intro n
    induction n with
    | zero =>
      intro d hd hdiff hle
      have heq : d = kCur - target := by lia
      rw [List.drop_eq_getElem_cons hd]
      unfold seekRev
      have hk : revRows[d].k = kCur - d := hord.2 d hd
      have hcond : revRows[d].k ≤ target := by lia
      simp only [hcond, ↓reduceIte]
      rw [← List.drop_eq_getElem_cons hd, heq]
    | succ n' ih =>
      intro d hd hdiff hle
      rw [List.drop_eq_getElem_cons hd]
      unfold seekRev
      have hk : revRows[d].k = kCur - d := hord.2 d hd
      have hnot : ¬ revRows[d].k ≤ target := by lia
      simp only [hnot, ↓reduceIte]
      exact ih (d + 1) (by lia) (by lia) (by lia)
  have h1 := hmain (kCur - d - target) d hd rfl ht2
  refine ⟨h1, ?_⟩
  rw [h1]
  have hi : kCur - target < revRows.length := by lia
  rw [List.drop_eq_getElem_cons hi]
  unfold headRow rowAtRev
  rw [List.getD_eq_getElem _ _ hi]

theorem seekFwd_drop_spec {kStart kCur : ℕ} {revRows : List RRow}
    (hord : RRevOrdered kStart kCur revRows) (_hkStart : 1 ≤ kStart) (hsk : kStart - 1 ≤ kCur)
    {d target : ℕ}
    (hd : d < revRows.reverse.length) (ht1 : kStart - 1 + d ≤ target) (ht2 : target ≤ kCur) :
    seekFwd target (revRows.reverse.drop d) = revRows.reverse.drop (target - (kStart - 1)) ∧
    headRow (seekFwd target (revRows.reverse.drop d)) = rowAtRev kCur revRows target := by
  have hlen : revRows.length = kCur - (kStart - 1) + 1 := hord.1
  have hrev_len : revRows.reverse.length = kCur - (kStart - 1) + 1 := by simp [hlen]
  have hrev_get : ∀ i (hi : i < revRows.reverse.length),
      revRows.reverse[i] = revRows[revRows.length - 1 - i]'(by simp at hi; lia) := by
    intro i hi; exact List.getElem_reverse hi
  have hrev_k : ∀ i (hi : i < revRows.reverse.length), revRows.reverse[i].k = kStart - 1 + i := by
    intro i hi
    rw [hrev_get i hi, hord.2]; lia
  have hmain : ∀ n d, d < revRows.reverse.length → target - (kStart - 1 + d) = n → kStart - 1 + d ≤ target →
      seekFwd target (revRows.reverse.drop d) = revRows.reverse.drop (target - (kStart - 1)) := by
    intro n
    induction n with
    | zero =>
      intro d hd hdiff hle
      have heq : d = target - (kStart - 1) := by lia
      rw [List.drop_eq_getElem_cons hd]
      unfold seekFwd
      have hk := hrev_k d hd
      have hcond : target ≤ revRows.reverse[d].k := by lia
      simp only [hcond, ↓reduceIte]
      rw [← List.drop_eq_getElem_cons hd, heq]
    | succ n' ih =>
      intro d hd hdiff hle
      rw [List.drop_eq_getElem_cons hd]
      unfold seekFwd
      have hk := hrev_k d hd
      have hnot : ¬ target ≤ revRows.reverse[d].k := by lia
      simp only [hnot, ↓reduceIte]
      exact ih (d + 1) (by lia) (by lia) (by lia)
  have h1 := hmain (target - (kStart - 1 + d)) d hd rfl ht1
  refine ⟨h1, ?_⟩
  rw [h1]
  have hi : target - (kStart - 1) < revRows.reverse.length := by lia
  rw [List.drop_eq_getElem_cons hi]
  unfold headRow rowAtRev
  rw [hrev_get (target - (kStart - 1)) hi]
  have hi2 : kCur - target < revRows.length := by lia
  rw [List.getD_eq_getElem _ _ hi2]
  have hidx : revRows.length - 1 - (target - (kStart - 1)) = kCur - target := by lia
  simp only [hidx]

/-! ### 4.3 `gMaxOf` Upper Bound on `[0, 1]` -/

theorem quad_gMaxOf_bound (p1 p2 : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((p1 : ℝ) / (S18N : ℝ)) * t ^ 2 - ((p2 : ℝ) / (S18N : ℝ)) * t ^ 3 ≤
      ((if 3 * p2 ≤ 2 * p1 then p1 - p2 else p1 : ℕ) : ℝ) / (S18N : ℝ) := by
  have hS := S18N_real_pos
  split_ifs with h32
  · have hp2_le : p2 ≤ p1 := by lia
    rw [Nat.cast_sub hp2_le, sub_div]
    have hp12 : (3 : ℝ) * ((p2 : ℝ) / (S18N : ℝ)) ≤ 2 * ((p1 : ℝ) / (S18N : ℝ)) := by
      have hR : (3 : ℝ) * (p2 : ℝ) ≤ 2 * (p1 : ℝ) := by exact_mod_cast h32
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hR hS.le
    have hdiff : ((p1 : ℝ) / (S18N : ℝ) - (p2 : ℝ) / (S18N : ℝ)) -
        (((p1 : ℝ) / (S18N : ℝ)) * t ^ 2 - ((p2 : ℝ) / (S18N : ℝ)) * t ^ 3) =
        (1 - t) * (((p1 : ℝ) / (S18N : ℝ)) * (1 + t) - ((p2 : ℝ) / (S18N : ℝ)) * (1 + t + t ^ 2)) := by ring
    have hinner : ((p2 : ℝ) / (S18N : ℝ)) * (1 + t + t ^ 2) ≤ ((p1 : ℝ) / (S18N : ℝ)) * (1 + t) := by
      have h3t : 2 * (1 + t + t ^ 2) ≤ 3 * (1 + t) := by nlinarith [sq_nonneg (1 - t)]
      have hp2_nn : 0 ≤ (p2 : ℝ) / (S18N : ℝ) := by positivity
      nlinarith only [hp12, h3t, hp2_nn, ht0]
    have hnn := mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ ((p1 : ℝ) / (S18N : ℝ)) * (1 + t) - ((p2 : ℝ) / (S18N : ℝ)) * (1 + t + t ^ 2) by linarith)
    linarith only [hdiff, hnn]
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have h1 : ((p1 : ℝ) / (S18N : ℝ)) * t ^ 2 ≤ (p1 : ℝ) / (S18N : ℝ) := by
      nlinarith [show 0 ≤ (p1 : ℝ) / (S18N : ℝ) by positivity]
    have h2 : 0 ≤ ((p2 : ℝ) / (S18N : ℝ)) * t ^ 3 := by positivity
    linarith only [h1, h2]

/-! ### 4.4 Shared `Pm7` Single-Step Lemma -/

lemma pm7_step_bounds {fsiR kStart tDen k : ℕ}
    (htDen : 0 < tDen) (hk2 : 2 ≤ k) (prev : RRow) :
    let (mLo, mHi) := gridBinMassBoundsN inv128Val fsiR k
    let dk := k - kStart
    let t1H := ceilDivN (dk * S18N) tDen
    let t1L := (dk * S18N) / tDen
    let t2H := mulHiN t1H t1H; let t2L := mulLoN t1L t1L
    let t3H := mulHiN t2H t1H; let t3L := mulLoN t2L t1L
    let t4H := mulHiN t3H t1H; let t4L := mulLoN t3L t1L
    let t5H := mulHiN t4H t1H; let t5L := mulLoN t4L t1L
    let t6H := mulHiN t5H t1H; let t6L := mulLoN t5L t1L
    let tR : ℝ := (dk : ℝ) / (tDen : ℝ)
    let w : ℝ := binSurrMass fsiR k
    ((mLo : ℝ) / (S18N : ℝ) ≤ w ∧ w ≤ (mHi : ℝ) / (S18N : ℝ)) ∧
    ((mulLoN mLo t1L : ℝ) / (S18N : ℝ) ≤ w * tR ∧ w * tR ≤ (mulHiN mHi t1H : ℝ) / (S18N : ℝ)) ∧
    ((mulLoN mLo t2L : ℝ) / (S18N : ℝ) ≤ w * tR ^ 2 ∧ w * tR ^ 2 ≤ (mulHiN mHi t2H : ℝ) / (S18N : ℝ)) ∧
    ((mulLoN mLo t3L : ℝ) / (S18N : ℝ) ≤ w * tR ^ 3 ∧ w * tR ^ 3 ≤ (mulHiN mHi t3H : ℝ) / (S18N : ℝ)) ∧
    ((mulLoN mLo t4L : ℝ) / (S18N : ℝ) ≤ w * tR ^ 4 ∧ w * tR ^ 4 ≤ (mulHiN mHi t4H : ℝ) / (S18N : ℝ)) ∧
    ((mulLoN mLo t5L : ℝ) / (S18N : ℝ) ≤ w * tR ^ 5 ∧ w * tR ^ 5 ≤ (mulHiN mHi t5H : ℝ) / (S18N : ℝ)) ∧
    ((mulLoN mLo t6L : ℝ) / (S18N : ℝ) ≤ w * tR ^ 6 ∧ w * tR ^ 6 ≤ (mulHiN mHi t6H : ℝ) / (S18N : ℝ)) := by
  generalize hm_def : gridBinMassBoundsN inv128Val fsiR k = p
  rcases p with ⟨mLo, mHi⟩
  dsimp only
  set dk := k - kStart
  set t1H := ceilDivN (dk * S18N) tDen
  set t1L := (dk * S18N) / tDen
  set t2H := mulHiN t1H t1H; set t2L := mulLoN t1L t1L
  set t3H := mulHiN t2H t1H; set t3L := mulLoN t2L t1L
  set t4H := mulHiN t3H t1H; set t4L := mulLoN t3L t1L
  set t5H := mulHiN t4H t1H; set t5L := mulLoN t4L t1L
  set t6H := mulHiN t5H t1H; set t6L := mulLoN t5L t1L
  set tR : ℝ := (dk : ℝ) / (tDen : ℝ)
  set w : ℝ := binSurrMass fsiR k
  have _ := prev
  have hS := S18N_real_pos
  have hw0 : 0 ≤ w := binSurrMass_nonneg hk2
  have ht0 : 0 ≤ tR := by dsimp [tR]; positivity
  have hm := gridBinMassBoundsN_sound (fsi := fsiR) hk2
  rw [hm_def] at hm
  have hmL : (mLo : ℝ) / (S18N : ℝ) ≤ w := hm.1
  have hmH : w ≤ (mHi : ℝ) / (S18N : ℝ) := hm.2
  have h1L : (t1L : ℝ) / (S18N : ℝ) ≤ tR := by
    dsimp [t1L, tR]; rw [div_le_iff₀ hS]
    have h := floorDivN_le (dk * S18N) htDen; push_cast at h; rwa [mul_div_right_comm] at h
  have h1H : tR ≤ (t1H : ℝ) / (S18N : ℝ) := by
    dsimp [t1H, tR]; rw [le_div_iff₀ hS]
    have h := le_ceilDivN (dk * S18N) htDen; push_cast at h; rwa [mul_div_right_comm] at h
  have h2L : (t2L : ℝ) / (S18N : ℝ) ≤ tR ^ 2 := by rw [sq]; exact mulLoN_sound h1L h1L
  have h2H : tR ^ 2 ≤ (t2H : ℝ) / (S18N : ℝ) := by rw [sq]; exact mulHiN_sound ht0 ht0 h1H h1H
  have h3L : (t3L : ℝ) / (S18N : ℝ) ≤ tR ^ 3 := by rw [pow_succ]; exact mulLoN_sound h2L h1L
  have h3H : tR ^ 3 ≤ (t3H : ℝ) / (S18N : ℝ) := by rw [pow_succ]; exact mulHiN_sound (pow_nonneg ht0 2) ht0 h2H h1H
  have h4L : (t4L : ℝ) / (S18N : ℝ) ≤ tR ^ 4 := by rw [pow_succ]; exact mulLoN_sound h3L h1L
  have h4H : tR ^ 4 ≤ (t4H : ℝ) / (S18N : ℝ) := by rw [pow_succ]; exact mulHiN_sound (pow_nonneg ht0 3) ht0 h3H h1H
  have h5L : (t5L : ℝ) / (S18N : ℝ) ≤ tR ^ 5 := by rw [pow_succ]; exact mulLoN_sound h4L h1L
  have h5H : tR ^ 5 ≤ (t5H : ℝ) / (S18N : ℝ) := by rw [pow_succ]; exact mulHiN_sound (pow_nonneg ht0 4) ht0 h4H h1H
  have h6L : (t6L : ℝ) / (S18N : ℝ) ≤ tR ^ 6 := by rw [pow_succ]; exact mulLoN_sound h5L h1L
  have h6H : tR ^ 6 ≤ (t6H : ℝ) / (S18N : ℝ) := by rw [pow_succ]; exact mulHiN_sound (pow_nonneg ht0 5) ht0 h5H h1H
  exact ⟨⟨hmL, hmH⟩,
    ⟨mulLoN_sound hmL h1L, mulHiN_sound hw0 ht0 hmH h1H⟩,
    ⟨mulLoN_sound hmL h2L, mulHiN_sound hw0 (pow_nonneg ht0 2) hmH h2H⟩,
    ⟨mulLoN_sound hmL h3L, mulHiN_sound hw0 (pow_nonneg ht0 3) hmH h3H⟩,
    ⟨mulLoN_sound hmL h4L, mulHiN_sound hw0 (pow_nonneg ht0 4) hmH h4H⟩,
    ⟨mulLoN_sound hmL h5L, mulHiN_sound hw0 (pow_nonneg ht0 5) hmH h5H⟩,
    ⟨mulLoN_sound hmL h6L, mulHiN_sound hw0 (pow_nonneg ht0 6) hmH h6H⟩⟩

/-! ### 4.5 Clean Full `RTable` Specification & `buildRTable_spec` -/

/-- Exact single-step predicate for row `k` (`kStart ≤ k ≤ kCur`) inside `revRows`. -/
structure RTableRowSteps (fsiR kStart tDen : ℕ) (isLin : Bool) (kCur : ℕ) (revRows : List RRow) : Prop where
  pmH_mono : ∀ k, kStart ≤ k → k ≤ kCur →
    let p := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    p.pmH.p0 ≤ r.pmH.p0 ∧ p.pmH.p1 ≤ r.pmH.p1 ∧ p.pmH.p2 ≤ r.pmH.p2 ∧ p.pmH.p3 ≤ r.pmH.p3 ∧
    p.pmH.p4 ≤ r.pmH.p4 ∧ p.pmH.p5 ≤ r.pmH.p5 ∧ p.pmH.p6 ≤ r.pmH.p6
  pmL_mono : ∀ k, kStart ≤ k → k ≤ kCur →
    let p := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    p.pmL.p0 ≤ r.pmL.p0 ∧ p.pmL.p1 ≤ r.pmL.p1 ∧ p.pmL.p2 ≤ r.pmL.p2 ∧ p.pmL.p3 ≤ r.pmL.p3 ∧
    p.pmL.p4 ≤ r.pmL.p4 ∧ p.pmL.p5 ≤ r.pmL.p5 ∧ p.pmL.p6 ≤ r.pmL.p6
  pm_step : ∀ k, kStart ≤ k → k ≤ kCur →
    let p := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    let tR : ℝ := ((k - kStart : ℕ) : ℝ) / (tDen : ℝ)
    let w : ℝ := binSurrMass fsiR k
    (((r.pmL.p0 - p.pmL.p0 : ℕ) : ℝ) / (S18N : ℝ) ≤ w ∧ w ≤ ((r.pmH.p0 - p.pmH.p0 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r.pmL.p1 - p.pmL.p1 : ℕ) : ℝ) / (S18N : ℝ) ≤ w * tR ∧ w * tR ≤ ((r.pmH.p1 - p.pmH.p1 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r.pmL.p2 - p.pmL.p2 : ℕ) : ℝ) / (S18N : ℝ) ≤ w * tR ^ 2 ∧ w * tR ^ 2 ≤ ((r.pmH.p2 - p.pmH.p2 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r.pmL.p3 - p.pmL.p3 : ℕ) : ℝ) / (S18N : ℝ) ≤ w * tR ^ 3 ∧ w * tR ^ 3 ≤ ((r.pmH.p3 - p.pmH.p3 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r.pmL.p4 - p.pmL.p4 : ℕ) : ℝ) / (S18N : ℝ) ≤ w * tR ^ 4 ∧ w * tR ^ 4 ≤ ((r.pmH.p4 - p.pmH.p4 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r.pmL.p5 - p.pmL.p5 : ℕ) : ℝ) / (S18N : ℝ) ≤ w * tR ^ 5 ∧ w * tR ^ 5 ≤ ((r.pmH.p5 - p.pmH.p5 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r.pmL.p6 - p.pmL.p6 : ℕ) : ℝ) / (S18N : ℝ) ≤ w * tR ^ 6 ∧ w * tR ^ 6 ≤ ((r.pmH.p6 - p.pmH.p6 : ℕ) : ℝ) / (S18N : ℝ))
  pk0_step : ∀ k, kStart ≤ k → k ≤ kCur →
    let p := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    let rLo : ℝ := ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    let w : ℝ := binSurrMass fsiR k
    p.pk0 ≤ r.pk0 ∧
    (if isLin then w * klExact rLo ≤ ((r.pk0 - p.pk0 : ℕ) : ℝ) / (S18N : ℝ)
     else w * (normPrimePowerReal 1 rLo - normPrimePowerReal 2 rLo) ≤ ((r.pk0 - p.pk0 : ℕ) : ℝ) / (S18N : ℝ))
  pk1_step : isLin = false → ∀ k, kStart ≤ k → k ≤ kCur →
    let p := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    let rLo : ℝ := ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    let w : ℝ := binSurrMass fsiR k
    p.pk1Pos ≤ r.pk1Pos ∧ p.pk1Neg ≤ r.pk1Neg ∧
    w * ((normPrimePowerReal 3 rLo - normPrimePowerReal 2 rLo) +
         (normPrimePowerReal 4 rLo - normPrimePowerReal 3 rLo) / 2 +
         (normPrimePowerReal 5 rLo - normPrimePowerReal 4 rLo) / 3 +
         (normPrimePowerReal 6 rLo - normPrimePowerReal 5 rLo) / 4) ≤
      (((r.pk1Pos - p.pk1Pos : ℕ) : ℝ) - ((r.pk1Neg - p.pk1Neg : ℕ) : ℝ)) / (S18N : ℝ)
  pe_step : isLin = false → ∀ k, kStart ≤ k → k ≤ kCur →
    let p := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    let rHi : ℝ := (k : ℝ) / (fsiR : ℝ)
    let rRef : ℝ := (kStart : ℝ) / (fsiR : ℝ)
    let w : ℝ := binSurrMass fsiR k
    p.pe0 ≤ r.pe0 ∧ p.pe1 ≤ r.pe1 ∧
    w * Real.exp ((rHi - rRef) / 2) ≤ ((r.pe0 - p.pe0 : ℕ) : ℝ) / (S18N : ℝ) ∧
    ((r.pe1 - p.pe1 : ℕ) : ℝ) / (S18N : ℝ) ≤ w * rHi * Real.exp ((rHi - rRef) / 2)
  eHalfKLo_le : ∀ k, kStart ≤ k → k ≤ kCur →
    ((rowAtRev kCur revRows k).eHalfKLo : ℝ) / (S18N : ℝ) ≤ Real.exp (-((k : ℝ) / (fsiR : ℝ)) / 2)
  p12_bounds : ∀ k, kStart ≤ k → k ≤ kCur →
    let r := rowAtRev kCur revRows k
    let rLo : ℝ := ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    if isLin then
      (r.p1LoAt : ℝ) / (S18N : ℝ) ≤ normPrimePowerReal 1 rLo
    else
      ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 →
        ((r.p1LoAt : ℝ) / (S18N : ℝ)) * x ^ 2 - ((r.p2HiAt : ℝ) / (S18N : ℝ)) * x ^ 3 ≤
          max 0 (normPrimePowerReal 1 rLo * y ^ 2 - normPrimePowerReal 2 rLo * y ^ 3)
  blk_step : ∀ k, kStart ≤ k → k ≤ kCur →
    let blkSize := 2 * fsiR
    let bIdx := (k - 1) / blkSize
    let isStart := k = kStart ∨ k = bIdx * blkSize + 1
    let p := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    let rLo : ℝ := ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    let w : ℝ := binSurrMass fsiR k
    let s1 := if isStart then r.pr1B else r.pr1B - p.pr1B
    let s2 := if isStart then r.pr2B else r.pr2B - p.pr2B
    (¬ isStart → p.pr1B ≤ r.pr1B ∧ (isLin = false → p.pr2B ≤ r.pr2B)) ∧
    (s1 : ℝ) / (S18N : ℝ) ≤ w * Real.exp (4 * (rLo - 2 * (bIdx : ℝ))) * ((r.p1LoAt : ℝ) / (S18N : ℝ)) ∧
    (isLin = false → w * Real.exp (6 * (rLo - 2 * (bIdx : ℝ))) * ((r.p2HiAt : ℝ) / (S18N : ℝ)) ≤ (s2 : ℝ) / (S18N : ℝ))
  rem_mono_step : ∀ k, kStart < k → k ≤ kCur → 19 * fsiR < k →
    let rPrev := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    let rLoPrev : ℝ := ((k - 2 : ℕ) : ℝ) / (fsiR : ℝ)
    let rLo : ℝ := ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    ∀ v : ℝ, 2 * rLo ≤ v →
      if isLin then
        Real.exp (-(2 * (v - 2 * rLoPrev))) * ((rPrev.p1LoAt : ℝ) / (S18N : ℝ)) ≤
          Real.exp (-(2 * (v - 2 * rLo))) * ((r.p1LoAt : ℝ) / (S18N : ℝ))
      else
        Real.exp (-(2 * (v - 2 * rLoPrev))) * ((rPrev.p1LoAt : ℝ) / (S18N : ℝ)) -
          Real.exp (-(3 * (v - 2 * rLoPrev))) * ((rPrev.p2HiAt : ℝ) / (S18N : ℝ)) ≤
        Real.exp (-(2 * (v - 2 * rLo))) * ((r.p1LoAt : ℝ) / (S18N : ℝ)) -
          Real.exp (-(3 * (v - 2 * rLo))) * ((r.p2HiAt : ℝ) / (S18N : ℝ))

/-- Lift single-step `rem_mono_step` to any `k1 ≤ k2` on `(max kStart (19 * fsiR), kCur]`! -/
theorem RTableRowSteps.rem_mono {fsiR kStart tDen kCur : ℕ} {isLin : Bool} {revRows : List RRow}
    (h : RTableRowSteps fsiR kStart tDen isLin kCur revRows)
    {k1 k2 : ℕ} (hk1S : kStart ≤ k1) (hk1_19 : 19 * fsiR < k1) (hk12 : k1 ≤ k2) (hk2E : k2 ≤ kCur)
    {v : ℝ} (hv : 2 * (((k2 - 1 : ℕ) : ℝ) / (fsiR : ℝ)) ≤ v) :
    let r1 := rowAtRev kCur revRows k1; let r2 := rowAtRev kCur revRows k2
    let rLo1 : ℝ := ((k1 - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    let rLo2 : ℝ := ((k2 - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    if isLin then
      Real.exp (-(2 * (v - 2 * rLo1))) * ((r1.p1LoAt : ℝ) / (S18N : ℝ)) ≤
        Real.exp (-(2 * (v - 2 * rLo2))) * ((r2.p1LoAt : ℝ) / (S18N : ℝ))
    else
      Real.exp (-(2 * (v - 2 * rLo1))) * ((r1.p1LoAt : ℝ) / (S18N : ℝ)) -
        Real.exp (-(3 * (v - 2 * rLo1))) * ((r1.p2HiAt : ℝ) / (S18N : ℝ)) ≤
      Real.exp (-(2 * (v - 2 * rLo2))) * ((r2.p1LoAt : ℝ) / (S18N : ℝ)) -
        Real.exp (-(3 * (v - 2 * rLo2))) * ((r2.p2HiAt : ℝ) / (S18N : ℝ)) := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by lia
    subst this; cases isLin <;> exact le_rfl
  | succ m ih =>
    by_cases heq : k1 = m + 1
    · subst heq; cases isLin <;> exact le_rfl
    · have hk1m : k1 ≤ m := by lia
      have hvm : 2 * (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)) ≤ v := by
        refine le_trans ?_ hv
        have : ((m - 1 : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast (show m - 1 ≤ m by lia)
        have hfsi0 : (0 : ℝ) ≤ (fsiR : ℝ) := Nat.cast_nonneg _
        have hdiv : ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ) ≤ (m : ℝ) / (fsiR : ℝ) := div_le_div_of_nonneg_right this hfsi0
        simpa only [Nat.add_sub_cancel] using mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
      have hprev := ih hk1m (by lia) hvm
      have hstep := h.rem_mono_step (m + 1) (by lia) hk2E (by lia) v hv
      simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by lia] at hstep
      cases isLin <;> exact hprev.trans hstep

/-- Lift single-step block invariants `blk_step` to any subrange `[loK, hiK]` inside a single block `bIdx`. -/
theorem RTableRowSteps.blk_range {fsiR kStart tDen kCur : ℕ} {isLin : Bool} {revRows : List RRow}
    (h : RTableRowSteps fsiR kStart tDen isLin kCur revRows)
    {bIdx loK hiK : ℕ} (hloS : kStart ≤ loK) (hlohi : loK ≤ hiK) (hhiE : hiK ≤ kCur)
    (hlo_ge : bIdx * (2 * fsiR) + 1 ≤ loK) (hhi_le : hiK ≤ (bIdx + 1) * (2 * fsiR)) :
    let blkSize := 2 * fsiR
    let isStart := (loK == bIdx * blkSize + 1) || (loK == kStart)
    let rLoPrev := rowAtRev kCur revRows (loK - 1)
    let rHi := rowAtRev kCur revRows hiK
    let s1 := if isStart then rHi.pr1B else rHi.pr1B - rLoPrev.pr1B
    let s2 := if isStart then rHi.pr2B else rHi.pr2B - rLoPrev.pr2B
    (s1 : ℝ) / (S18N : ℝ) ≤
      ∑ m ∈ Finset.Icc loK hiK,
        binSurrMass fsiR m * Real.exp (4 * (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ))) *
          (((rowAtRev kCur revRows m).p1LoAt : ℝ) / (S18N : ℝ)) ∧
    (isLin = false →
      ∑ m ∈ Finset.Icc loK hiK,
        binSurrMass fsiR m * Real.exp (6 * (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ) - 2 * (bIdx : ℝ))) *
          (((rowAtRev kCur revRows m).p2HiAt : ℝ) / (S18N : ℝ)) ≤ (s2 : ℝ) / (S18N : ℝ)) := by
  intro blkSize isStart rLoPrev rHi s1 s2
  set bStart := max kStart (bIdx * blkSize + 1)
  have hbStart_le : bStart ≤ loK := max_le hloS hlo_ge
  have hbIdx_eq : ∀ m, bStart ≤ m → m ≤ hiK → (m - 1) / blkSize = bIdx := by
    intro m hm1 hm2
    have h1 : bIdx * blkSize ≤ m - 1 := by have : bIdx * blkSize + 1 ≤ bStart := le_max_right _ _; lia
    have h2 : m - 1 < (bIdx + 1) * blkSize := by lia
    have hfsi_pos : 0 < blkSize := by dsimp [blkSize]; lia
    exact Nat.div_eq_of_lt_le h1 h2
  have hisStart_iff : isStart = true ↔ loK = bStart := by
    dsimp [isStart, bStart]; simp only [Bool.or_eq_true, beq_iff_eq]; lia
  let st1 : ℕ → ℕ := fun m =>
    if m = bStart then (rowAtRev kCur revRows m).pr1B
    else (rowAtRev kCur revRows m).pr1B - (rowAtRev kCur revRows (m - 1)).pr1B
  let st2 : ℕ → ℕ := fun m =>
    if m = bStart then (rowAtRev kCur revRows m).pr2B
    else (rowAtRev kCur revRows m).pr2B - (rowAtRev kCur revRows (m - 1)).pr2B
  have htel1 : s1 = ∑ m ∈ Finset.Icc loK hiK, st1 m := by
    have ht := nat_block_telescope (f := fun m => (rowAtRev kCur revRows m).pr1B) (step := st1)
      hbStart_le hlohi (by dsimp [st1]; simp) (fun m hm1 hm2 => by
        have hmS : kStart ≤ m := by have : kStart ≤ bStart := le_max_left _ _; lia
        have hbi := hbIdx_eq m (by lia) hm2
        have hns : ¬ (m = kStart ∨ m = bIdx * blkSize + 1) := by dsimp [bStart] at hm1; lia
        have hblk := h.blk_step m hmS (hm2.trans hhiE)
        dsimp only at hblk; rw [hbi] at hblk
        have hle := hblk.1 hns |>.1
        dsimp [st1]; simp only [show m ≠ bStart by lia, ↓reduceIte]; lia)
    dsimp only [s1, rLoPrev, rHi]
    by_cases hst : loK = bStart
    · simp only [hisStart_iff.mpr hst, ↓reduceIte]; simpa [hst] using ht
    · have hf : isStart = false := Bool.eq_false_iff.mpr (fun he => hst (hisStart_iff.mp he))
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; simpa [hst] using ht
  refine ⟨?_, fun hlin => ?_⟩
  · rw [htel1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    have hmS : kStart ≤ m := hloS.trans hm.1
    have hbi := hbIdx_eq m (hbStart_le.trans hm.1) hm.2
    have hblk := h.blk_step m hmS (hm.2.trans hhiE)
    dsimp only at hblk; rw [hbi] at hblk
    have hcond : (m = kStart ∨ m = bIdx * blkSize + 1) ↔ m = bStart := by
      dsimp [bStart]; have : bIdx * blkSize + 1 ≤ m := hlo_ge.trans hm.1; lia
    have hst_eq : st1 m = if m = kStart ∨ m = bIdx * blkSize + 1 then (rowAtRev kCur revRows m).pr1B
        else (rowAtRev kCur revRows m).pr1B - (rowAtRev kCur revRows (m - 1)).pr1B := by
      dsimp [st1]; simp only [hcond]
    rw [hst_eq]; exact hblk.2.1
  · have htel2 : s2 = ∑ m ∈ Finset.Icc loK hiK, st2 m := by
      have ht := nat_block_telescope (f := fun m => (rowAtRev kCur revRows m).pr2B) (step := st2)
        hbStart_le hlohi (by dsimp [st2]; simp) (fun m hm1 hm2 => by
          have hmS : kStart ≤ m := by have : kStart ≤ bStart := le_max_left _ _; lia
          have hbi := hbIdx_eq m (by lia) hm2
          have hns : ¬ (m = kStart ∨ m = bIdx * blkSize + 1) := by dsimp [bStart] at hm1; lia
          have hblk := h.blk_step m hmS (hm2.trans hhiE)
          dsimp only at hblk; rw [hbi] at hblk
          have hle := (hblk.1 hns).2 hlin
          dsimp [st2]; simp only [show m ≠ bStart by lia, ↓reduceIte]; lia)
      dsimp only [s2, rLoPrev, rHi]
      by_cases hst : loK = bStart
      · simp only [hisStart_iff.mpr hst, ↓reduceIte]; simpa [hst] using ht
      · have hf : isStart = false := Bool.eq_false_iff.mpr (fun he => hst (hisStart_iff.mp he))
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; simpa [hst] using ht
    rw [htel2, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    have hmS : kStart ≤ m := hloS.trans hm.1
    have hbi := hbIdx_eq m (hbStart_le.trans hm.1) hm.2
    have hblk := h.blk_step m hmS (hm.2.trans hhiE)
    dsimp only at hblk; rw [hbi] at hblk
    have hcond : (m = kStart ∨ m = bIdx * blkSize + 1) ↔ m = bStart := by
      dsimp [bStart]; have : bIdx * blkSize + 1 ≤ m := hlo_ge.trans hm.1; lia
    have hst_eq : st2 m = if m = kStart ∨ m = bIdx * blkSize + 1 then (rowAtRev kCur revRows m).pr2B
        else (rowAtRev kCur revRows m).pr2B - (rowAtRev kCur revRows (m - 1)).pr2B := by
      dsimp [st2]; simp only [hcond]
    rw [hst_eq]; exact hblk.2.2 hlin

/-- Lift `pm_step`, `pk0_step`, `pk1_step`, `pe_step` to any range `Finset.Ioc k1 k2` (`kStart - 1 ≤ k1 ≤ k2 ≤ kCur`). -/
theorem RTableRowSteps.range_sums {fsiR kStart tDen kCur : ℕ} {isLin : Bool} {revRows : List RRow}
    (h : RTableRowSteps fsiR kStart tDen isLin kCur revRows)
    {k1 k2 : ℕ} (hk1 : kStart - 1 ≤ k1) (hk12 : k1 ≤ k2) (hk2 : k2 ≤ kCur) :
    let r1 := rowAtRev kCur revRows k1; let r2 := rowAtRev kCur revRows k2
    let tR : ℕ → ℝ := fun m => ((m - kStart : ℕ) : ℝ) / (tDen : ℝ)
    let w : ℕ → ℝ := fun m => binSurrMass fsiR m
    let rLo : ℕ → ℝ := fun m => ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    let rHi : ℕ → ℝ := fun m => (m : ℝ) / (fsiR : ℝ)
    let rRef : ℝ := (kStart : ℝ) / (fsiR : ℝ)
    (((r2.pmL.p0 - r1.pmL.p0 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc k1 k2, w m ∧
      ∑ m ∈ Finset.Ioc k1 k2, w m ≤ ((r2.pmH.p0 - r1.pmH.p0 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r2.pmL.p1 - r1.pmL.p1 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ∧
      ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ≤ ((r2.pmH.p1 - r1.pmH.p1 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r2.pmL.p2 - r1.pmL.p2 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 2 ∧
      ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 2 ≤ ((r2.pmH.p2 - r1.pmH.p2 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r2.pmL.p3 - r1.pmL.p3 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 3 ∧
      ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 3 ≤ ((r2.pmH.p3 - r1.pmH.p3 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r2.pmL.p4 - r1.pmL.p4 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 4 ∧
      ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 4 ≤ ((r2.pmH.p4 - r1.pmH.p4 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r2.pmL.p5 - r1.pmL.p5 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 5 ∧
      ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 5 ≤ ((r2.pmH.p5 - r1.pmH.p5 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (((r2.pmL.p6 - r1.pmL.p6 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 6 ∧
      ∑ m ∈ Finset.Ioc k1 k2, w m * tR m ^ 6 ≤ ((r2.pmH.p6 - r1.pmH.p6 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (if isLin then ∑ m ∈ Finset.Ioc k1 k2, w m * klExact (rLo m) ≤ ((r2.pk0 - r1.pk0 : ℕ) : ℝ) / (S18N : ℝ)
     else ∑ m ∈ Finset.Ioc k1 k2, w m * (normPrimePowerReal 1 (rLo m) - normPrimePowerReal 2 (rLo m)) ≤
            ((r2.pk0 - r1.pk0 : ℕ) : ℝ) / (S18N : ℝ)) ∧
    (isLin = false →
      ∑ m ∈ Finset.Ioc k1 k2, w m * ((normPrimePowerReal 3 (rLo m) - normPrimePowerReal 2 (rLo m)) +
          (normPrimePowerReal 4 (rLo m) - normPrimePowerReal 3 (rLo m)) / 2 +
          (normPrimePowerReal 5 (rLo m) - normPrimePowerReal 4 (rLo m)) / 3 +
          (normPrimePowerReal 6 (rLo m) - normPrimePowerReal 5 (rLo m)) / 4) ≤
        (((r2.pk1Pos - r1.pk1Pos : ℕ) : ℝ) - ((r2.pk1Neg - r1.pk1Neg : ℕ) : ℝ)) / (S18N : ℝ) ∧
      ∑ m ∈ Finset.Ioc k1 k2, w m * Real.exp ((rHi m - rRef) / 2) ≤ ((r2.pe0 - r1.pe0 : ℕ) : ℝ) / (S18N : ℝ) ∧
      ((r2.pe1 - r1.pe1 : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc k1 k2, w m * rHi m * Real.exp ((rHi m - rRef) / 2)) := by
  have hlift_le : ∀ (col : RRow → ℕ) (g : ℕ → ℝ),
      (∀ m, kStart ≤ m → m ≤ kCur → col (rowAtRev kCur revRows (m - 1)) ≤ col (rowAtRev kCur revRows m)) →
      (∀ m, kStart ≤ m → m ≤ kCur → ((col (rowAtRev kCur revRows m) - col (rowAtRev kCur revRows (m - 1)) : ℕ) : ℝ) / (S18N : ℝ) ≤ g m) →
      ((col (rowAtRev kCur revRows k2) - col (rowAtRev kCur revRows k1) : ℕ) : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc k1 k2, g m := by
    intro col g hmo hst
    have ht := (nat_telescope_Ioc (f := fun m => col (rowAtRev kCur revRows m)) hk12 (fun m hm1 hm2 => hmo m (by lia) (hm2.trans hk2))).2
    rw [ht, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun m hm => hst m (by simp only [Finset.mem_Ioc] at hm; lia) (by simp only [Finset.mem_Ioc] at hm; lia)
  have hlift_ge : ∀ (col : RRow → ℕ) (g : ℕ → ℝ),
      (∀ m, kStart ≤ m → m ≤ kCur → col (rowAtRev kCur revRows (m - 1)) ≤ col (rowAtRev kCur revRows m)) →
      (∀ m, kStart ≤ m → m ≤ kCur → g m ≤ ((col (rowAtRev kCur revRows m) - col (rowAtRev kCur revRows (m - 1)) : ℕ) : ℝ) / (S18N : ℝ)) →
      ∑ m ∈ Finset.Ioc k1 k2, g m ≤ ((col (rowAtRev kCur revRows k2) - col (rowAtRev kCur revRows k1) : ℕ) : ℝ) / (S18N : ℝ) := by
    intro col g hmo hst
    have ht := (nat_telescope_Ioc (f := fun m => col (rowAtRev kCur revRows m)) hk12 (fun m hm1 hm2 => hmo m (by lia) (hm2.trans hk2))).2
    rw [ht, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun m hm => hst m (by simp only [Finset.mem_Ioc] at hm; lia) (by simp only [Finset.mem_Ioc] at hm; lia)
  refine ⟨⟨hlift_le (fun r => r.pmL.p0) _ (fun m hm1 hm2 => (h.pmL_mono m hm1 hm2).1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).1.1),
           hlift_ge (fun r => r.pmH.p0) _ (fun m hm1 hm2 => (h.pmH_mono m hm1 hm2).1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).1.2)⟩,
          ⟨hlift_le (fun r => r.pmL.p1) _ (fun m hm1 hm2 => (h.pmL_mono m hm1 hm2).2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.1.1),
           hlift_ge (fun r => r.pmH.p1) _ (fun m hm1 hm2 => (h.pmH_mono m hm1 hm2).2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.1.2)⟩,
          ⟨hlift_le (fun r => r.pmL.p2) _ (fun m hm1 hm2 => (h.pmL_mono m hm1 hm2).2.2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.1.1),
           hlift_ge (fun r => r.pmH.p2) _ (fun m hm1 hm2 => (h.pmH_mono m hm1 hm2).2.2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.1.2)⟩,
          ⟨hlift_le (fun r => r.pmL.p3) _ (fun m hm1 hm2 => (h.pmL_mono m hm1 hm2).2.2.2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.2.1.1),
           hlift_ge (fun r => r.pmH.p3) _ (fun m hm1 hm2 => (h.pmH_mono m hm1 hm2).2.2.2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.2.1.2)⟩,
          ⟨hlift_le (fun r => r.pmL.p4) _ (fun m hm1 hm2 => (h.pmL_mono m hm1 hm2).2.2.2.2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.2.2.1.1),
           hlift_ge (fun r => r.pmH.p4) _ (fun m hm1 hm2 => (h.pmH_mono m hm1 hm2).2.2.2.2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.2.2.1.2)⟩,
          ⟨hlift_le (fun r => r.pmL.p5) _ (fun m hm1 hm2 => (h.pmL_mono m hm1 hm2).2.2.2.2.2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.2.2.2.1.1),
           hlift_ge (fun r => r.pmH.p5) _ (fun m hm1 hm2 => (h.pmH_mono m hm1 hm2).2.2.2.2.2.1) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.2.2.2.1.2)⟩,
          ⟨hlift_le (fun r => r.pmL.p6) _ (fun m hm1 hm2 => (h.pmL_mono m hm1 hm2).2.2.2.2.2.2) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.2.2.2.2.1),
           hlift_ge (fun r => r.pmH.p6) _ (fun m hm1 hm2 => (h.pmH_mono m hm1 hm2).2.2.2.2.2.2) (fun m hm1 hm2 => (h.pm_step m hm1 hm2).2.2.2.2.2.2.2)⟩,
          ?_, fun hlin => ?_⟩
  · cases hlin : isLin
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hlift_ge (fun r => r.pk0) _ (fun m hm1 hm2 => (h.pk0_step m hm1 hm2).1)
        (fun m hm1 hm2 => by have := (h.pk0_step m hm1 hm2).2; simp only [hlin, Bool.false_eq_true, ↓reduceIte] at this; exact this)
    · simp only [↓reduceIte]
      exact hlift_ge (fun r => r.pk0) _ (fun m hm1 hm2 => (h.pk0_step m hm1 hm2).1)
        (fun m hm1 hm2 => by have := (h.pk0_step m hm1 hm2).2; simp only [hlin, ↓reduceIte] at this; exact this)
  · refine ⟨?_,
      hlift_ge (fun r => r.pe0) _ (fun m hm1 hm2 => (h.pe_step hlin m hm1 hm2).1) (fun m hm1 hm2 => (h.pe_step hlin m hm1 hm2).2.2.1),
      hlift_le (fun r => r.pe1) _ (fun m hm1 hm2 => (h.pe_step hlin m hm1 hm2).2.1) (fun m hm1 hm2 => (h.pe_step hlin m hm1 hm2).2.2.2)⟩
    have htP := (nat_telescope_Ioc (f := fun m => (rowAtRev kCur revRows m).pk1Pos) hk12
      (fun m hm1 hm2 => (h.pk1_step hlin m (by lia) (hm2.trans hk2)).1)).2
    have htN := (nat_telescope_Ioc (f := fun m => (rowAtRev kCur revRows m).pk1Neg) hk12
      (fun m hm1 hm2 => (h.pk1_step hlin m (by lia) (hm2.trans hk2)).2.1)).2
    rw [htP, htN, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun m hm =>
      (h.pk1_step hlin m (by simp only [Finset.mem_Ioc] at hm; lia) (by simp only [Finset.mem_Ioc] at hm; lia)).2.2


end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
