import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvFast22

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Shared Arithmetic & Transcendental Outward-Rounding Soundness (`SwQrSoundArith.lean`)

Reusable Mathlib soundness lemmas shared by `SwQrSoundHarmonics`, `SwEnvSound`, and `SwQrSound`:
- `RatQ.toReal` transparent alias for `RatQ.val`, plus `min`/`max` lemmas;
- `SW22` arithmetic (`to22Hi`, `to22Lo`, `mulHi22`, `mulLo22`, `divHi22`, `sqrtHi22`, `logPosLo22`);
- `divLo18`, `logRatHi18`, `logRatLo18`, `logRatHi22`, `expNegLo18`, `expPosHi18`, `expPosHiSci18`;
- `SwSci18` operations (`mul`, `divNatCeil`, `add`, `sqrt`);
- Elementary analytic inequalities (`log (1 + t) ≤ t`, `t - t^2/2 ≤ log (1 + t)`, degree-6 Taylor for `exp (-x)`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs

/-- Transparent alias `RatQ.toReal` matching `RatQ.val` definitionally. -/
noncomputable abbrev RatQ.toReal (a : RatQ) : ℝ := a.val

namespace RatQ

theorem min_wf (a b : RatQ) (ha : a.WF) (hb : b.WF) : (a.min b).WF := by
  unfold RatQ.min; split_ifs <;> assumption

theorem min_val {a b : RatQ} (ha : a.WF) (hb : b.WF) :
    (a.min b).val = Min.min a.val b.val := by
  unfold RatQ.min
  by_cases h : a.val ≤ b.val
  · simp only [(le_iff ha hb).mpr h, ↓reduceIte, min_eq_left h]
  · have hf : a.le b = false := by
      cases hle : a.le b with
      | false => rfl
      | true => exact absurd ((le_iff ha hb).mp hle) h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, min_eq_right (le_of_not_ge h)]

theorem max_wf (a b : RatQ) (ha : a.WF) (hb : b.WF) : (a.max b).WF := by
  unfold RatQ.max; split_ifs <;> assumption

theorem max_val {a b : RatQ} (ha : a.WF) (hb : b.WF) :
    (a.max b).val = Max.max a.val b.val := by
  unfold RatQ.max
  by_cases h : a.val ≤ b.val
  · simp only [(le_iff ha hb).mpr h, ↓reduceIte, max_eq_right h]
  · have hf : a.le b = false := by
      cases hle : a.le b with
      | false => rfl
      | true => exact absurd ((le_iff ha hb).mp hle) h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, max_eq_left (le_of_not_ge h)]

theorem num_pos_of_isPos {a : RatQ} (h : a.isPos = true) : 0 < a.num :=
  (isPos_iff.mp h).1

theorem wf_of_isPos {a : RatQ} (h : a.isPos = true) : a.WF :=
  (isPos_iff.mp h).2

theorem wf_of_isNonneg {a : RatQ} (h : a.isNonneg = true) : a.WF :=
  (isNonneg_iff.mp h).2

theorem num_nonneg_of_isNonneg {a : RatQ} (h : a.isNonneg = true) : 0 ≤ a.num :=
  (isNonneg_iff.mp h).1

theorem toNat_num_div_den {a : RatQ} (h0 : 0 ≤ a.num) :
    ((a.num.toNat : ℝ) / (a.den : ℝ)) = a.val := by
  unfold val
  have h1 : (a.num.toNat : ℤ) = a.num := Int.toNat_of_nonneg h0
  rw [show (a.num.toNat : ℝ) = (a.num : ℝ) by exact_mod_cast h1]

end RatQ

end BuchstabSwitchingK2.FiniteSlabs

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-! ## Section 1: Elementary Real & Integer Rounding Lemmas -/

theorem ceilDiv_nonneg_int {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ ceilDiv a b := by
  have h := le_ceilDiv_real a hb
  have h0 : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) := div_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb.le)
  exact_mod_cast h0.trans h

theorem divLo18_sound {x y : ℝ} {a b : ℤ} (ha0 : 0 ≤ a) (hb : 0 < b)
    (hx : (a : ℝ) / (SW18 : ℝ) ≤ x) (hy : y ≤ (b : ℝ) / (SW18 : ℝ)) (hy_pos : 0 < y) :
    (divLo18 a b : ℝ) / (SW18 : ℝ) ≤ x / y := by
  unfold divLo18
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hed := ediv_real_le (a * SW18) hb
  push_cast at hed
  calc ((a * SW18 / b : ℤ) : ℝ) / (SW18 : ℝ)
      ≤ ((a : ℝ) * (SW18 : ℝ) / (b : ℝ)) / (SW18 : ℝ) :=
        div_le_div_of_nonneg_right hed SW18_real_pos.le
    _ = ((a : ℝ) / (SW18 : ℝ)) / ((b : ℝ) / (SW18 : ℝ)) := by
        field_simp [SW18_real_pos.ne', hbR.ne']
    _ ≤ ((a : ℝ) / (SW18 : ℝ)) / y :=
        div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast ha0) SW18_real_pos.le) hy_pos hy
    _ ≤ x / y := div_le_div_of_nonneg_right hx hy_pos.le

theorem to22Lo_le {a : RatQ} (ha : a.WF) : (to22Lo a : ℝ) / (SW22 : ℝ) ≤ a.val := by
  unfold to22Lo RatQ.val
  simp only [beq_false_of_ne ha.ne', Bool.false_eq_true, ↓reduceIte]
  have haZ : (0 : ℤ) < (a.den : ℤ) := Int.natCast_pos.mpr ha
  have h1 := ediv_real_le (a.num * SW22) haZ
  push_cast at h1
  rw [div_le_iff₀ SW22_real_pos]
  calc ((a.num * SW22 / (a.den : ℤ) : ℤ) : ℝ)
      ≤ (a.num : ℝ) * (SW22 : ℝ) / (a.den : ℝ) := h1
    _ = (a.num : ℝ) / (a.den : ℝ) * (SW22 : ℝ) := by ring

theorem le_to22Hi {a : RatQ} (ha : a.WF) : a.val ≤ (to22Hi a : ℝ) / (SW22 : ℝ) := by
  unfold to22Hi RatQ.val
  simp only [beq_false_of_ne ha.ne', Bool.false_eq_true, ↓reduceIte]
  have haZ : (0 : ℤ) < (a.den : ℤ) := Int.natCast_pos.mpr ha
  have h1 := le_ceilDiv_real (a.num * SW22) haZ
  push_cast at h1
  rw [le_div_iff₀ SW22_real_pos]
  calc (a.num : ℝ) / (a.den : ℝ) * (SW22 : ℝ)
      = (a.num : ℝ) * (SW22 : ℝ) / (a.den : ℝ) := by ring
    _ ≤ (ceilDiv (a.num * SW22) (a.den : ℤ) : ℝ) := h1

theorem mulHi22_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (SW22 : ℝ)) (hy : y ≤ (b : ℝ) / (SW22 : ℝ)) :
    x * y ≤ (mulHi22 a b : ℝ) / (SW22 : ℝ) := by
  unfold mulHi22
  have hcd := le_ceilDiv_real (a * b) SW22_pos
  push_cast at hcd
  calc x * y ≤ ((a : ℝ) / (SW22 : ℝ)) * ((b : ℝ) / (SW22 : ℝ)) :=
        mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = ((a : ℝ) * (b : ℝ) / (SW22 : ℝ)) / (SW22 : ℝ) := by ring
    _ ≤ (ceilDiv (a * b) SW22 : ℝ) / (SW22 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW22_real_pos.le

theorem mulLo22_sound {x y : ℝ} {a b : ℤ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hx : (a : ℝ) / (SW22 : ℝ) ≤ x) (hy : (b : ℝ) / (SW22 : ℝ) ≤ y) :
    (mulLo22 a b : ℝ) / (SW22 : ℝ) ≤ x * y := by
  unfold mulLo22
  have hed := ediv_real_le (a * b) SW22_pos
  push_cast at hed
  have haR : 0 ≤ (a : ℝ) / (SW22 : ℝ) := div_nonneg (by exact_mod_cast ha0) SW22_real_pos.le
  have hbR : 0 ≤ (b : ℝ) / (SW22 : ℝ) := div_nonneg (by exact_mod_cast hb0) SW22_real_pos.le
  calc ((a * b / SW22 : ℤ) : ℝ) / (SW22 : ℝ)
      ≤ ((a : ℝ) * (b : ℝ) / (SW22 : ℝ)) / (SW22 : ℝ) :=
        div_le_div_of_nonneg_right hed SW22_real_pos.le
    _ = ((a : ℝ) / (SW22 : ℝ)) * ((b : ℝ) / (SW22 : ℝ)) := by ring
    _ ≤ x * y := mul_le_mul hx hy hbR (haR.trans hx)

theorem divHi22_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hb : 0 < b)
    (hx : x ≤ (a : ℝ) / (SW22 : ℝ)) (hy : (b : ℝ) / (SW22 : ℝ) ≤ y) :
    x / y ≤ (divHi22 a b : ℝ) / (SW22 : ℝ) := by
  unfold divHi22
  have hnb : ¬ (b ≤ 0) := by lia
  simp only [bleInt_eq, decide_eq_false hnb, Bool.false_eq_true, ↓reduceIte]
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hbR SW22_real_pos) hy
  have hcd := le_ceilDiv_real (a * SW22) hb
  push_cast at hcd
  calc x / y ≤ ((a : ℝ) / (SW22 : ℝ)) / ((b : ℝ) / (SW22 : ℝ)) := by
        calc x / y ≤ ((a : ℝ) / (SW22 : ℝ)) / y := div_le_div_of_nonneg_right hx hy_pos.le
          _ ≤ ((a : ℝ) / (SW22 : ℝ)) / ((b : ℝ) / (SW22 : ℝ)) :=
              div_le_div_of_nonneg_left (hx0.trans hx) (div_pos hbR SW22_real_pos) hy
    _ = ((a : ℝ) * (SW22 : ℝ) / (b : ℝ)) / (SW22 : ℝ) := by
        field_simp [SW22_real_pos.ne', hbR.ne']
    _ ≤ (ceilDiv (a * SW22) b : ℝ) / (SW22 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW22_real_pos.le

theorem sqrtHi22_sound {x : ℝ} {a : ℤ} (hx : x ≤ (a : ℝ) / (SW22 : ℝ)) :
    Real.sqrt x ≤ (sqrtHi22 a : ℝ) / (SW22 : ℝ) := by
  unfold sqrtHi22
  by_cases ha0 : a ≤ 0
  · simp only [bleInt_eq, decide_eq_true ha0, ↓reduceIte, Int.cast_zero, zero_div]
    have hx0 : x ≤ 0 := hx.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha0) SW22_real_pos.le)
    rw [Real.sqrt_eq_zero_of_nonpos hx0]
  · simp only [bleInt_eq, decide_eq_false ha0, Bool.false_eq_true, ↓reduceIte]
    set prod := a.toNat * SW_PREC
    set r := Nat.sqrt prod
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by lia)
    have hprod_eq : (prod : ℝ) = (a : ℝ) * (SW22 : ℝ) := by
      dsimp [prod]; push_cast
      rw [show (a.toNat : ℝ) = (a : ℝ) by exact_mod_cast ha_eq,
          show (SW_PREC : ℝ) = (SW22 : ℝ) by exact_mod_cast SW_PREC_eq_SW22]
    split_ifs with hlt
    · have hsucc := Nat.lt_succ_sqrt prod
      have hle : prod ≤ (r + 1) ^ 2 := by rw [sq]; nlinarith [hsucc]
      have hprod_le : (prod : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle
      rw [Int.cast_natCast, Real.sqrt_le_iff]
      refine ⟨div_nonneg (Nat.cast_nonneg _) SW22_real_pos.le, hx.trans ?_⟩
      rw [div_pow, div_le_div_iff₀ SW22_real_pos (sq_pos_of_pos SW22_real_pos)]
      calc (a : ℝ) * (SW22 : ℝ) ^ 2 = (prod : ℝ) * (SW22 : ℝ) := by rw [hprod_eq]; ring
        _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * (SW22 : ℝ) := mul_le_mul_of_nonneg_right hprod_le SW22_real_pos.le
    · have hle : prod ≤ r ^ 2 := by rw [sq]; exact Nat.le_of_not_lt hlt
      have hprod_le : (prod : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hle
      rw [Int.cast_natCast, Real.sqrt_le_iff]
      refine ⟨div_nonneg (Nat.cast_nonneg _) SW22_real_pos.le, hx.trans ?_⟩
      rw [div_pow, div_le_div_iff₀ SW22_real_pos (sq_pos_of_pos SW22_real_pos)]
      calc (a : ℝ) * (SW22 : ℝ) ^ 2 = (prod : ℝ) * (SW22 : ℝ) := by rw [hprod_eq]; ring
        _ ≤ (r : ℝ) ^ 2 * (SW22 : ℝ) := mul_le_mul_of_nonneg_right hprod_le SW22_real_pos.le

/-! ## Section 2: `logPosLo22`, `logRat*`, `expNegLo18`, `expPosHi18`, `expPosHiSci18` Soundness -/

private theorem swLog2Floor_spec_local : ∀ (f num d2k k : ℕ),
    0 < d2k → d2k ≤ num → num < d2k * 2 ^ (f + 1) →
    let res := swLog2Floor f num d2k k
    res.1 = d2k * 2 ^ (res.2 - k) ∧ k ≤ res.2 ∧ res.1 ≤ num ∧ num < 2 * res.1
  | 0, num, d2k, k, _, hle, hlt => by
    dsimp only [swLog2Floor]
    exact ⟨by simp, le_rfl, hle, by simpa [pow_one, mul_comm] using hlt⟩
  | f + 1, num, d2k, k, hd, hle, hlt => by
    dsimp only [swLog2Floor]
    split_ifs with h2
    · have h2' : 2 * d2k ≤ num := by simp only [Nat.ble_eq] at h2; lia
      have hlt' : num < (2 * d2k) * 2 ^ (f + 1) := by
        have : (2 * d2k) * 2 ^ (f + 1) = d2k * 2 ^ (f + 2) := by ring
        lia
      obtain ⟨heq, hk1, h1, h2''⟩ := swLog2Floor_spec_local f num (2 * d2k) (k + 1) (by lia) h2' hlt'
      have hpow : 2 ^ ((swLog2Floor f num (2 * d2k) (k + 1)).2 - k) =
          2 * 2 ^ ((swLog2Floor f num (2 * d2k) (k + 1)).2 - (k + 1)) := by
        have hsub : (swLog2Floor f num (2 * d2k) (k + 1)).2 - k =
            ((swLog2Floor f num (2 * d2k) (k + 1)).2 - (k + 1)) + 1 := by lia
        rw [hsub, pow_succ, mul_comm]
      exact ⟨by rw [heq, hpow]; ring, by lia, h1, h2''⟩
    · have h2' : num < 2 * d2k := by simp only [Nat.ble_eq] at h2; lia
      exact ⟨by simp, le_rfl, hle, h2'⟩

theorem logPosLo22_sound {num den : ℕ} (hden : 0 < den) (hge : den ≤ num) (hlt : num < den * 2 ^ 200) :
    (logPosLo22 num den : ℝ) / (SW22 : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  unfold logPosLo22
  by_cases heq : num = den
  · subst heq
    have hc : (num == 0 || decide (num ≤ num)) = true := by simp
    simp only [hc, ↓reduceIte, Int.cast_zero, zero_div]
    rw [div_self (Nat.cast_ne_zero.mpr hden.ne'), Real.log_one]
  · have hlt_dn : ¬ num ≤ den := Nat.not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
    have hc : (den == 0 || decide (num ≤ den)) = false := by
      simp [beq_false_of_ne hden.ne', decide_eq_false hlt_dn]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hfuel : ∀ f : ℕ, 200 ≤ f + 1 → num < den * 2 ^ (f + 1) := fun f hf =>
      lt_of_lt_of_le hlt (Nat.mul_le_mul_left den (Nat.pow_le_pow_right (Nat.succ_pos 1) hf))
    have hsp := swLog2Floor_spec_local 1024 num den 0 hden hge (hfuel 1024 (by decide))
    clear hlt hfuel
    generalize swLog2Floor 1024 num den 0 = pair at hsp ⊢
    rcases pair with ⟨d2k, k⟩
    rcases hsp with ⟨hd2k_eq, _, hle_num, hlt_2d⟩
    simp only [Nat.sub_zero] at hd2k_eq
    have hd2k_pos : 0 < d2k := by rw [hd2k_eq]; exact mul_pos hden (pow_pos two_pos k)
    set u := num - d2k
    set w := num + d2k
    have hw_pos : 0 < w := by lia
    have h3u : 3 * u ≤ w := by lia
    have hat := atanh2Lo22_sound hw_pos h3u
    have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
        (k : ℝ) * Real.log 2 + Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) := by
      have hwu : ((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ)) = (num : ℝ) / (d2k : ℝ) := by
        have hwR : (w : ℝ) = (num : ℝ) + (d2k : ℝ) := by dsimp [w]; push_cast; rfl
        have huR : (u : ℝ) = (num : ℝ) - (d2k : ℝ) := by dsimp [u]; exact Nat.cast_sub hle_num
        rw [hwR, huR]
        have hd2kR : (d2k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd2k_pos.ne'
        field_simp [hd2kR]; ring
      rw [hwu, hd2k_eq]
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      have hnumR : (num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia : num ≠ 0)
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiv_eq : (num : ℝ) / ((den * 2 ^ k : ℕ) : ℝ) = ((num : ℝ) / (den : ℝ)) / (2 : ℝ) ^ k := by
        push_cast; rw [div_div]
      rw [hdiv_eq, Real.log_div (div_ne_zero hnumR hdenR) h2k_pos.ne', Real.log_pow]
      ring
    rw [hlog_eq, ← show ((SW_PREC : ℤ) : ℝ) = (SW22 : ℝ) by exact_mod_cast SW_PREC_eq_SW22]
    push_cast
    conv_lhs => rw [add_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left LOG2_LO22_sound (Nat.cast_nonneg k)) hat

theorem logPosLo22_nonneg (num den : ℕ) : 0 ≤ logPosLo22 num den := by
  unfold logPosLo22; split_ifs
  · exact le_rfl
  · exact Int.natCast_nonneg _

theorem logPosLo18_nonneg (num den : ℕ) : 0 ≤ logPosLo18 num den := by
  unfold logPosLo18; split_ifs
  · exact le_rfl
  · exact Int.natCast_nonneg _

theorem logPosHi18_nonneg (num den : ℕ) : 0 ≤ logPosHi18 num den := by
  unfold logPosHi18; split_ifs
  · exact le_rfl
  · exact Int.natCast_nonneg _

theorem logPosHi22_nonneg (num den : ℕ) : 0 ≤ logPosHi22 num den := by
  unfold logPosHi22; split_ifs
  · exact le_rfl
  · exact Int.natCast_nonneg _

private lemma rat_ratio_nat_bounds {a b : RatQ} (ha : a.isPos = true) (hb : b.isPos = true)
    (hba : b.val ≤ a.val) (hlt : a.val < b.val * ((2 ^ 200 : ℕ) : ℝ)) :
    0 < a.den * b.num.toNat ∧
    a.den * b.num.toNat ≤ a.num.toNat * b.den ∧
    a.num.toNat * b.den < a.den * b.num.toNat * 2 ^ 200 ∧
    ((a.num.toNat * b.den : ℕ) : ℝ) / ((a.den * b.num.toNat : ℕ) : ℝ) = a.val / b.val := by
  have ha0 : 0 < a.num := RatQ.num_pos_of_isPos ha
  have hb0 : 0 < b.num := RatQ.num_pos_of_isPos hb
  have hawf : 0 < a.den := RatQ.wf_of_isPos ha
  have hbwf : 0 < b.den := RatQ.wf_of_isPos hb
  have hden_pos : 0 < a.den * b.num.toNat := mul_pos hawf (by lia)
  have haeq : (a.num.toNat : ℝ) = (a.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha0.le
  have hbeq : (b.num.toNat : ℝ) = (b.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb0.le
  have hratio : ((a.num.toNat * b.den : ℕ) : ℝ) / ((a.den * b.num.toNat : ℕ) : ℝ) = a.val / b.val := by
    unfold RatQ.val; push_cast; rw [haeq, hbeq]
    have : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hawf.ne'
    have : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbwf.ne'
    have : (b.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0.ne'
    field_simp
  have hge : a.den * b.num.toNat ≤ a.num.toNat * b.den := by
    have h1 : (1 : ℝ) ≤ ((a.num.toNat * b.den : ℕ) : ℝ) / ((a.den * b.num.toNat : ℕ) : ℝ) := by
      rw [hratio, one_le_div (RatQ.isPos_val hb)]; exact hba
    rw [one_le_div (Nat.cast_pos.mpr hden_pos)] at h1
    exact Nat.cast_le.mp h1
  have hltN : a.num.toNat * b.den < a.den * b.num.toNat * 2 ^ 200 := by
    have h1 : ((a.num.toNat * b.den : ℕ) : ℝ) / ((a.den * b.num.toNat : ℕ) : ℝ) < ((2 ^ 200 : ℕ) : ℝ) := by
      rw [hratio, div_lt_iff₀ (RatQ.isPos_val hb), mul_comm]; exact hlt
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hden_pos), mul_comm ((2 ^ 200 : ℕ) : ℝ), ← Nat.cast_mul] at h1
    exact Nat.cast_lt.mp h1
  exact ⟨hden_pos, hge, hltN, hratio⟩

theorem real_lt_mul_two_pow_200_of_le {x y : ℝ} {K : ℕ} (hy : 0 < y) (hK : K < 2 ^ 200)
    (hxy : x ≤ y * (K : ℝ)) : x < y * ((2 ^ 200 : ℕ) : ℝ) :=
  lt_of_le_of_lt hxy (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hK) hy)

theorem logRatHi18_sound {a b : RatQ} (ha : a.isPos = true) (hb : b.isPos = true)
    (hba : b.val ≤ a.val) (hlt : a.val < b.val * ((2 ^ 200 : ℕ) : ℝ)) :
    Real.log (a.val / b.val) ≤ (logRatHi18 a b : ℝ) / (SW18 : ℝ) := by
  unfold logRatHi18
  simp only [ha, hb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hden_pos, hge, hltN, hratio⟩ := rat_ratio_nat_bounds ha hb hba hlt
  rw [← hratio]; exact logPosHi18_sound hden_pos hge hltN

theorem logRatHi22_sound {a b : RatQ} (ha : a.isPos = true) (hb : b.isPos = true)
    (hba : b.val ≤ a.val) (hlt : a.val < b.val * ((2 ^ 200 : ℕ) : ℝ)) :
    Real.log (a.val / b.val) ≤ (SwAuditChunks.logRatHi22 a b : ℝ) / (SW22 : ℝ) := by
  unfold SwAuditChunks.logRatHi22
  simp only [ha, hb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hden_pos, hge, hltN, hratio⟩ := rat_ratio_nat_bounds ha hb hba hlt
  rw [← hratio]; exact logPosHi22_sound hden_pos hge hltN

theorem logRatHi22_cert_sound {a b : RatQ} (ha : a.isPos = true) (hb : b.isPos = true)
    (hba : b.val ≤ a.val) (hlt : a.val < b.val * ((2 ^ 200 : ℕ) : ℝ)) :
    Real.log (a.val / b.val) ≤ (FiniteSlabs.logRatHi22 a b : ℝ) / (SW22 : ℝ) :=
  logRatHi22_sound ha hb hba hlt

theorem expNegLo18_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 64) :
    0 ≤ expNegLo18 num den ∧
    (expNegLo18 num den : ℝ) / (SW18 : ℝ) ≤ Real.exp (-((num : ℝ) / (den : ℝ))) := by
  unfold expNegLo18
  have hexp := expPosHi20_sound hden hsmall
  generalize expPosHi20 num den = r at hexp ⊢
  rcases r with ⟨mHi, eHi⟩
  dsimp only at hexp ⊢
  rcases hexp with ⟨hm_pos, hexp_le⟩
  have hnot : ¬ (mHi ≤ 0) := by lia
  simp only [bleInt_eq, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
  have hmR : (0 : ℝ) < (mHi : ℝ) := by exact_mod_cast hm_pos
  rw [Real.exp_neg]
  by_cases he : eHi ≤ 0
  · simp only [decide_eq_true he, ↓reduceIte]
    split_ifs with hp
    · simp only [Int.cast_zero, zero_div]
      exact ⟨le_rfl, inv_nonneg.mpr (Real.exp_pos _).le⟩
    · have hp' : ¬ (80 ≤ (-eHi).toNat) := by simpa [Nat.ble_eq] using hp
      have hplt : (-eHi).toNat < 2 ^ 64 := by lia
      have hp_eq : ((-eHi).toNat : ℤ) = -eHi := Int.toNat_of_nonneg (by lia)
      have hpow_pos : (0 : ℤ) < swPow10Int (-eHi).toNat := swPow10Int_pos hplt
      have hpow_real : (swPow10Int (-eHi).toNat : ℝ) = (10 : ℝ) ^ (-eHi).toNat := swPow10Int_real hplt
      refine ⟨Int.ediv_nonneg (mul_nonneg SW18_pos.le hpow_pos.le) hm_pos.le, ?_⟩
      have hed := ediv_real_le (SW18 * swPow10Int (-eHi).toNat) hm_pos
      push_cast at hed
      have h10 : (10 : ℝ) ^ eHi = ((10 : ℝ) ^ (-eHi).toNat)⁻¹ := by
        have heq : eHi = -(((-eHi).toNat : ℕ) : ℤ) := by lia
        conv_lhs => rw [heq]
        rw [zpow_neg, zpow_natCast]
      calc ((SW18 * swPow10Int (-eHi).toNat / mHi : ℤ) : ℝ) / (SW18 : ℝ)
          ≤ ((SW18 : ℝ) * (swPow10Int (-eHi).toNat : ℝ) / (mHi : ℝ)) / (SW18 : ℝ) :=
            div_le_div_of_nonneg_right hed SW18_real_pos.le
        _ = ((mHi : ℝ) * (10 : ℝ) ^ eHi)⁻¹ := by
            rw [hpow_real, h10]; field_simp [SW18_real_pos.ne', hmR.ne']
        _ ≤ (Real.exp ((num : ℝ) / (den : ℝ)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) hexp_le
  · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hp
    · simp only [Int.cast_zero, zero_div]
      exact ⟨le_rfl, inv_nonneg.mpr (Real.exp_pos _).le⟩
    · have hp' : ¬ (40 ≤ eHi.toNat) := by simpa [Nat.ble_eq] using hp
      have hplt : eHi.toNat < 2 ^ 64 := by lia
      have hp_eq : (eHi.toNat : ℤ) = eHi := Int.toNat_of_nonneg (by lia)
      have hpow_pos : (0 : ℤ) < swPow10Int eHi.toNat := swPow10Int_pos hplt
      have hpow_real : (swPow10Int eHi.toNat : ℝ) = (10 : ℝ) ^ eHi.toNat := swPow10Int_real hplt
      have hden_pos : (0 : ℤ) < mHi * swPow10Int eHi.toNat := mul_pos hm_pos hpow_pos
      refine ⟨Int.ediv_nonneg SW18_pos.le hden_pos.le, ?_⟩
      have hed := ediv_real_le SW18 hden_pos
      push_cast at hed
      have h10 : (10 : ℝ) ^ eHi = (10 : ℝ) ^ eHi.toNat := by
        conv_lhs => rw [← hp_eq]
        rw [zpow_natCast]
      calc ((SW18 / (mHi * swPow10Int eHi.toNat) : ℤ) : ℝ) / (SW18 : ℝ)
          ≤ ((SW18 : ℝ) / ((mHi : ℝ) * (swPow10Int eHi.toNat : ℝ))) / (SW18 : ℝ) :=
            div_le_div_of_nonneg_right hed SW18_real_pos.le
        _ = ((mHi : ℝ) * (10 : ℝ) ^ eHi)⁻¹ := by
            rw [hpow_real, h10]; field_simp [SW18_real_pos.ne', hmR.ne']
        _ ≤ (Real.exp ((num : ℝ) / (den : ℝ)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) hexp_le

theorem expPosHiSci18_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 64) :
    SwSci18.MemUpper (Real.exp ((num : ℝ) / (den : ℝ))) (expPosHiSci18 num den) := by
  unfold expPosHiSci18
  have hexp := expPosHi20_sound hden hsmall
  generalize expPosHi20 num den = r at hexp ⊢
  exact SwSci18.normPos_mem r.1 r.2 hexp.2

theorem expPosHi18_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 64)
    (he_bd : (expPosHi20 num den).2 < 2 ^ 60 ∧ -(2 ^ 60 : ℤ) < (expPosHi20 num den).2) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ (expPosHi18 num den : ℝ) / (SW18 : ℝ) := by
  unfold expPosHi18
  have hexp := expPosHi20_sound hden hsmall
  generalize expPosHi20 num den = r at hexp he_bd ⊢
  rcases r with ⟨m, e⟩
  dsimp only at hexp he_bd ⊢
  rcases hexp with ⟨hm_pos, hexp_le⟩
  rcases he_bd with ⟨he_hi, he_lo⟩
  have h10_ne : (10 : ℝ) ≠ 0 := by norm_num
  by_cases hs : 0 ≤ e + 18
  · simp only [bleInt_eq, decide_eq_true hs, ↓reduceIte]
    have hlt : (e + 18).toNat < 2 ^ 64 := by lia
    have hpow := swPow10Int_real hlt
    have hsh_eq : ((e + 18).toNat : ℤ) = e + 18 := Int.toNat_of_nonneg hs
    refine hexp_le.trans ?_
    push_cast; rw [hpow, SW18_real_eq_pow]
    have h10 : (10 : ℝ) ^ e = (10 : ℝ) ^ (e + 18).toNat / (10 : ℝ) ^ (18 : ℕ) := by
      rw [← zpow_natCast (10 : ℝ) (e + 18).toNat, hsh_eq, ← zpow_natCast (10 : ℝ) 18,
          ← zpow_sub₀ h10_ne]; congr 1; lia
    rw [h10]; ring_nf; exact le_rfl
  · simp only [bleInt_eq, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
    have hlt : (-(e + 18)).toNat < 2 ^ 64 := by lia
    have hpow_pos := swPow10Int_pos hlt
    have hpow := swPow10Int_real hlt
    have hsh_eq : ((-(e + 18)).toNat : ℤ) = -(e + 18) := Int.toNat_of_nonneg (by lia)
    have hcd := le_ceilDiv_real m hpow_pos
    refine hexp_le.trans ?_
    have h10 : (10 : ℝ) ^ e = ((10 : ℝ) ^ (-(e + 18)).toNat)⁻¹ / (10 : ℝ) ^ (18 : ℕ) := by
      rw [← zpow_natCast (10 : ℝ) (-(e + 18)).toNat, ← zpow_neg, hsh_eq,
          ← zpow_natCast (10 : ℝ) 18, ← zpow_sub₀ h10_ne]; congr 1; lia
    rw [h10, SW18_real_eq_pow]
    calc (m : ℝ) * (((10 : ℝ) ^ (-(e + 18)).toNat)⁻¹ / (10 : ℝ) ^ (18 : ℕ))
        = ((m : ℝ) / (swPow10Int (-(e + 18)).toNat : ℝ)) / (10 : ℝ) ^ (18 : ℕ) := by
            rw [hpow]; ring
      _ ≤ (ceilDiv m (swPow10Int (-(e + 18)).toNat) : ℝ) / (10 : ℝ) ^ (18 : ℕ) :=
            div_le_div_of_nonneg_right hcd (by positivity)

/-! ## Section 3: `SwSci18` Operation Soundness (`mul`, `divNatCeil`, `add`, `sqrt`) -/

theorem SwSci18.mul_mem {x y : ℝ} {a b : SwSci18} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : SwSci18.MemUpper x a) (hb : SwSci18.MemUpper y b) :
    SwSci18.MemUpper (x * y) (a.mul b) := by
  unfold SwSci18.mul
  by_cases hz : a.mant = 0 ∨ b.mant = 0
  · have hcond : (a.mant == 0 || b.mant == 0) = true := by
      rcases hz with h | h <;> simp [h]
    simp only [hcond, ↓reduceIte]
    have hxy0 : x * y ≤ 0 := by
      rcases hz with h | h
      · have hxle : x ≤ 0 := by have := ha.2; unfold SwSci18.val at this; rw [h] at this; simpa using this
        exact mul_nonpos_of_nonpos_of_nonneg hxle hy0
      · have hyle : y ≤ 0 := by have := hb.2; unfold SwSci18.val at this; rw [h] at this; simpa using this
        exact mul_nonpos_of_nonneg_of_nonpos hx0 hyle
    exact SwSci18.zero_mem hxy0
  · push Not at hz
    have hcond : (a.mant == 0 || b.mant == 0) = false := by
      simp [beq_false_of_ne hz.1, beq_false_of_ne hz.2]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hq_nn : 0 ≤ ceilDiv (a.mant * b.mant) SW18 :=
      ceilDiv_nonneg_int (mul_nonneg ha.1 hb.1) SW18_pos
    have hcd := le_ceilDiv_real (a.mant * b.mant) SW18_pos
    push_cast at hcd
    have h10_ne : (10 : ℝ) ≠ 0 := by norm_num
    have h10_pos : (0 : ℝ) < 10 := by norm_num
    have hbase : x * y ≤ (ceilDiv (a.mant * b.mant) SW18 : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) := by
      calc x * y ≤ a.val * b.val := mul_le_mul ha.2 hb.2 hy0 (hx0.trans ha.2)
        _ = ((a.mant : ℝ) * (b.mant : ℝ) / (SW18 : ℝ)) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) := by
            unfold SwSci18.val
            rw [SW18_real_eq_pow, zpow_add₀ h10_ne, zpow_add₀ h10_ne,
                show (10 : ℝ) ^ (18 : ℤ) = (10 : ℝ) ^ (18 : ℕ) by norm_num]
            field_simp [h10_ne]
        _ ≤ (ceilDiv (a.mant * b.mant) SW18 : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) :=
            mul_le_mul_of_nonneg_right hcd (zpow_nonneg h10_pos.le _)
    by_cases hhi : SWSCI18_HI ≤ ceilDiv (a.mant * b.mant) SW18
    · simp only [bleInt_eq, decide_eq_true hhi, ↓reduceIte]
      have hcd2 := le_ceilDiv_real (ceilDiv (a.mant * b.mant) SW18) (by norm_num : (0 : ℤ) < 10)
      push_cast at hcd2
      refine ⟨ceilDiv_nonneg_int hq_nn (by norm_num), hbase.trans ?_⟩
      unfold SwSci18.val
      have hexp : (10 : ℝ) ^ (a.exp10 + b.exp10 + 19) = (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) * 10 := by
        rw [show a.exp10 + b.exp10 + 19 = (a.exp10 + b.exp10 + 18) + 1 by lia, zpow_add_one₀ h10_ne]
      rw [hexp]
      have h10c : (ceilDiv (a.mant * b.mant) SW18 : ℝ) ≤
          (ceilDiv (ceilDiv (a.mant * b.mant) SW18) 10 : ℝ) * 10 := (div_le_iff₀ h10_pos).mp hcd2
      calc (ceilDiv (a.mant * b.mant) SW18 : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 18)
          ≤ ((ceilDiv (ceilDiv (a.mant * b.mant) SW18) 10 : ℝ) * 10) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) :=
            mul_le_mul_of_nonneg_right h10c (zpow_nonneg h10_pos.le _)
        _ = (ceilDiv (ceilDiv (a.mant * b.mant) SW18) 10 : ℝ) * ((10 : ℝ) ^ (a.exp10 + b.exp10 + 18) * 10) := by ring
    · simp only [bleInt_eq, decide_eq_false hhi, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hq_nn, hbase⟩

theorem SwSci18.divNatCeil_mem {x : ℝ} {a : SwSci18} {d : ℕ} (hd : 0 < d)
    (ha : SwSci18.MemUpper x a) :
    SwSci18.MemUpper (x / (d : ℝ)) (a.divNatCeil d) := by
  unfold SwSci18.divNatCeil
  by_cases ha0 : a.mant = 0
  · simp only [ha0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    have hxle : x ≤ 0 := by have := ha.2; unfold SwSci18.val at this; rw [ha0] at this; simpa using this
    exact SwSci18.zero_mem (div_nonpos_of_nonpos_of_nonneg hxle (Nat.cast_nonneg d))
  · have hc : (a.mant == 0 || d == 0) = false := by
      simp [beq_false_of_ne ha0, beq_false_of_ne hd.ne']
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine SwSci18.normPos_mem _ _ ?_
    have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hcd := le_ceilDiv_real (a.mant * SW18) hdZ
    push_cast at hcd
    have h10_ne : (10 : ℝ) ≠ 0 := by norm_num
    calc x / (d : ℝ) ≤ a.val / (d : ℝ) := div_le_div_of_nonneg_right ha.2 hdR.le
      _ = ((a.mant : ℝ) * (SW18 : ℝ) / (d : ℝ)) * (10 : ℝ) ^ (a.exp10 - 18) := by
          unfold SwSci18.val
          rw [SW18_real_eq_pow, zpow_sub₀ h10_ne,
              show (10 : ℝ) ^ (18 : ℤ) = (10 : ℝ) ^ (18 : ℕ) by norm_num]
          field_simp [h10_ne, hdR.ne']
      _ ≤ (ceilDiv (a.mant * SW18) (d : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 - 18) :=
          mul_le_mul_of_nonneg_right hcd (zpow_nonneg (by norm_num) _)

private theorem addOrdered_mem {am ae bm be : ℤ} (ham : 0 ≤ am) (hbm : 0 ≤ bm) (hbe : be ≤ ae) :
    SwSci18.MemUpper ((am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be)
      (SwSci18.addOrdered am ae bm be) := by
  unfold SwSci18.addOrdered
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  have h10_ne : (10 : ℝ) ≠ 0 := by norm_num
  have hstep_norm : ∀ s : ℤ, 0 ≤ s →
      (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be ≤ (s : ℝ) * (10 : ℝ) ^ ae →
      SwSci18.MemUpper ((am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be)
        (if bleInt SWSCI18_HI s then ⟨ceilDiv s 10, ae + 1⟩ else ⟨s, ae⟩) := by
    intro s hs hle
    by_cases hhi : SWSCI18_HI ≤ s
    · simp only [bleInt_eq, decide_eq_true hhi, ↓reduceIte]
      have hcd := le_ceilDiv_real s (by norm_num : (0 : ℤ) < 10)
      push_cast at hcd
      have h10c : (s : ℝ) ≤ (ceilDiv s 10 : ℝ) * 10 := (div_le_iff₀ h10_pos).mp hcd
      refine ⟨ceilDiv_nonneg_int hs (by norm_num), hle.trans ?_⟩
      unfold SwSci18.val; rw [zpow_add_one₀ h10_ne]
      calc (s : ℝ) * (10 : ℝ) ^ ae ≤ ((ceilDiv s 10 : ℝ) * 10) * (10 : ℝ) ^ ae :=
            mul_le_mul_of_nonneg_right h10c (zpow_nonneg h10_pos.le _)
        _ = (ceilDiv s 10 : ℝ) * ((10 : ℝ) ^ ae * 10) := by ring
    · simp only [bleInt_eq, decide_eq_false hhi, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hs, hle⟩
  by_cases h1 : 22 < ae - be ∧ bm ≤ SWSCI18_HI
  · have hc : (bltInt 22 (ae - be) && bleInt bm SWSCI18_HI) = true := by
      simp [bltInt_eq, bleInt_eq, h1.1, h1.2]
    simp only [hc, ↓reduceIte]
    refine ⟨by lia, ?_⟩
    unfold SwSci18.val; push_cast
    have hbm_le : (bm : ℝ) * (10 : ℝ) ^ be ≤ (10 : ℝ) ^ ae := by
      have hS : (SWSCI18_HI : ℝ) = (10 : ℝ) ^ (19 : ℤ) := by unfold SWSCI18_HI; norm_num
      have hbmR : (bm : ℝ) ≤ (10 : ℝ) ^ (19 : ℤ) := by rw [← hS]; exact_mod_cast h1.2
      calc (bm : ℝ) * (10 : ℝ) ^ be ≤ (10 : ℝ) ^ (19 : ℤ) * (10 : ℝ) ^ be :=
            mul_le_mul_of_nonneg_right hbmR (zpow_nonneg h10_pos.le _)
        _ = (10 : ℝ) ^ (19 + be) := by rw [← zpow_add₀ h10_ne]
        _ ≤ (10 : ℝ) ^ ae := zpow_le_zpow_right₀ (by norm_num) (by lia)
    linarith
  · have hc : (bltInt 22 (ae - be) && bleInt bm SWSCI18_HI) = false := by
      rw [Bool.and_eq_false_iff, bltInt_eq, bleInt_eq]; simp only [decide_eq_false_iff_not]; tauto
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases h60 : 60 < ae - be
    · simp only [bltInt_eq, decide_eq_true h60, ↓reduceIte]
      have hp_pos : (0 : ℤ) < swPow10Int 60 := swPow10Int_pos (by decide)
      have hp_real : (swPow10Int 60 : ℝ) = (10 : ℝ) ^ (60 : ℕ) := swPow10Int_real (by decide)
      have hs_nn : 0 ≤ am + ceilDiv bm (swPow10Int 60) := add_nonneg ham (ceilDiv_nonneg_int hbm hp_pos)
      refine hstep_norm _ hs_nn ?_
      have hcd := le_ceilDiv_real bm hp_pos
      have hbe_le : (10 : ℝ) ^ be ≤ (10 : ℝ) ^ (ae - 60) := zpow_le_zpow_right₀ (by norm_num) (by lia)
      have hterm : (bm : ℝ) * (10 : ℝ) ^ be ≤ (ceilDiv bm (swPow10Int 60) : ℝ) * (10 : ℝ) ^ ae := by
        calc (bm : ℝ) * (10 : ℝ) ^ be ≤ (bm : ℝ) * (10 : ℝ) ^ (ae - 60) :=
              mul_le_mul_of_nonneg_left hbe_le (by exact_mod_cast hbm)
          _ = ((bm : ℝ) / (swPow10Int 60 : ℝ)) * (10 : ℝ) ^ ae := by
              rw [hp_real, zpow_sub₀ h10_ne, show (10 : ℝ) ^ (60 : ℤ) = (10 : ℝ) ^ (60 : ℕ) by norm_num]; ring
          _ ≤ (ceilDiv bm (swPow10Int 60) : ℝ) * (10 : ℝ) ^ ae :=
              mul_le_mul_of_nonneg_right hcd (zpow_nonneg h10_pos.le _)
      push_cast; linarith
    · simp only [bltInt_eq, decide_eq_false h60, Bool.false_eq_true, ↓reduceIte]
      have hdlt : (ae - be).toNat < 2 ^ 64 := by lia
      have hd_eq : ((ae - be).toNat : ℤ) = ae - be := Int.toNat_of_nonneg (by lia)
      have hp_pos : (0 : ℤ) < swPow10Int (ae - be).toNat := swPow10Int_pos hdlt
      have hp_real : (swPow10Int (ae - be).toNat : ℝ) = (10 : ℝ) ^ (ae - be).toNat := swPow10Int_real hdlt
      have hs_nn : 0 ≤ am + ceilDiv bm (swPow10Int (ae - be).toNat) :=
        add_nonneg ham (ceilDiv_nonneg_int hbm hp_pos)
      refine hstep_norm _ hs_nn ?_
      have hcd := le_ceilDiv_real bm hp_pos
      have hterm : (bm : ℝ) * (10 : ℝ) ^ be ≤ (ceilDiv bm (swPow10Int (ae - be).toNat) : ℝ) * (10 : ℝ) ^ ae := by
        have hpow : (10 : ℝ) ^ be = (10 : ℝ) ^ ae / (10 : ℝ) ^ (ae - be).toNat := by
          rw [← zpow_natCast (10 : ℝ) (ae - be).toNat, hd_eq, ← zpow_sub₀ h10_ne]
          congr 1; lia
        calc (bm : ℝ) * (10 : ℝ) ^ be
            = ((bm : ℝ) / (swPow10Int (ae - be).toNat : ℝ)) * (10 : ℝ) ^ ae := by rw [hp_real, hpow]; ring
          _ ≤ (ceilDiv bm (swPow10Int (ae - be).toNat) : ℝ) * (10 : ℝ) ^ ae :=
              mul_le_mul_of_nonneg_right hcd (zpow_nonneg h10_pos.le _)
      push_cast; linarith

theorem SwSci18.add_mem {x y : ℝ} {a b : SwSci18}
    (ha : SwSci18.MemUpper x a) (hb : SwSci18.MemUpper y b) :
    SwSci18.MemUpper (x + y) (a.add b) := by
  unfold SwSci18.add
  by_cases ha0 : a.mant = 0
  · simp only [ha0, beq_self_eq_true, ↓reduceIte]
    have hxle : x ≤ 0 := by have := ha.2; unfold SwSci18.val at this; rw [ha0] at this; simpa using this
    exact ⟨hb.1, by linarith [hb.2]⟩
  · simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : b.mant = 0
    · simp only [hb0, beq_self_eq_true, ↓reduceIte]
      have hyle : y ≤ 0 := by have := hb.2; unfold SwSci18.val at this; rw [hb0] at this; simpa using this
      exact ⟨ha.1, by linarith [ha.2]⟩
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : b.exp10 ≤ a.exp10
      · simp only [bleInt_eq, decide_eq_true hle, ↓reduceIte]
        have h := addOrdered_mem ha.1 hb.1 hle
        exact ⟨h.1, (add_le_add ha.2 hb.2).trans h.2⟩
      · simp only [bleInt_eq, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
        have h := addOrdered_mem hb.1 ha.1 (le_of_not_ge hle)
        have h2 : y + x ≤ (b.mant : ℝ) * (10 : ℝ) ^ b.exp10 + (a.mant : ℝ) * (10 : ℝ) ^ a.exp10 :=
          add_le_add hb.2 ha.2
        exact ⟨h.1, by linarith [h.2, h2]⟩

theorem SwSci18.sqrt_mem {x : ℝ} {a : SwSci18} (ha : SwSci18.MemUpper x a) :
    SwSci18.MemUpper (Real.sqrt x) a.sqrt := by
  unfold SwSci18.sqrt
  by_cases ha0 : a.mant ≤ 0
  · simp only [bleInt_eq, decide_eq_true ha0, ↓reduceIte]
    have hx0 : x ≤ 0 := ha.2.trans (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha0) (zpow_nonneg (by norm_num) _))
    rw [Real.sqrt_eq_zero_of_nonpos hx0]; exact SwSci18.zero_mem le_rfl
  · simp only [bleInt_eq, decide_eq_false ha0, Bool.false_eq_true, ↓reduceIte]
    have hm_pos : 0 < a.mant := by lia
    have h10_ne : (10 : ℝ) ≠ 0 := by norm_num
    have h10_pos : (0 : ℝ) < 10 := by norm_num
    set mEven : ℤ := if a.exp10 % 2 == 0 then a.mant else a.mant * 10
    set eHalf : ℤ := if a.exp10 % 2 == 0 then a.exp10 / 2 else (a.exp10 - 1) / 2
    have hpair : (if a.exp10 % 2 == 0 then (a.mant, a.exp10 / 2) else (a.mant * 10, (a.exp10 - 1) / 2)) =
        (mEven, eHalf) := by dsimp [mEven, eHalf]; split_ifs <;> rfl
    rw [hpair]
    have hme_nn : 0 ≤ mEven := by dsimp [mEven]; split_ifs <;> lia
    have hval_eq : a.val = (mEven : ℝ) * (10 : ℝ) ^ (2 * eHalf) := by
      unfold SwSci18.val; dsimp [mEven, eHalf]
      by_cases hev : a.exp10 % 2 = 0
      · simp only [beq_iff_eq, hev, ↓reduceIte]
        have h2 : 2 * (a.exp10 / 2) = a.exp10 := by lia
        rw [h2]
      · simp only [beq_iff_eq, hev, ↓reduceIte]
        have h2 : 2 * ((a.exp10 - 1) / 2) + 1 = a.exp10 := by lia
        push_cast
        calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
            = (a.mant : ℝ) * (10 : ℝ) ^ (2 * ((a.exp10 - 1) / 2) + 1) := by rw [h2]
          _ = (a.mant : ℝ) * ((10 : ℝ) ^ (2 * ((a.exp10 - 1) / 2)) * 10) := by rw [zpow_add_one₀ h10_ne]
          _ = (a.mant : ℝ) * 10 * (10 : ℝ) ^ (2 * ((a.exp10 - 1) / 2)) := by ring
    set prod := mEven.toNat * SW18_NAT
    set r := Nat.sqrt prod
    set rHi : ℤ := if r * r < prod then (r + 1 : ℕ) else (r : ℕ)
    have hme_eq : (mEven.toNat : ℤ) = mEven := Int.toNat_of_nonneg hme_nn
    have hprod_eq : (prod : ℝ) = (mEven : ℝ) * (SW18 : ℝ) := by
      dsimp [prod]; push_cast
      rw [show (mEven.toNat : ℝ) = (mEven : ℝ) by exact_mod_cast hme_eq,
          show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
    have hrHi_nn : 0 ≤ rHi := by dsimp [rHi]; split_ifs <;> positivity
    have hprod_le : (prod : ℝ) ≤ (rHi : ℝ) ^ 2 := by
      dsimp [rHi]
      split_ifs with hlt
      · have hsucc := Nat.lt_succ_sqrt prod
        have hle : prod ≤ (r + 1) ^ 2 := by rw [sq]; nlinarith [hsucc]
        exact_mod_cast hle
      · have hle : prod ≤ r ^ 2 := by rw [sq]; exact Nat.le_of_not_lt hlt
        exact_mod_cast hle
    refine SwSci18.normPos_mem rHi (eHalf - 9) ?_
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by exact_mod_cast hrHi_nn) (zpow_nonneg h10_pos.le _), ?_⟩
    refine ha.2.trans ?_
    rw [hval_eq, mul_pow]
    have hsq10 : ((10 : ℝ) ^ (eHalf - 9)) ^ (2 : ℕ) = (10 : ℝ) ^ (2 * eHalf) / (SW18 : ℝ) := by
      rw [← zpow_natCast ((10 : ℝ) ^ (eHalf - 9)) 2, ← zpow_mul,
          show (eHalf - 9) * ((2 : ℕ) : ℤ) = 2 * eHalf - 18 by push_cast; lia, zpow_sub₀ h10_ne,
          show (10 : ℝ) ^ (18 : ℤ) = (SW18 : ℝ) by rw [SW18_real_eq_pow]; norm_num]
    rw [hsq10]
    calc (mEven : ℝ) * (10 : ℝ) ^ (2 * eHalf)
        = (prod : ℝ) * ((10 : ℝ) ^ (2 * eHalf) / (SW18 : ℝ)) := by
            rw [hprod_eq]; field_simp [SW18_real_pos.ne']
      _ ≤ (rHi : ℝ) ^ 2 * ((10 : ℝ) ^ (2 * eHalf) / (SW18 : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod_le (div_nonneg (zpow_nonneg h10_pos.le _) SW18_real_pos.le)

/-! ## Section 4: Elementary Calculus Inequalities -/

theorem log_one_add_le_self {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + t) ≤ t := by
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + t)
  linarith

theorem sub_half_sq_le_log_one_add {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun u => Real.log (1 + u) - (u - u ^ 2 / 2)
  have hderiv : ∀ u : ℝ, 0 ≤ u → HasDerivAt f (1 / (1 + u) - (1 - u)) u := by
    intro u hu
    have hu0 : 0 < 1 + u := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log hu0.ne'
    have hd2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - u) u := by
      have h := (hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)
      exact h.congr_deriv (by norm_num)
    exact hd1.sub hd2
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (le_of_lt (by simpa [interior_Ici] using hu))).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu_pos : 0 < u := by simpa [interior_Ici] using hu
        have hu0 : 0 < 1 + u := by linarith
        rw [(hderiv u hu_pos.le).deriv]
        have hge : 1 - u ≤ 1 / (1 + u) := by rw [le_div_iff₀ hu0]; nlinarith
        linarith)
  have h0le := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
  have hf0 : f 0 = 0 := by simp [f]
  dsimp [f] at hf0 h0le; linarith

/-- Alternating degree-6 Taylor upper bound `exp(-x) ≤ ∑_{k=0}^6 (-x)^k / k!` for all `x ≥ 0`. -/
theorem exp_neg_le_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 := by
  have hstep : ∀ (g g' : ℝ → ℝ),
      (∀ u, HasDerivAt g (g' u) u) → g 0 = 0 → (∀ u, 0 ≤ u → 0 ≤ g' u) →
      ∀ u, 0 ≤ u → 0 ≤ g u := by
    intro g g' hd h0 hnn u hu
    have hm : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun v _ => (hd v).continuousAt.continuousWithinAt)
        (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
        (fun v hv => by rw [(hd v).deriv]; exact hnn v (le_of_lt (by simpa [interior_Ici] using hv)))
    have := hm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hu hu
    linarith
  have hdExp : ∀ u : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := fun u => by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    simpa [Function.comp_def, mul_neg, mul_one] using h
  have h1 : ∀ u, 0 ≤ u → 0 ≤ Real.exp (-u) - (1 - u) := by
    refine hstep (fun u => Real.exp (-u) - (1 - u)) (fun u => 1 - Real.exp (-u)) (fun u => ?_) (by norm_num) (fun u hu => ?_)
    · exact ((hdExp u).sub ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))).congr_deriv (by ring)
    · linarith [Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)]
  have h2 : ∀ u, 0 ≤ u → 0 ≤ (1 - u + u ^ 2 / 2) - Real.exp (-u) := by
    refine hstep (fun u => (1 - u + u ^ 2 / 2) - Real.exp (-u)) (fun u => Real.exp (-u) - (1 - u)) (fun u => ?_) (by norm_num) h1
    exact ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add ((hasDerivAt_pow 2 u).div_const 2)).sub (hdExp u)).congr_deriv (by norm_num; ring)
  have h3 : ∀ u, 0 ≤ u → 0 ≤ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := by
    refine hstep (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) (fun u => (1 - u + u ^ 2 / 2) - Real.exp (-u)) (fun u => ?_) (by norm_num) h2
    exact ((hdExp u).sub ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by norm_num; ring)
  have h4 : ∀ u, 0 ≤ u → 0 ≤ (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24) - Real.exp (-u) := by
    refine hstep (fun u => (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24) - Real.exp (-u)) (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) (fun u => ?_) (by norm_num) h3
    exact ((((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 4 u).div_const 24)).sub (hdExp u)).congr_deriv (by norm_num; ring)
  have h5 : ∀ u, 0 ≤ u → 0 ≤ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120) := by
    refine hstep (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120)) (fun u => (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24) - Real.exp (-u)) (fun u => ?_) (by norm_num) h4
    exact ((hdExp u).sub ((((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 5 u).div_const 120))).congr_deriv (by norm_num; ring)
  have h6 : ∀ u, 0 ≤ u → 0 ≤ (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 720) - Real.exp (-u) := by
    refine hstep (fun u => (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 720) - Real.exp (-u))
      (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120))
      (fun u => ?_) (by norm_num) h5
    exact ((((((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 6 u).div_const 720)).sub (hdExp u)).congr_deriv (by norm_num; ring)
  linarith [h6 x hx]

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
