import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of Pure-Init Arithmetic, Exponential & Stopping-Tree Checkers (`OrdinaryCertArith.lean`)

Zero-`sorry`, zero-custom-axiom real soundness proofs for Sections 1–2 of `OrdinaryCertCheck.lean`:
1. `pow10Int_eq`, unconditional `SciHi18` outward arithmetic (`normPos_mem`, `ofNat_mem`,
   `ofS18_mem`, `mul_mem`, `mulNat_mem`, `divNatCeil_mem`, `add_mem`, `leSciHi_sound`),
   and `leS18SciHi_sound`.
2. Certified lower bound `expPosLo20_sound`, yielding `checkRatExpNegLeSci_sound`,
   `checkRatExpNegLeScale_sound`, `checkRatInvExpSubOneLeScale_sound`,
   `checkBetaZeroBound_sound`, `checkQPrimBase_sound`, `checkBetaZeroTabRange_sound`,
   and `checkGridQuadBinsRange_sound`.
3. `oddPrimes52` primality/strict-order/completeness (`≤ 241`) and `log_oddPrimes52_le`
   directly from `checkLogOddPrimes52_ok`.
4. Stopping-tree exact metadata soundness (`computeTreeStops18_sound`, `treeGap18_sound`,
   `computeTreeMoments18_sound`, `checkTreeMetaEntry_sound`, `checkTreeMetaTab_sound`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

/-! ## Section 1: `pow10Int`, Unconditional `SciHi18`, and `expPosLo20` Soundness -/

theorem S18_eq_pow : OrdS18 = (10 : ℤ) ^ 18 := by decide
theorem S18_pos : (0 : ℤ) < OrdS18 := by decide
theorem S18_real_pos : (0 : ℝ) < (OrdS18 : ℝ) := by exact_mod_cast S18_pos
theorem S18_real_eq_pow : (OrdS18 : ℝ) = (10 : ℝ) ^ (18 : ℕ) := by norm_num [OrdS18]
theorem S18_TO_10_eq : S18_TO_10 = (10 : ℤ) ^ 8 := by decide
theorem S18_TO_10_pos : (0 : ℤ) < S18_TO_10 := by decide
theorem S18_eq_SCALE_mul : OrdS18 = SCALE * S18_TO_10 := by decide
theorem S28_eq_pow : S28 = (10 : ℤ) ^ 28 := by decide
theorem S28_pos : (0 : ℤ) < S28 := by decide
theorem S28_real_pos : (0 : ℝ) < (S28 : ℝ) := by exact_mod_cast S28_pos
theorem S28_eq_SCALE_mul_S18 : S28 = SCALE * OrdS18 := by decide
theorem EXP_PREC_eq_pow : EXP_PREC = (10 : ℤ) ^ 22 := by decide
theorem EXP_PREC_pos : (0 : ℤ) < EXP_PREC := by decide
theorem POW10_21_eq : SciHi18.POW10_21 = (10 : ℤ) ^ 21 := by decide
theorem POW10_40_eq : SciHi18.POW10_40 = (10 : ℤ) ^ 40 := by decide
theorem POW10_60_eq : SciHi18.POW10_60 = (10 : ℤ) ^ 60 := by decide

private theorem pow10Int_go_eq : ∀ (fuel : ℕ) (base acc : ℤ) (e : ℕ),
    e < 2 ^ fuel → pow10Int.go fuel base acc e = acc * base ^ e
  | 0, base, acc, e, he => by
    have : e = 0 := by simp at he; lia
    subst this; simp [pow10Int.go]
  | f + 1, base, acc, e, he => by
    unfold pow10Int.go
    by_cases h0 : e = 0
    · subst h0; simp
    · have h0b : (e == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ f := by
        have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        lia
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [pow10Int_go_eq f (base * base) (acc * base) (e / 2) hhalf]
        have heq : e = 2 * (e / 2) + 1 := by lia
        conv_rhs => rw [heq]
        rw [pow_add, pow_one, pow_mul, mul_pow]
        ring
      · have hne : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [pow10Int_go_eq f (base * base) acc (e / 2) hhalf]
        have heq : e = 2 * (e / 2) := by lia
        conv_rhs => rw [heq]
        rw [pow_mul, sq]

theorem pow10Int_eq (n : ℕ) : pow10Int n = (10 : ℤ) ^ n := by
  unfold pow10Int
  have hlt : n < 2 ^ (n + 1) := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    lia
  rw [pow10Int_go_eq (n + 1) 10 1 n hlt, one_mul]

theorem pow10Int_real (n : ℕ) : (pow10Int n : ℝ) = (10 : ℝ) ^ n := by
  rw [pow10Int_eq]; push_cast; rfl

theorem pow10Int_pos (n : ℕ) : (0 : ℤ) < pow10Int n := by
  rw [pow10Int_eq]; positivity

namespace SciHi18

/-- Exact real value `mant * 10 ^ exp10` of a `SciHi18` upper bound. -/
noncomputable def val (a : SciHi18) : ℝ :=
  (a.mant : ℝ) * (10 : ℝ) ^ a.exp10

/-- `MemUpper x a` means `0 ≤ a.mant` and `x ≤ a.val`. -/
def MemUpper (x : ℝ) (a : SciHi18) : Prop :=
  0 ≤ a.mant ∧ x ≤ a.val

theorem val_nonneg {a : SciHi18} (hm : 0 ≤ a.mant) : 0 ≤ a.val :=
  mul_nonneg (by exact_mod_cast hm) (zpow_nonneg (by norm_num) _)

theorem zero_val : SciHi18.zero.val = 0 := by
  simp [SciHi18.zero, SciHi18.val]

theorem one_val : SciHi18.one.val = 1 := by
  simp only [SciHi18.one, SciHi18.val, S18_real_eq_pow]
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  exact mul_inv_cancel₀ (pow_ne_zero 18 h10)

theorem one_mem : MemUpper 1 SciHi18.one :=
  ⟨S18_pos.le, by rw [one_val]⟩

theorem zero_mem {x : ℝ} (hx : x ≤ 0) : MemUpper x SciHi18.zero :=
  ⟨le_rfl, by rw [zero_val]; exact hx⟩

private theorem upLoop_val (fuel : ℕ) (m e : ℤ) (hm : 0 ≤ m) :
    0 ≤ (upLoop fuel m e).mant ∧ (upLoop fuel m e).val = (m : ℝ) * (10 : ℝ) ^ e := by
  induction fuel generalizing m e with
  | zero => exact ⟨hm, rfl⟩
  | succ f ih =>
    unfold upLoop
    by_cases hlt : m < OrdS18
    · have hltb : bltInt m OrdS18 = true := by rw [bltInt_eq]; exact decide_eq_true hlt
      simp only [hltb, ↓reduceIte]
      have ⟨hm', hv'⟩ := ih (m * 10) (e - 1) (by lia)
      refine ⟨hm', ?_⟩
      rw [hv']
      have h10 : (10 : ℝ) ≠ 0 := by norm_num
      push_cast; rw [zpow_sub_one₀ h10]; field_simp [h10]
    · have hltb : bltInt m OrdS18 = false := by rw [bltInt_eq]; exact decide_eq_false hlt
      simp only [hltb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, rfl⟩

private theorem downLoop_mem (fuel : ℕ) (m e : ℤ) (hm : 0 ≤ m) :
    0 ≤ (downLoop fuel m e).mant ∧ (m : ℝ) * (10 : ℝ) ^ e ≤ (downLoop fuel m e).val := by
  induction fuel generalizing m e with
  | zero => exact ⟨hm, le_rfl⟩
  | succ f ih =>
    unfold downLoop
    by_cases hle : SCI18_HI ≤ m
    · have hleb : bleInt SCI18_HI m = true := by rw [bleInt_eq]; exact decide_eq_true hle
      simp only [hleb, ↓reduceIte]
      have hcm_nn : 0 ≤ ceilDiv m 10 := by
        have h1 := self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
        lia
      have ⟨hm', hv'⟩ := ih (ceilDiv m 10) (e + 1) hcm_nn
      refine ⟨hm', le_trans ?_ hv'⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hc : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
        exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc (m : ℝ) * (10 : ℝ) ^ e
          ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right hc (zpow_nonneg h10.le e)
        _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * 10) := by ring
    · have hleb : bleInt SCI18_HI m = false := by rw [bleInt_eq]; exact decide_eq_false hle
      simp only [hleb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

theorem normPos_mem {x : ℝ} (_hx0 : 0 ≤ x) (m e : ℤ) (hx : x ≤ (m : ℝ) * (10 : ℝ) ^ e) :
    MemUpper x (normPos m e) := by
  unfold normPos
  by_cases hm0 : m ≤ 0
  · have hm0b : bleInt m 0 = true := by rw [bleInt_eq]; exact decide_eq_true hm0
    simp only [hm0b, ↓reduceIte]
    have hmp : (m : ℝ) * (10 : ℝ) ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) (zpow_nonneg (by norm_num) e)
    exact zero_mem (hx.trans hmp)
  · have hm0b : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false hm0
    have hm_pos : 0 ≤ m := by lia
    simp only [hm0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : m < OrdS18
    · have hltb : bltInt m OrdS18 = true := by rw [bltInt_eq]; exact decide_eq_true hlt
      simp only [hltb, ↓reduceIte]
      obtain ⟨hm', hv'⟩ := upLoop_val 64 m e hm_pos
      exact ⟨hm', by rw [hv']; exact hx⟩
    · have hltb : bltInt m OrdS18 = false := by rw [bltInt_eq]; exact decide_eq_false hlt
      simp only [hltb, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : SCI18_HI ≤ m
      · have hgeb : bleInt SCI18_HI m = true := by rw [bleInt_eq]; exact decide_eq_true hge
        simp only [hgeb, ↓reduceIte]
        obtain ⟨hm', hv'⟩ := downLoop_mem 400 m e hm_pos
        exact ⟨hm', hx.trans hv'⟩
      · have hgeb : bleInt SCI18_HI m = false := by rw [bleInt_eq]; exact decide_eq_false hge
        simp only [hgeb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hm_pos, hx⟩

theorem ofNat_mem (n : ℕ) : MemUpper (n : ℝ) (ofNat n) := by
  unfold ofNat; exact normPos_mem (Nat.cast_nonneg n) n 0 (by simp)

theorem ofS18_mem {x : ℝ} (hx0 : 0 ≤ x) {v : ℤ} (hx : x ≤ (v : ℝ) / (OrdS18 : ℝ)) :
    MemUpper x (ofS18 v) := by
  unfold ofS18
  refine normPos_mem hx0 v (-18) ?_
  rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    ← S18_real_eq_pow]
  exact hx

theorem mul_mem {x y : ℝ} {a b : SciHi18} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : MemUpper x a) (hb : MemUpper y b) : MemUpper (x * y) (mul a b) := by
  unfold mul
  by_cases hzero : a.mant = 0 ∨ b.mant = 0
  · have hzb : (a.mant == 0 || b.mant == 0) = true := by
      rcases hzero with h | h <;> simp [h]
    simp only [hzb, ↓reduceIte]
    have hxy0 : x * y ≤ 0 := by
      rcases hzero with h | h
      · have hxEq : x = 0 := le_antisymm (by simpa [SciHi18.val, h] using ha.2) hx0
        simp [hxEq]
      · have hyEq : y = 0 := le_antisymm (by simpa [SciHi18.val, h] using hb.2) hy0
        simp [hyEq]
    exact zero_mem hxy0
  · push Not at hzero
    have hzb : (a.mant == 0 || b.mant == 0) = false := by
      simp [beq_false_of_ne hzero.1, beq_false_of_ne hzero.2]
    simp only [hzb, Bool.false_eq_true, ↓reduceIte]
    have h10 : (10 : ℝ) ≠ 0 := by norm_num
    have hxy_le : x * y ≤ ((a.mant * b.mant : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) := by
      calc x * y ≤ a.val * b.val := mul_le_mul ha.2 hb.2 hy0 (val_nonneg ha.1)
        _ = ((a.mant * b.mant : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) := by
            unfold val; push_cast; rw [zpow_add₀ h10]; ring
    by_cases hge : SCI18_HI ≤ a.mant * b.mant
    · have hgeb : bleInt SCI18_HI (a.mant * b.mant) = true := by rw [bleInt_eq]; exact decide_eq_true hge
      simp only [hgeb, ↓reduceIte]
      refine normPos_mem (mul_nonneg hx0 hy0) (ceilDiv (a.mant * b.mant) OrdS18) (a.exp10 + b.exp10 + 18) ?_
      have hcd : ((a.mant * b.mant : ℤ) : ℝ) ≤ (ceilDiv (a.mant * b.mant) OrdS18 : ℝ) * (OrdS18 : ℝ) := by
        exact_mod_cast self_le_ceilDiv_mul (a.mant * b.mant) S18_pos
      have hpow18 : (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) = (OrdS18 : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) := by
        rw [zpow_add₀ h10, show (18 : ℤ) = ((18 : ℕ) : ℤ) from rfl, zpow_natCast, ← S18_real_eq_pow]; ring
      rw [hpow18]
      calc x * y ≤ ((a.mant * b.mant : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) := hxy_le
        _ ≤ ((ceilDiv (a.mant * b.mant) OrdS18 : ℝ) * (OrdS18 : ℝ)) * (10 : ℝ) ^ (a.exp10 + b.exp10) :=
            mul_le_mul_of_nonneg_right hcd (zpow_nonneg (by norm_num) _)
        _ = (ceilDiv (a.mant * b.mant) OrdS18 : ℝ) * ((OrdS18 : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10)) := by ring
    · have hgeb : bleInt SCI18_HI (a.mant * b.mant) = false := by rw [bleInt_eq]; exact decide_eq_false hge
      simp only [hgeb, Bool.false_eq_true, ↓reduceIte]
      exact normPos_mem (mul_nonneg hx0 hy0) (a.mant * b.mant) (a.exp10 + b.exp10) hxy_le

theorem mulNat_mem (c : ℕ) {x : ℝ} {a : SciHi18} (hx0 : 0 ≤ x) (ha : MemUpper x a) :
    MemUpper ((c : ℝ) * x) (mulNat c a) := by
  unfold mulNat
  by_cases hzero : c = 0 ∨ a.mant = 0
  · have hzb : (c == 0 || a.mant == 0) = true := by
      rcases hzero with h | h <;> simp [h]
    simp only [hzb, ↓reduceIte]
    have hle : (c : ℝ) * x ≤ 0 := by
      rcases hzero with h | h
      · simp [h]
      · have hxEq : x = 0 := le_antisymm (by simpa [SciHi18.val, h] using ha.2) hx0
        simp [hxEq]
    exact zero_mem hle
  · push Not at hzero
    have hzb : (c == 0 || a.mant == 0) = false := by
      simp [beq_false_of_ne hzero.1, beq_false_of_ne hzero.2]
    simp only [hzb, Bool.false_eq_true, ↓reduceIte]
    refine normPos_mem (mul_nonneg (Nat.cast_nonneg c) hx0) ((c : ℤ) * a.mant) a.exp10 ?_
    have hle := mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg (α := ℝ) c)
    unfold val at hle; push_cast; linarith

theorem divNatCeil_mem {x : ℝ} {a : SciHi18} {d : ℕ} (hx0 : 0 ≤ x) (hd : 0 < d)
    (ha : MemUpper x a) : MemUpper (x / (d : ℝ)) (divNatCeil a d) := by
  unfold divNatCeil
  by_cases ha0 : a.mant = 0
  · simp only [ha0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    have hxEq : x = 0 := le_antisymm (by simpa [SciHi18.val, ha0] using ha.2) hx0
    exact zero_mem (by simp [hxEq])
  · have hzb : (a.mant == 0 || d == 0) = false := by
      simp [beq_false_of_ne ha0, beq_false_of_ne hd.ne']
    simp only [hzb, Bool.false_eq_true, ↓reduceIte]
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    refine normPos_mem (div_nonneg hx0 hdR.le) (ceilDiv a.mant d) a.exp10 ?_
    have hcd : (a.mant : ℝ) / (d : ℝ) ≤ (ceilDiv a.mant d : ℝ) := by
      rw [div_le_iff₀ hdR]; exact_mod_cast self_le_ceilDiv_mul a.mant (by exact_mod_cast hd : (0 : ℤ) < d)
    calc x / (d : ℝ) ≤ a.val / (d : ℝ) := div_le_div_of_nonneg_right ha.2 hdR.le
      _ = ((a.mant : ℝ) / (d : ℝ)) * (10 : ℝ) ^ a.exp10 := by unfold val; ring
      _ ≤ (ceilDiv a.mant d : ℝ) * (10 : ℝ) ^ a.exp10 :=
          mul_le_mul_of_nonneg_right hcd (zpow_nonneg (by norm_num) _)

private theorem addOrdered_mem {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    {am ae bm be : ℤ} (hbe : be ≤ ae)
    (hx : x ≤ (am : ℝ) * (10 : ℝ) ^ ae) (hy : y ≤ (bm : ℝ) * (10 : ℝ) ^ be) :
    MemUpper (x + y) (addOrdered am ae bm be) := by
  unfold addOrdered
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hpow_ae : (0 : ℝ) ≤ (10 : ℝ) ^ ae := zpow_nonneg h10.le ae
  by_cases hcond : 21 ≤ ae - be ∧ bm ≤ POW10_21
  · have hcb : (bleInt 21 (ae - be) && bleInt bm POW10_21) = true := by
      simp [bleInt_eq, hcond.1, hcond.2]
    simp only [hcb, ↓reduceIte]
    refine normPos_mem (add_nonneg hx0 hy0) (am + 1) ae ?_
    have hsub_le : (bm : ℝ) * (10 : ℝ) ^ be ≤ (1 : ℝ) * (10 : ℝ) ^ ae := by
      have h1 : (10 : ℝ) ^ be = (10 : ℝ) ^ ae * (10 : ℝ) ^ (be - ae) := by
        rw [← zpow_add₀ h10.ne']; congr 1; ring
      have h2 : (10 : ℝ) ^ (be - ae) ≤ (10 : ℝ) ^ (-21 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by lia)
      have hbmR : (bm : ℝ) ≤ (10 : ℝ) ^ (21 : ℤ) := by
        have := hcond.2; rw [POW10_21_eq] at this; exact_mod_cast this
      have hprod_le : (bm : ℝ) * (10 : ℝ) ^ (be - ae) ≤ 1 := by
        by_cases hbm_nn : 0 ≤ (bm : ℝ)
        · calc (bm : ℝ) * (10 : ℝ) ^ (be - ae)
              ≤ (10 : ℝ) ^ (21 : ℤ) * (10 : ℝ) ^ (-21 : ℤ) :=
                mul_le_mul hbmR h2 (zpow_nonneg h10.le _) (by positivity)
            _ = 1 := by rw [← zpow_add₀ h10.ne']; simp
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hbm_nn) (zpow_nonneg h10.le _)) zero_le_one
      calc (bm : ℝ) * (10 : ℝ) ^ be = ((bm : ℝ) * (10 : ℝ) ^ (be - ae)) * (10 : ℝ) ^ ae := by rw [h1]; ring
        _ ≤ 1 * (10 : ℝ) ^ ae := mul_le_mul_of_nonneg_right hprod_le hpow_ae
    push_cast; linarith
  · have hcb : (bleInt 21 (ae - be) && bleInt bm POW10_21) = false := by
      rw [Bool.and_eq_false_iff, bleInt_eq, bleInt_eq, decide_eq_false_iff_not, decide_eq_false_iff_not]
      tauto
    simp only [hcb, Bool.false_eq_true, ↓reduceIte]
    refine normPos_mem (add_nonneg hx0 hy0) (am + ceilDiv bm (pow10Int (ae - be).toNat)) ae ?_
    set sh : ℕ := (ae - be).toNat
    have hsh_eq : (sh : ℤ) = ae - be := Int.toNat_of_nonneg (by lia)
    have hp_pos : (0 : ℤ) < pow10Int sh := pow10Int_pos sh
    have hpR_pos : (0 : ℝ) < (pow10Int sh : ℝ) := by exact_mod_cast hp_pos
    have hcd : (bm : ℝ) / (pow10Int sh : ℝ) ≤ (ceilDiv bm (pow10Int sh) : ℝ) := by
      rw [div_le_iff₀ hpR_pos]; exact_mod_cast self_le_ceilDiv_mul bm hp_pos
    have hpow_rel : (10 : ℝ) ^ be = (10 : ℝ) ^ ae / (pow10Int sh : ℝ) := by
      rw [pow10Int_real, ← zpow_natCast, hsh_eq, ← zpow_sub₀ h10.ne']; congr 1; ring
    have hy_le : y ≤ (ceilDiv bm (pow10Int sh) : ℝ) * (10 : ℝ) ^ ae := by
      calc y ≤ (bm : ℝ) * ((10 : ℝ) ^ ae / (pow10Int sh : ℝ)) := by rw [← hpow_rel]; exact hy
        _ = ((bm : ℝ) / (pow10Int sh : ℝ)) * (10 : ℝ) ^ ae := by ring
        _ ≤ (ceilDiv bm (pow10Int sh) : ℝ) * (10 : ℝ) ^ ae := mul_le_mul_of_nonneg_right hcd hpow_ae
    push_cast; linarith

/-- Unconditional outward addition soundness on `SciHi18`! -/
theorem add_mem {x y : ℝ} {a b : SciHi18} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : MemUpper x a) (hb : MemUpper y b) :
    MemUpper (x + y) (add a b) := by
  unfold add
  by_cases ha0 : a.mant = 0
  · simp only [ha0, beq_self_eq_true, ↓reduceIte]
    have hxEq : x = 0 := le_antisymm (by simpa [SciHi18.val, ha0] using ha.2) hx0
    simpa [hxEq] using hb
  · simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : b.mant = 0
    · simp only [hb0, beq_self_eq_true, ↓reduceIte]
      have hyEq : y = 0 := le_antisymm (by simpa [SciHi18.val, hb0] using hb.2) hy0
      simpa [hyEq] using ha
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : b.exp10 ≤ a.exp10
      · have hleb : bleInt b.exp10 a.exp10 = true := by rw [bleInt_eq]; exact decide_eq_true hle
        simp only [hleb, ↓reduceIte]
        exact addOrdered_mem hx0 hy0 hle ha.2 hb.2
      · have hleb : bleInt b.exp10 a.exp10 = false := by rw [bleInt_eq]; exact decide_eq_false hle
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        rw [add_comm]
        exact addOrdered_mem hy0 hx0 (by lia) hb.2 ha.2

/-- Unconditional soundness of `SciHi18.leSciHi`! -/
theorem leSciHi_sound {a : SciHi18} {b : SciHi} (h : a.leSciHi b = true) (ha0 : 0 ≤ a.mant) :
    0 ≤ b.mant ∧ a.val ≤ b.val := by
  unfold leSciHi at h
  by_cases ha_le0 : a.mant ≤ 0
  · have hb_le : bleInt a.mant 0 = true := by rw [bleInt_eq]; exact decide_eq_true ha_le0
    simp only [hb_le, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
    have haEq : a.mant = 0 := by lia
    refine ⟨h, ?_⟩
    simp only [SciHi18.val, haEq, Int.cast_zero, zero_mul]
    exact mul_nonneg (by exact_mod_cast h) (zpow_nonneg (by norm_num) _)
  · have hb_le : bleInt a.mant 0 = false := by rw [bleInt_eq]; exact decide_eq_false ha_le0
    simp only [hb_le, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbm : b.mant ≤ 0
    · have hbm_b : bleInt b.mant 0 = true := by rw [bleInt_eq]; exact decide_eq_true hbm
      simp only [hbm_b, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · have hbm_b : bleInt b.mant 0 = false := by rw [bleInt_eq]; exact decide_eq_false hbm
      simp only [hbm_b, Bool.false_eq_true, ↓reduceIte] at h
      have hbm_pos : 1 ≤ b.mant := by lia
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      refine ⟨by lia, ?_⟩
      by_cases hexp : a.exp10 ≤ b.exp10
      · have hexpb : bleInt a.exp10 b.exp10 = true := by rw [bleInt_eq]; exact decide_eq_true hexp
        simp only [hexpb, ↓reduceIte] at h
        set sh : ℕ := (b.exp10 - a.exp10).toNat
        have hsh_eq : (sh : ℤ) = b.exp10 - a.exp10 := Int.toNat_of_nonneg (by lia)
        have hpow_rel : (10 : ℝ) ^ b.exp10 = (10 : ℝ) ^ a.exp10 * (10 : ℝ) ^ sh := by
          rw [← zpow_natCast, hsh_eq, ← zpow_add₀ h10.ne']; congr 1; ring
        unfold SciHi18.val SciHi.val
        rw [hpow_rel]
        by_cases h40 : sh > 40
        · simp only [h40, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
          have h1 : (a.mant : ℝ) ≤ (10 : ℝ) ^ (40 : ℕ) := by rw [POW10_40_eq] at h; exact_mod_cast h
          have h2 : (10 : ℝ) ^ (40 : ℕ) ≤ (10 : ℝ) ^ sh := pow_le_pow_right₀ (by norm_num) (by lia)
          have h3 : (1 : ℝ) ≤ (b.mant : ℝ) := by exact_mod_cast hbm_pos
          have ha_le_pow : (a.mant : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ sh := by nlinarith [pow_nonneg h10.le sh]
          calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
              ≤ ((b.mant : ℝ) * (10 : ℝ) ^ sh) * (10 : ℝ) ^ a.exp10 :=
                mul_le_mul_of_nonneg_right ha_le_pow (zpow_nonneg h10.le _)
            _ = (b.mant : ℝ) * ((10 : ℝ) ^ a.exp10 * (10 : ℝ) ^ sh) := by ring
        · simp only [h40, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
          have hR : (a.mant : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ sh := by
            have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
          calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
              ≤ ((b.mant : ℝ) * (10 : ℝ) ^ sh) * (10 : ℝ) ^ a.exp10 :=
                mul_le_mul_of_nonneg_right hR (zpow_nonneg h10.le _)
            _ = (b.mant : ℝ) * ((10 : ℝ) ^ a.exp10 * (10 : ℝ) ^ sh) := by ring
      · have hexpb : bleInt a.exp10 b.exp10 = false := by rw [bleInt_eq]; exact decide_eq_false hexp
        simp only [hexpb, Bool.false_eq_true, ↓reduceIte] at h
        set sh : ℕ := (a.exp10 - b.exp10).toNat
        have hsh_eq : (sh : ℤ) = a.exp10 - b.exp10 := Int.toNat_of_nonneg (by lia)
        by_cases h40 : sh > 40
        · simp [h40] at h
        · simp only [h40, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
          have hpow_rel : (10 : ℝ) ^ a.exp10 = (10 : ℝ) ^ b.exp10 * (10 : ℝ) ^ sh := by
            rw [← zpow_natCast, hsh_eq, ← zpow_add₀ h10.ne']; congr 1; ring
          have hR : (a.mant : ℝ) * (10 : ℝ) ^ sh ≤ (b.mant : ℝ) := by
            have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
          unfold SciHi18.val SciHi.val
          rw [hpow_rel]
          calc (a.mant : ℝ) * ((10 : ℝ) ^ b.exp10 * (10 : ℝ) ^ sh)
              = ((a.mant : ℝ) * (10 : ℝ) ^ sh) * (10 : ℝ) ^ b.exp10 := by ring
            _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ b.exp10 :=
                mul_le_mul_of_nonneg_right hR (zpow_nonneg h10.le _)

theorem memUpper_to_sciHi {x : ℝ} {a : SciHi18} {b : SciHi}
    (ha : MemUpper x a) (hle : a.leSciHi b = true) : SciHi.MemUpper x b := by
  obtain ⟨hb0, hval⟩ := leSciHi_sound hle ha.1
  exact ⟨hb0, ha.2.trans hval⟩

end SciHi18

/-- Unconditional soundness of `leS18SciHi`. -/
theorem leS18SciHi_sound {v : ℤ} {b : SciHi} (h : leS18SciHi v b = true) (hv0 : 0 ≤ v) :
    0 ≤ b.mant ∧ (v : ℝ) / (OrdS18 : ℝ) ≤ b.val := by
  unfold leS18SciHi at h
  by_cases hv : v ≤ 0
  · simp only [bleInt_eq, decide_eq_true hv, ↓reduceIte, decide_eq_true_eq] at h
    have hvEq : v = 0 := by lia
    refine ⟨h, ?_⟩
    simp only [hvEq, Int.cast_zero, zero_div]
    exact mul_nonneg (by exact_mod_cast h) (zpow_nonneg (by norm_num) _)
  · simp only [bleInt_eq, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbm : b.mant ≤ 0
    · simp only [decide_eq_true hbm, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · simp only [decide_eq_false hbm, Bool.false_eq_true, ↓reduceIte] at h
      have hbm_pos : 1 ≤ b.mant := by lia
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      refine ⟨by lia, ?_⟩
      set sh := b.exp10 + 18
      have hs18_inv : (v : ℝ) / (OrdS18 : ℝ) = (v : ℝ) * (10 : ℝ) ^ (-18 : ℤ) := by
        rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
          ← S18_real_eq_pow]
      rw [hs18_inv]; unfold SciHi.val
      by_cases hsh0 : 0 ≤ sh
      · simp only [decide_eq_true hsh0, ↓reduceIte] at h
        set shN : ℕ := sh.toNat
        have hshN : (shN : ℤ) = sh := Int.toNat_of_nonneg hsh0
        have hpow_rel : (10 : ℝ) ^ b.exp10 = (10 : ℝ) ^ (-18 : ℤ) * (10 : ℝ) ^ shN := by
          rw [← zpow_natCast, hshN, ← zpow_add₀ h10.ne']; congr 1; dsimp [sh]; ring
        rw [hpow_rel]
        by_cases h40 : 40 ≤ sh
        · simp only [decide_eq_true h40, ↓reduceIte, decide_eq_true_eq] at h
          have h1 : (v : ℝ) ≤ (10 : ℝ) ^ (40 : ℕ) := by rw [POW10_40_eq] at h; exact_mod_cast h
          have h2 : (10 : ℝ) ^ (40 : ℕ) ≤ (10 : ℝ) ^ shN := pow_le_pow_right₀ (by norm_num) (by lia)
          have h3 : (1 : ℝ) ≤ (b.mant : ℝ) := by exact_mod_cast hbm_pos
          have hv_le : (v : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ shN :=
            calc (v : ℝ) ≤ (10 : ℝ) ^ (40 : ℕ) := h1
              _ ≤ (10 : ℝ) ^ shN := h2
              _ = 1 * (10 : ℝ) ^ shN := (one_mul _).symm
              _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ shN := mul_le_mul_of_nonneg_right h3 (pow_nonneg h10.le shN)
          calc (v : ℝ) * (10 : ℝ) ^ (-18 : ℤ)
              ≤ ((b.mant : ℝ) * (10 : ℝ) ^ shN) * (10 : ℝ) ^ (-18 : ℤ) :=
                mul_le_mul_of_nonneg_right hv_le (zpow_nonneg h10.le _)
            _ = (b.mant : ℝ) * ((10 : ℝ) ^ (-18 : ℤ) * (10 : ℝ) ^ shN) := by ring
        · simp only [decide_eq_false h40, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
          have hR : (v : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ shN := by
            have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
          calc (v : ℝ) * (10 : ℝ) ^ (-18 : ℤ)
              ≤ ((b.mant : ℝ) * (10 : ℝ) ^ shN) * (10 : ℝ) ^ (-18 : ℤ) :=
                mul_le_mul_of_nonneg_right hR (zpow_nonneg h10.le _)
            _ = (b.mant : ℝ) * ((10 : ℝ) ^ (-18 : ℤ) * (10 : ℝ) ^ shN) := by ring
      · simp only [decide_eq_false hsh0, Bool.false_eq_true, ↓reduceIte] at h
        set negSh : ℕ := (-sh).toNat
        have hnegSh : (negSh : ℤ) = -sh := Int.toNat_of_nonneg (by lia)
        by_cases h40 : negSh > 40
        · simp only [h40, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
        · simp only [h40, ↓reduceIte, decide_eq_true_eq] at h
          have hpow_rel : (10 : ℝ) ^ (-18 : ℤ) = (10 : ℝ) ^ b.exp10 * (10 : ℝ) ^ negSh := by
            rw [← zpow_natCast, hnegSh, ← zpow_add₀ h10.ne']; congr 1; dsimp [sh]; ring
          have hR : (v : ℝ) * (10 : ℝ) ^ negSh ≤ (b.mant : ℝ) := by
            have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
          rw [hpow_rel]
          calc (v : ℝ) * ((10 : ℝ) ^ b.exp10 * (10 : ℝ) ^ negSh)
              = ((v : ℝ) * (10 : ℝ) ^ negSh) * (10 : ℝ) ^ b.exp10 := by ring
            _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ b.exp10 :=
                mul_le_mul_of_nonneg_right hR (zpow_nonneg h10.le _)

/-! ### Certified Exponential Lower Bound `expPosLo20_sound` -/

private theorem expTaylorLoLoop_le :
    ∀ (f num d j tNum tDen acc : ℕ), 0 < d → 0 < j → 0 < tDen →
      (tNum : ℝ) / (tDen : ℝ) = (EXP_PREC : ℝ) * ((num : ℝ) / (d : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ) →
      (acc : ℝ) ≤ (EXP_PREC : ℝ) * ∑ i ∈ Finset.range j, ((num : ℝ) / (d : ℝ)) ^ i / (i.factorial : ℝ) →
      (expTaylorLoLoop f num d j tNum tDen acc : ℝ) ≤
        (EXP_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), ((num : ℝ) / (d : ℝ)) ^ i / (i.factorial : ℝ)
  | 0, _, _, _, _, _, _, _, _, _, _, hacc => by simpa [expTaylorLoLoop] using hacc
  | f + 1, num, d, j, tNum, tDen, acc, hd, hj, htDen, hterm, hacc => by
    unfold expTaylorLoLoop
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have htDenR : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htDen
    have hnDen_pos : 0 < tDen * (d * j) := mul_pos htDen (mul_pos hd hj)
    have hnDenR : (0 : ℝ) < ((tDen * (d * j) : ℕ) : ℝ) := Nat.cast_pos.mpr hnDen_pos
    have hnext_term :
        ((tNum * num : ℕ) : ℝ) / ((tDen * (d * j) : ℕ) : ℝ) =
          (EXP_PREC : ℝ) * ((num : ℝ) / (d : ℝ)) ^ j / (j.factorial : ℝ) := by
      have hj_eq : j = (j - 1) + 1 := by lia
      have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        have hjR' : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hj_eq.symm
        conv_lhs => rw [hj_eq]
        rw [Nat.factorial_succ]; push_cast; rw [hjR']
      have hpow : ((num : ℝ) / (d : ℝ)) ^ j = ((num : ℝ) / (d : ℝ)) ^ (j - 1) * ((num : ℝ) / (d : ℝ)) := by
        conv_lhs => rw [hj_eq]; rw [pow_succ]
      rw [hpow, hfac]
      have hfrac : ((tNum * num : ℕ) : ℝ) / ((tDen * (d * j) : ℕ) : ℝ) =
          ((tNum : ℝ) / (tDen : ℝ)) * ((num : ℝ) / (d : ℝ)) / (j : ℝ) := by
        push_cast; field_simp [htDenR.ne', hdR.ne', hjR.ne']
      rw [hfrac, hterm]; ring
    have hdiv_le : ((tNum * num / (tDen * (d * j)) : ℕ) : ℝ) ≤
        (EXP_PREC : ℝ) * ((num : ℝ) / (d : ℝ)) ^ j / (j.factorial : ℝ) := by
      rw [← hnext_term, le_div_iff₀ hnDenR]
      exact_mod_cast Nat.div_mul_le_self (tNum * num) (tDen * (d * j))
    have hacc' : ((acc + tNum * num / (tDen * (d * j)) : ℕ) : ℝ) ≤
        (EXP_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), ((num : ℝ) / (d : ℝ)) ^ i / (i.factorial : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, ← mul_div_assoc]
      push_cast; linarith
    have ih := expTaylorLoLoop_le f num d (j + 1) (tNum * num) (tDen * (d * j))
      (acc + tNum * num / (tDen * (d * j))) hd (Nat.succ_pos j) hnDen_pos
      (by simpa using hnext_term) hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

private theorem expTaylorLoLoop_ge_acc :
    ∀ (f num d j tNum tDen acc : ℕ), acc ≤ expTaylorLoLoop f num d j tNum tDen acc
  | 0, _, _, _, _, _, _ => le_rfl
  | f + 1, num, d, j, _tNum, _tDen, acc =>
    le_trans (Nat.le_add_right acc _) (expTaylorLoLoop_ge_acc f num d (j + 1) _ _ _)

private theorem expDownFloorLoop_sound :
    ∀ (f : ℕ) (m e : ℤ), 0 < m →
      0 < (expDownFloorLoop f m e).1 ∧
      ((expDownFloorLoop f m e).1 : ℝ) * (10 : ℝ) ^ (expDownFloorLoop f m e).2 ≤
        (m : ℝ) * (10 : ℝ) ^ e
  | 0, m, e, hm => ⟨hm, le_rfl⟩
  | f + 1, m, e, hm => by
    unfold expDownFloorLoop
    by_cases hge : EXP_NORM_HI ≤ m
    · have hgeb : bleInt EXP_NORM_HI m = true := by rw [bleInt_eq]; exact decide_eq_true hge
      simp only [hgeb, ↓reduceIte]
      have hm10_pos : 0 < m / 10 := by
        have hhi : (10 : ℤ) ≤ EXP_NORM_HI := by decide
        lia
      obtain ⟨hpos', hle'⟩ := expDownFloorLoop_sound f (m / 10) (e + 1) hm10_pos
      refine ⟨hpos', le_trans hle' ?_⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hed : ((m / 10 : ℤ) : ℝ) * 10 ≤ (m : ℝ) := by
        exact_mod_cast ediv_mul_le_self m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc ((m / 10 : ℤ) : ℝ) * ((10 : ℝ) ^ e * 10)
          = (((m / 10 : ℤ) : ℝ) * 10) * (10 : ℝ) ^ e := by ring
        _ ≤ (m : ℝ) * (10 : ℝ) ^ e := mul_le_mul_of_nonneg_right hed (zpow_nonneg h10.le e)
    · have hgeb : bleInt EXP_NORM_HI m = false := by rw [bleInt_eq]; exact decide_eq_false hge
      simp only [hgeb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

private theorem expSquareLoLoop_sound :
    ∀ (k : ℕ) (m e : ℤ) (y : ℝ), EXP_PREC ≤ m → 0 ≤ y → (m : ℝ) * (10 : ℝ) ^ e ≤ y →
      0 < (expSquareLoLoop k m e).1 ∧
      ((expSquareLoLoop k m e).1 : ℝ) * (10 : ℝ) ^ (expSquareLoLoop k m e).2 ≤ y ^ (2 ^ k)
  | 0, m, e, y, hm, _, hle => by
    simp only [expSquareLoLoop, pow_zero, pow_one]
    exact ⟨lt_of_lt_of_le EXP_PREC_pos hm, hle⟩
  | k + 1, m, e, y, hm, hy, hle => by
    unfold expSquareLoLoop
    have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hm1_ge : EXP_PREC ≤ (m * m) / EXP_PREC := by
      have hsq : EXP_PREC * EXP_PREC ≤ m * m := by nlinarith [EXP_PREC_pos]
      exact (Int.le_ediv_iff_mul_le EXP_PREC_pos).mpr hsq
    have hm1_pos : 0 < (m * m) / EXP_PREC := lt_of_lt_of_le EXP_PREC_pos hm1_ge
    have hsq_le : (((m * m) / EXP_PREC : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e + 22) ≤ y ^ 2 := by
      have hed : (((m * m) / EXP_PREC : ℤ) : ℝ) * (EXP_PREC : ℝ) ≤ ((m * m : ℤ) : ℝ) := by
        exact_mod_cast ediv_mul_le_self (m * m) EXP_PREC_pos
      have hepR : (EXP_PREC : ℝ) = (10 : ℝ) ^ (22 : ℤ) := by rw [EXP_PREC_eq_pow]; norm_num
      have hpow2 : (10 : ℝ) ^ (2 * e + 22) = (10 : ℝ) ^ (22 : ℤ) * ((10 : ℝ) ^ e) ^ 2 := by
        rw [zpow_add₀ h10.ne', two_mul, zpow_add₀ h10.ne', sq]; ring
      have h1 : (((m * m) / EXP_PREC : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e + 22) ≤ ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by
        rw [hpow2, ← hepR]
        calc (((m * m) / EXP_PREC : ℤ) : ℝ) * ((EXP_PREC : ℝ) * ((10 : ℝ) ^ e) ^ 2)
            = ((((m * m) / EXP_PREC : ℤ) : ℝ) * (EXP_PREC : ℝ)) * ((10 : ℝ) ^ e) ^ 2 := by ring
          _ ≤ ((m * m : ℤ) : ℝ) * ((10 : ℝ) ^ e) ^ 2 :=
              mul_le_mul_of_nonneg_right hed (sq_nonneg _)
          _ = ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by push_cast; ring
      have h2 : ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 ≤ y ^ 2 := by
        have hmR : 0 ≤ (m : ℝ) * (10 : ℝ) ^ e :=
          mul_nonneg (by exact_mod_cast (lt_of_lt_of_le EXP_PREC_pos hm).le) (zpow_nonneg h10.le e)
        nlinarith
      exact h1.trans h2
    -- Note `expDownFloorLoop` preserves `EXP_PREC ≤ m2` since `EXP_NORM_HI / 10 = EXP_PREC`!
    have hdown_ge : ∀ (f : ℕ) (a b : ℤ), EXP_PREC ≤ a → EXP_PREC ≤ (expDownFloorLoop f a b).1 := by
      intro f
      induction f with
      | zero => intro a b ha; exact ha
      | succ f ih =>
        intro a b ha
        unfold expDownFloorLoop
        by_cases hge : EXP_NORM_HI ≤ a
        · simp only [bleInt_eq, decide_eq_true hge, ↓reduceIte]
          apply ih
          have heq : EXP_NORM_HI = EXP_PREC * 10 := by decide
          lia
        · simp only [bleInt_eq, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]; exact ha
    set m1 := (m * m) / EXP_PREC
    set e1 := 2 * e + 22
    obtain ⟨_, hdown_le⟩ := expDownFloorLoop_sound 40 m1 e1 hm1_pos
    have hm2_ge : EXP_PREC ≤ (expDownFloorLoop 40 m1 e1).1 := hdown_ge 40 m1 e1 hm1_ge
    obtain ⟨hpos', hle'⟩ := expSquareLoLoop_sound k (expDownFloorLoop 40 m1 e1).1
      (expDownFloorLoop 40 m1 e1).2 (y ^ 2) hm2_ge (sq_nonneg y) (hdown_le.trans hsq_le)
    refine ⟨hpos', ?_⟩
    rw [← pow_mul, ← pow_succ'] at hle'
    exact hle'

/-- **Certified Exponential Lower Bound (`expPosLo20_sound`)**:
    For every `num : ℕ` and `den > 0`, `(m, e) := expPosLo20 num den` satisfies
    `0 < m` and `(m : ℝ) * 10 ^ e ≤ Real.exp (num / den)`. -/
theorem expPosLo20_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    let r := expPosLo20 num den
    0 < r.1 ∧ (r.1 : ℝ) * (10 : ℝ) ^ r.2 ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold expPosLo20
  simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
  by_cases hnum : num = 0
  · subst hnum
    simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, Real.exp_zero]
    refine ⟨EXP_PREC_pos, ?_⟩
    have hep : (EXP_PREC : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by rw [EXP_PREC_eq_pow]; norm_num
    rw [hep, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
    set k := expHalvingsLoop 24 num den 1 0
    set d := den * (Nat.pow 2 k)
    have hd_pos : 0 < d := mul_pos hden (pow_pos two_pos k)
    set pNat : ℕ := EXP_PREC.toNat
    have hpNat_eq : (pNat : ℤ) = EXP_PREC := Int.toNat_of_nonneg EXP_PREC_pos.le
    have hpNat_R : (pNat : ℝ) = (EXP_PREC : ℝ) := by exact_mod_cast hpNat_eq
    set tSum : ℕ := expTaylorLoLoop 19 num d 1 pNat 1 pNat
    have htSum_ge : EXP_PREC ≤ (tSum : ℤ) := by
      have := expTaylorLoLoop_ge_acc 19 num d 1 pNat 1 pNat
      rw [← hpNat_eq]; exact_mod_cast this
    have htSum_le : (tSum : ℝ) ≤ (EXP_PREC : ℝ) * Real.exp ((num : ℝ) / (d : ℝ)) := by
      have h1 := expTaylorLoLoop_le 19 num d 1 pNat 1 pNat hd_pos one_pos one_pos
        (by simp [hpNat_R]) (by simp [hpNat_R])
      have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (num : ℝ) / (d : ℝ) by positivity) (1 + 19)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by exact_mod_cast EXP_PREC_pos.le))
    have htSum_scaled : ((tSum : ℤ) : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ Real.exp ((num : ℝ) / (d : ℝ)) := by
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hep : (EXP_PREC : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by rw [EXP_PREC_eq_pow]; norm_num
      have hinv : (10 : ℝ) ^ (-22 : ℤ) = ((EXP_PREC : ℝ))⁻¹ := by
        rw [hep, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      rw [Int.cast_natCast, hinv, ← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast EXP_PREC_pos)]
      linarith
    obtain ⟨hpos, hle⟩ := expSquareLoLoop_sound k (tSum : ℤ) (-22) (Real.exp ((num : ℝ) / (d : ℝ)))
      htSum_ge (Real.exp_pos _).le htSum_scaled
    refine ⟨hpos, le_trans hle ?_⟩
    rw [← Real.exp_nat_mul]
    apply le_of_eq; congr 1
    have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hden_ne : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    dsimp [d]; push_cast; field_simp [h2k_ne, hden_ne]

/-! ### Outward Comparison Corollaries (`checkRatExpNegLeSci`, `checkBetaZeroBound`, `checkQPrimBase`) -/

private lemma cross_pow10_decide_le {lhs rhs : ℤ} {sh : ℤ} (hrhs_pos : 0 < rhs)
    (h : (if decide (0 ≤ sh) = true then
            if decide (60 ≤ sh) = true then decide (lhs ≤ SciHi18.POW10_60)
            else decide (lhs ≤ rhs * pow10Int sh.toNat)
          else
            let negSh := (-sh).toNat
            if negSh > 60 then false
            else decide (lhs * pow10Int negSh ≤ rhs)) = true) :
    (lhs : ℝ) ≤ (rhs : ℝ) * (10 : ℝ) ^ sh := by
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hrhs1 : (1 : ℝ) ≤ (rhs : ℝ) := by exact_mod_cast (show 1 ≤ rhs by lia)
  by_cases hsh0 : 0 ≤ sh
  · simp only [decide_eq_true hsh0, ↓reduceIte] at h
    set shN : ℕ := sh.toNat
    have hshN : (shN : ℤ) = sh := Int.toNat_of_nonneg hsh0
    rw [← hshN, zpow_natCast]
    by_cases h60 : 60 ≤ sh
    · simp only [decide_eq_true h60, ↓reduceIte, decide_eq_true_eq] at h
      have h1 : (lhs : ℝ) ≤ (10 : ℝ) ^ (60 : ℕ) := by rw [POW10_60_eq] at h; exact_mod_cast h
      have h2 : (10 : ℝ) ^ (60 : ℕ) ≤ (10 : ℝ) ^ shN := pow_le_pow_right₀ (by norm_num) (by lia)
      calc (lhs : ℝ) ≤ (10 : ℝ) ^ (60 : ℕ) := h1
        _ ≤ (10 : ℝ) ^ shN := h2
        _ = 1 * (10 : ℝ) ^ shN := (one_mul _).symm
        _ ≤ (rhs : ℝ) * (10 : ℝ) ^ shN := mul_le_mul_of_nonneg_right hrhs1 (pow_nonneg h10.le shN)
    · simp only [decide_eq_false h60, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      have := (Int.cast_le (R := ℝ)).mpr h
      simpa [pow10Int_real] using this
  · simp only [decide_eq_false hsh0, Bool.false_eq_true, ↓reduceIte] at h
    set negSh : ℕ := (-sh).toNat
    have hnegSh : (negSh : ℤ) = -sh := Int.toNat_of_nonneg (by lia)
    by_cases h60 : negSh > 60
    · simp only [h60, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
    · simp only [h60, ↓reduceIte, decide_eq_true_eq] at h
      have hR : (lhs : ℝ) * (10 : ℝ) ^ negSh ≤ (rhs : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr h; simpa [pow10Int_real] using this
      have hpow_neg : (10 : ℝ) ^ sh = ((10 : ℝ) ^ negSh)⁻¹ := by
        rw [show sh = -(negSh : ℤ) by lia, zpow_neg, zpow_natCast]
      rw [hpow_neg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h10 negSh)]
      exact hR

private lemma cross_pow10_le {lhs rhs : ℤ} {sh : ℤ} (hrhs_pos : 0 < rhs)
    (h : (if bleInt 0 sh then
            if bleInt 60 sh then bleInt lhs SciHi18.POW10_60
            else bleInt lhs (rhs * pow10Int sh.toNat)
          else
            let negSh := (-sh).toNat
            if negSh > 60 then false
            else bleInt (lhs * pow10Int negSh) rhs) = true) :
    (lhs : ℝ) ≤ (rhs : ℝ) * (10 : ℝ) ^ sh := by
  simp only [bleInt_eq] at h
  exact cross_pow10_decide_le hrhs_pos h

theorem checkRatExpNegLeSci_sound {rNum rDen eNum eDen : ℕ} {target : SciHi}
    (h : checkRatExpNegLeSci rNum rDen eNum eDen target = true) :
    SciHi.MemUpper (((rNum : ℝ) / (rDen : ℝ)) * Real.exp (-((eNum : ℝ) / (eDen : ℝ)))) target := by
  unfold checkRatExpNegLeSci at h
  by_cases hr0 : rNum = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
    exact ⟨h, by simp; exact mul_nonneg (by exact_mod_cast h) (zpow_nonneg (by norm_num) _)⟩
  · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbad : rDen = 0 ∨ eDen = 0 ∨ target.mant ≤ 0
    · have hbb : (rDen == 0 || eDen == 0 || bleInt target.mant 0) = true := by
        rcases hbad with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [bleInt_eq, h3]
      simp only [hbb, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · push Not at hbad
      rcases hbad with ⟨hrDen_ne, heDen_ne, ht_pos⟩
      have hbb : (rDen == 0 || eDen == 0 || bleInt target.mant 0) = false := by
        simp [beq_false_of_ne hrDen_ne, beq_false_of_ne heDen_ne, bleInt_eq, decide_eq_false (by lia : ¬ target.mant ≤ 0)]
      simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
      have hrDen_pos : 0 < rDen := Nat.pos_of_ne_zero hrDen_ne
      have heDen_pos : 0 < eDen := Nat.pos_of_ne_zero heDen_ne
      have hexp_s := expPosLo20_sound eNum heDen_pos
      generalize expPosLo20 eNum eDen = me at hexp_s h
      rcases me with ⟨m, e⟩
      rcases hexp_s with ⟨hm_pos, hexp_le⟩
      have hm_nle : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false (by lia)
      simp only [hm_nle, Bool.false_eq_true, ↓reduceIte] at h
      have hrhs_pos : 0 < target.mant * (rDen : ℤ) * m :=
        mul_pos (mul_pos ht_pos (Int.natCast_pos.mpr hrDen_pos)) hm_pos
      have hcross := cross_pow10_le hrhs_pos h
      refine ⟨by lia, ?_⟩
      have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen_pos
      have hm_pow_pos : (0 : ℝ) < (m : ℝ) * (10 : ℝ) ^ e :=
        mul_pos (by exact_mod_cast hm_pos) (zpow_pos (by norm_num) e)
      have h10 : (10 : ℝ) ≠ 0 := by norm_num
      have hinv_exp : Real.exp (-((eNum : ℝ) / (eDen : ℝ))) ≤ ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ hm_pow_pos hexp_le
      have hstep : ((rNum : ℝ) / (rDen : ℝ)) * ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ ≤ target.val := by
        have hrewL : ((rNum : ℝ) / (rDen : ℝ)) * ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ =
            (rNum : ℝ) / ((rDen : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)) := by
          rw [← div_eq_mul_inv, div_div]
        rw [hrewL, div_le_iff₀ (mul_pos hrDenR hm_pow_pos)]
        unfold SciHi.val
        have hrew : (target.mant : ℝ) * (10 : ℝ) ^ target.exp10 * ((rDen : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)) =
            ((target.mant * (rDen : ℤ) * m : ℤ) : ℝ) * (10 : ℝ) ^ (target.exp10 + e) := by
          push_cast; rw [zpow_add₀ h10]; ring
        rw [hrew]; exact_mod_cast hcross
      exact (mul_le_mul_of_nonneg_left hinv_exp (div_nonneg (Nat.cast_nonneg _) hrDenR.le)).trans hstep

theorem checkRatExpNegLeScale_sound {rNum rDen eNum eDen : ℕ} {targetHi : ℤ}
    (h : checkRatExpNegLeScale rNum rDen eNum eDen targetHi = true) :
    0 ≤ targetHi ∧
    ((rNum : ℝ) / (rDen : ℝ)) * Real.exp (-((eNum : ℝ) / (eDen : ℝ))) ≤ (targetHi : ℝ) / (SCALE : ℝ) := by
  have hm := checkRatExpNegLeSci_sound h
  refine ⟨hm.1, ?_⟩
  have hval : (SciHi.mk targetHi (-10)).val = (targetHi : ℝ) / (SCALE : ℝ) := by
    unfold SciHi.val
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    congr 1; rw [SCALE_eq_pow]; norm_num
  rw [← hval]; exact hm.2

private lemma exp_sub_one_ge_dLo {m e : ℤ} {x : ℝ}
    (hexp : (m : ℝ) * (10 : ℝ) ^ e ≤ Real.exp x)
    (hdLo_pos : 0 < (if bleInt 0 e then m - 1 else
      let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE)) :
    let dLo : ℤ := if bleInt 0 e then m - 1 else
      let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE
    (dLo : ℝ) * (10 : ℝ) ^ e ≤ Real.exp x - 1 := by
  intro dLo
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  by_cases he0 : 0 ≤ e
  · have hdLo_eq : dLo = m - 1 := by simp [dLo, bleInt_eq, he0]
    rw [hdLo_eq]
    have hpow_ge : (1 : ℝ) ≤ (10 : ℝ) ^ e := one_le_zpow₀ (by norm_num) he0
    push_cast; linarith
  · have hdLo_eq : dLo = (let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE) := by
      simp [dLo, bleInt_eq, decide_eq_false he0]
    set negE : ℕ := (-e).toNat
    have hnegE : (negE : ℤ) = -e := Int.toNat_of_nonneg (by lia)
    by_cases h25 : negE > 25
    · exfalso
      have h0 : dLo = 0 := by simp [hdLo_eq, negE, h25]
      change 0 < dLo at hdLo_pos; lia
    · have hd : dLo = m - pow10Int negE := by simp [hdLo_eq, negE, h25]
      rw [hd]
      have hpow_mul : (pow10Int negE : ℝ) * (10 : ℝ) ^ e = 1 := by
        rw [pow10Int_real, ← zpow_natCast, hnegE, ← zpow_add₀ h10.ne']; simp
      push_cast; linarith

theorem checkRatInvExpSubOneLeScale_sound {rNum rDen eNum eDen : ℕ} {targetHi : ℤ}
    (h : checkRatInvExpSubOneLeScale rNum rDen eNum eDen targetHi = true) :
    0 ≤ targetHi ∧
    ((rNum : ℝ) / (rDen : ℝ)) * (1 / (Real.exp ((eNum : ℝ) / (eDen : ℝ)) - 1)) ≤
      (targetHi : ℝ) / (SCALE : ℝ) := by
  unfold checkRatInvExpSubOneLeScale at h
  by_cases hr0 : rNum = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at h
    exact ⟨h, by simp; exact div_nonneg (by exact_mod_cast h) SCALE_real_pos.le⟩
  · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbad : rDen = 0 ∨ eDen = 0 ∨ targetHi ≤ 0
    · have hbb : (rDen == 0 || eDen == 0 || bleInt targetHi 0) = true := by
        rcases hbad with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [bleInt_eq, h3]
      simp only [hbb, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · push Not at hbad
      rcases hbad with ⟨hrDen_ne, heDen_ne, ht_pos⟩
      have hbb : (rDen == 0 || eDen == 0 || bleInt targetHi 0) = false := by
        simp [beq_false_of_ne hrDen_ne, beq_false_of_ne heDen_ne, bleInt_eq,
          decide_eq_false (by lia : ¬ targetHi ≤ 0)]
      simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
      have hrDen_pos : 0 < rDen := Nat.pos_of_ne_zero hrDen_ne
      have heDen_pos : 0 < eDen := Nat.pos_of_ne_zero heDen_ne
      have hexp_s := expPosLo20_sound eNum heDen_pos
      generalize expPosLo20 eNum eDen = me at hexp_s h
      rcases me with ⟨m, e⟩
      rcases hexp_s with ⟨hm_pos, hexp_le⟩
      have hm_nle : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false (by lia)
      simp only [hm_nle, Bool.false_eq_true, ↓reduceIte] at h
      set dLo : ℤ := if bleInt 0 e then m - 1 else
        let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE
      by_cases hd0 : dLo ≤ 0
      · simp only [bleInt_eq, decide_eq_true hd0, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true
      · have hd_pos : 0 < dLo := not_le.mp hd0
        simp only [bleInt_eq, decide_eq_false hd0, Bool.false_eq_true, ↓reduceIte] at h
        have hrhs_pos : 0 < targetHi * (rDen : ℤ) * dLo :=
          mul_pos (mul_pos ht_pos (Int.natCast_pos.mpr hrDen_pos)) hd_pos
        have hcross := cross_pow10_decide_le hrhs_pos h
        have hsub_ge : (dLo : ℝ) * (10 : ℝ) ^ e ≤ Real.exp ((eNum : ℝ) / (eDen : ℝ)) - 1 :=
          exp_sub_one_ge_dLo hexp_le hd_pos
        have hdPow_pos : (0 : ℝ) < (dLo : ℝ) * (10 : ℝ) ^ e :=
          mul_pos (by exact_mod_cast hd_pos) (zpow_pos (by norm_num) e)
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen_pos
        refine ⟨by lia, ?_⟩
        have hinv : 1 / (Real.exp ((eNum : ℝ) / (eDen : ℝ)) - 1) ≤ 1 / ((dLo : ℝ) * (10 : ℝ) ^ e) :=
          one_div_le_one_div_of_le hdPow_pos hsub_ge
        have hstep : ((rNum : ℝ) / (rDen : ℝ)) * (1 / ((dLo : ℝ) * (10 : ℝ) ^ e)) ≤
            (targetHi : ℝ) / (SCALE : ℝ) := by
          rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hrDenR hdPow_pos) SCALE_real_pos]
          have hsc : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℤ) := by rw [SCALE_eq_pow]; norm_num
          have hcross' : (rNum : ℝ) * (10 : ℝ) ^ (10 : ℤ) ≤
              ((targetHi * (rDen : ℤ) * dLo : ℤ) : ℝ) * (10 : ℝ) ^ e := by
            have h1 : (10 : ℝ) ^ (e - 10) * (10 : ℝ) ^ (10 : ℤ) = (10 : ℝ) ^ e := by
              rw [← zpow_add₀ h10.ne']; congr 1; ring
            have hm := mul_le_mul_of_nonneg_right hcross (zpow_nonneg h10.le (10 : ℤ))
            push_cast at hm ⊢
            linarith [show ((targetHi : ℝ) * (rDen : ℝ) * (dLo : ℝ)) * (10 : ℝ) ^ (e - 10) * (10 : ℝ) ^ (10 : ℤ) =
              ((targetHi : ℝ) * (rDen : ℝ) * (dLo : ℝ)) * (10 : ℝ) ^ e by rw [mul_assoc, h1]]
          rw [hsc]; push_cast at hcross'; linarith
        exact (mul_le_mul_of_nonneg_left hinv (div_nonneg (Nat.cast_nonneg _) hrDenR.le)).trans hstep

theorem checkBetaZeroBound_sound {logNum logDen minNum minDen : ℕ} {valHi : ℤ}
    (h : checkBetaZeroBound logNum logDen minNum minDen valHi = true) :
    0 ≤ valHi ∧
    betaZeroBoundReal ((logNum : ℝ) / (logDen : ℝ)) ((minNum : ℝ) / (minDen : ℝ)) ≤
      (valHi : ℝ) / (SCALE : ℝ) := by
  unfold checkBetaZeroBound at h
  by_cases h0 : logDen = 0 ∨ minDen = 0
  · have hb : (logDen == 0 || minDen == 0) = true := by
      rcases h0 with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hb, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true
  · push Not at h0
    rcases h0 with ⟨hld_ne, hmd_ne⟩
    have hld_pos : 0 < logDen := Nat.pos_of_ne_zero hld_ne
    have hmd_pos : 0 < minDen := Nat.pos_of_ne_zero hmd_ne
    simp only [beq_false_of_ne hld_ne, beq_false_of_ne hmd_ne, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h35 : 3 * SCALE ≤ 5 * valHi
    · have h35b : bleInt (3 * SCALE) (5 * valHi) = true := by rw [bleInt_eq]; exact decide_eq_true h35
      simp only [h35b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      set diffNum : ℤ :=
        386 * (logDen : ℤ) * valHi - (100 * (logNum : ℤ) - 115 * (logDen : ℤ)) * SCALE
      by_cases hd0 : diffNum ≤ 0
      · have hdb : bleInt diffNum 0 = true := by rw [bleInt_eq]; exact decide_eq_true hd0
        simp only [hdb, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true
      · have hd_pos : 0 < diffNum := not_le.mp hd0
        have hdb : bleInt diffNum 0 = false := by rw [bleInt_eq]; exact decide_eq_false hd0
        simp only [hdb, Bool.false_eq_true, ↓reduceIte] at h
        have hexp_s := expPosLo20_sound minNum (mul_pos two_pos hmd_pos)
        generalize expPosLo20 minNum (2 * minDen) = me at hexp_s h
        rcases me with ⟨m, e⟩
        rcases hexp_s with ⟨hm_pos, hexp_le⟩
        have hm_nle : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false (not_le.mpr hm_pos)
        simp only [hm_nle, Bool.false_eq_true, ↓reduceIte] at h
        have hrhs_pos : 0 < 5 * diffNum * m := mul_pos (mul_pos (by norm_num) hd_pos) hm_pos
        have hcross := cross_pow10_le hrhs_pos h
        have hv_nn : 0 ≤ valHi := by
          have h0 : 0 ≤ 5 * valHi := le_trans (mul_nonneg (by decide) SCALE_pos.le) h35
          linarith
        refine ⟨hv_nn, ?_⟩
        unfold betaZeroBoundReal
        apply max_le
        · rw [div_le_div_iff₀ (by norm_num) SCALE_real_pos]
          have : ((3 * SCALE : ℤ) : ℝ) ≤ ((5 * valHi : ℤ) : ℝ) := Int.cast_le.mpr h35
          push_cast at this; linarith
        · have hldR : (0 : ℝ) < (logDen : ℝ) := Nat.cast_pos.mpr hld_pos
          have hmdR : (0 : ℝ) < (minDen : ℝ) := Nat.cast_pos.mpr hmd_pos
          have hmPow_pos : (0 : ℝ) < (m : ℝ) * (10 : ℝ) ^ e :=
            mul_pos (by exact_mod_cast hm_pos) (zpow_pos (by norm_num) e)
          have hexp_eq : (minNum : ℝ) / ((2 * minDen : ℕ) : ℝ) = ((minNum : ℝ) / (minDen : ℝ)) / 2 := by
            push_cast; field_simp [hmdR.ne']
          rw [hexp_eq] at hexp_le
          have hinv_exp : Real.exp (-((minNum : ℝ) / (minDen : ℝ)) / 2) ≤ ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ := by
            rw [show -((minNum : ℝ) / (minDen : ℝ)) / 2 = -(((minNum : ℝ) / (minDen : ℝ)) / 2) by ring,
              Real.exp_neg]
            exact inv_anti₀ hmPow_pos hexp_le
          have hdiff_eq : (diffNum : ℝ) / (386 * (logDen : ℝ) * (SCALE : ℝ)) =
              (valHi : ℝ) / (SCALE : ℝ) - ((50 / 193 : ℝ) * ((logNum : ℝ) / (logDen : ℝ)) - 115 / 386) := by
            dsimp [diffNum]; push_cast; field_simp [hldR.ne', SCALE_real_pos.ne']; ring
          have h35_le : (3 / 5 : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e)⁻¹ ≤
              (diffNum : ℝ) / (386 * (logDen : ℝ) * (SCALE : ℝ)) := by
            rw [← div_eq_mul_inv, div_div,
              div_le_div_iff₀ (mul_pos (by norm_num) hmPow_pos) (mul_pos (mul_pos (by norm_num) hldR) SCALE_real_pos)]
            have hcrossR : (1158 : ℝ) * (logDen : ℝ) * (SCALE : ℝ) ≤
                5 * (diffNum : ℝ) * ((m : ℝ) * (10 : ℝ) ^ e) := by
              push_cast at hcross; linarith
            linarith
          linarith
    · simp only [bleInt_eq, decide_eq_false h35, Bool.not_false, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true

theorem checkQPrimBase_sound {pPower j stepInv : ℕ} {valHi : ℤ}
    (hpPow : pPower = 1 ∨ pPower = 2)
    (h : checkQPrimBase pPower j stepInv valHi = true) :
    0 ≤ valHi ∧ 0 < stepInv ∧ 2 ≤ j ∧
    qPrimBaseReal pPower (binLo stepInv j) (binHi stepInv j) ≤ (valHi : ℝ) / (SCALE : ℝ) := by
  unfold checkQPrimBase at h
  by_cases hbad : stepInv = 0 ∨ j < 2 ∨ valHi < 0
  · have hbb : (stepInv == 0 || decide (j < 2) || bltInt valHi 0) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [bltInt_eq, h3]
    simp only [hbb, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨hsi_ne, hj2, hv_nn⟩
    have hsi_pos : 0 < stepInv := Nat.pos_of_ne_zero hsi_ne
    have hbb : (stepInv == 0 || decide (j < 2) || bltInt valHi 0) = false := by
      simp [beq_false_of_ne hsi_ne, show ¬ j < 2 by lia, bltInt_eq, decide_eq_false (by lia : ¬ valHi < 0)]
    simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
    set diffNum : ℤ :=
      3088 * (stepInv : ℤ) * valHi - (800 * ((pPower : ℤ) * (j : ℤ)) - 193 * (stepInv : ℤ)) * SCALE
    by_cases hd0 : diffNum ≤ 0
    · have hdb : bleInt diffNum 0 = true := by rw [bleInt_eq]; exact decide_eq_true hd0
      simp only [hdb, ↓reduceIte] at h
      exact absurd h Bool.false_ne_true
    · have hd_pos : 0 < diffNum := not_le.mp hd0
      have hdb : bleInt diffNum 0 = false := by rw [bleInt_eq]; exact decide_eq_false hd0
      simp only [hdb, Bool.false_eq_true, ↓reduceIte] at h
      have hexp_s := expPosLo20_sound (j - 1) hsi_pos
      generalize expPosLo20 (j - 1) stepInv = me at hexp_s h
      rcases me with ⟨m, e⟩
      rcases hexp_s with ⟨hm_pos, hexp_le⟩
      have hm_nle : bleInt m 0 = false := by rw [bleInt_eq]; exact decide_eq_false (not_le.mpr hm_pos)
      simp only [hm_nle, Bool.false_eq_true, ↓reduceIte] at h
      set dLo : ℤ := if bleInt 0 e then m - 1 else
        let negE := (-e).toNat; if negE > 25 then 0 else m - pow10Int negE
      by_cases hdLo0 : dLo ≤ 0
      · have hdLb : bleInt dLo 0 = true := by rw [bleInt_eq]; exact decide_eq_true hdLo0
        simp only [hdLb, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true
      · have hdLo_pos : 0 < dLo := not_le.mp hdLo0
        have hdLb : bleInt dLo 0 = false := by rw [bleInt_eq]; exact decide_eq_false hdLo0
        simp only [hdLb, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨hv_nn, hsi_pos, hj2, ?_⟩
        unfold qPrimBaseReal
        apply max_le (div_nonneg (by exact_mod_cast hv_nn) SCALE_real_pos.le)
        have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi_pos
        have hlo_eq : binLo stepInv j = ((j - 1 : ℕ) : ℝ) / (stepInv : ℝ) := rfl
        have hhi_eq : binHi stepInv j = (j : ℝ) / (stepInv : ℝ) := rfl
        rw [hlo_eq, hhi_eq]
        have hsub_ge : (dLo : ℝ) * (10 : ℝ) ^ e ≤ Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) - 1 :=
          exp_sub_one_ge_dLo hexp_le hdLo_pos
        have hmPow_pos : (0 : ℝ) < (m : ℝ) * (10 : ℝ) ^ e :=
          mul_pos (by exact_mod_cast hm_pos) (zpow_pos (by norm_num) e)
        have hdPow_pos : (0 : ℝ) < (dLo : ℝ) * (10 : ℝ) ^ e :=
          mul_pos (by exact_mod_cast hdLo_pos) (zpow_pos (by norm_num) e)
        have hdiff_eq : (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) =
            (valHi : ℝ) / (SCALE : ℝ) -
              ((50 / 193 : ℝ) * ((pPower : ℝ) * ((j : ℝ) / (stepInv : ℝ))) - 1 / 16) := by
          dsimp [diffNum]; push_cast; field_simp [hsiR.ne', SCALE_real_pos.ne']; ring
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        set t : ℝ := ((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)
        have h1me_pos : 0 < 1 - Real.exp (-t) := by
          have h1lt : 1 < Real.exp t := by linarith
          have hlt1 : Real.exp (-t) < 1 := by rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ h1lt
          linarith
        rcases hpPow with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte] at h
          have hrhs_pos : 0 < 5 * diffNum * dLo := mul_pos (mul_pos (by norm_num) hd_pos) hdLo_pos
          have hcross := cross_pow10_le hrhs_pos h
          have hfrac_eq : Real.exp (-((1 : ℕ) : ℝ) * t) / (1 - Real.exp (-t)) = 1 / (Real.exp t - 1) := by
            have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
            have hsub_ne : Real.exp t - 1 ≠ 0 := by linarith
            simp only [Nat.cast_one, neg_mul, one_mul, Real.exp_neg]
            field_simp [hne, hsub_ne]
          have hpole_le : (3 / 5 : ℝ) * (Real.exp (-((1 : ℕ) : ℝ) * t) / (1 - Real.exp (-t))) ≤
              (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) := by
            rw [hfrac_eq]
            have h1 := one_div_le_one_div_of_le hdPow_pos hsub_ge
            have h2 : (3 / 5 : ℝ) * (1 / ((dLo : ℝ) * (10 : ℝ) ^ e)) ≤
                (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) := by
              rw [div_mul_div_comm, mul_one,
                div_le_div_iff₀ (mul_pos (by norm_num) hdPow_pos) (mul_pos (mul_pos (by norm_num) hsiR) SCALE_real_pos)]
              have hcrossR : (9264 : ℝ) * (stepInv : ℝ) * (SCALE : ℝ) ≤
                  5 * (diffNum : ℝ) * ((dLo : ℝ) * (10 : ℝ) ^ e) := by
                push_cast at hcross; linarith
              linarith
            exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
          have : -(((1 : ℕ) : ℝ) * t) = -((1 : ℕ) : ℝ) * t := by ring
          rw [this, mul_div_assoc]; linarith
        · simp only [beq_iff_eq, OfNat.ofNat_ne_one, ↓reduceIte] at h
          have hrhs_pos : 0 < 5 * diffNum * m * dLo :=
            mul_pos (mul_pos (mul_pos (by norm_num) hd_pos) hm_pos) hdLo_pos
          have hcross := cross_pow10_le hrhs_pos h
          have hfrac_eq : Real.exp (-((2 : ℕ) : ℝ) * t) / (1 - Real.exp (-t)) =
              1 / (Real.exp t * (Real.exp t - 1)) := by
            have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
            have hsub_ne : Real.exp t - 1 ≠ 0 := by linarith
            have hexp2 : Real.exp (-((2 : ℕ) : ℝ) * t) = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by
              rw [show -((2 : ℕ) : ℝ) * t = (-t) + (-t) by push_cast; ring, Real.exp_add, Real.exp_neg]
            rw [hexp2, Real.exp_neg]
            field_simp [hne, hsub_ne]
          have hprod_ge : ((m : ℝ) * (10 : ℝ) ^ e) * ((dLo : ℝ) * (10 : ℝ) ^ e) ≤
              Real.exp t * (Real.exp t - 1) :=
            mul_le_mul hexp_le hsub_ge hdPow_pos.le (Real.exp_pos t).le
          have hpole_le : (3 / 5 : ℝ) * (Real.exp (-((2 : ℕ) : ℝ) * t) / (1 - Real.exp (-t))) ≤
              (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) := by
            rw [hfrac_eq]
            have h1 := one_div_le_one_div_of_le (mul_pos hmPow_pos hdPow_pos) hprod_ge
            have h2 : (3 / 5 : ℝ) * (1 / (((m : ℝ) * (10 : ℝ) ^ e) * ((dLo : ℝ) * (10 : ℝ) ^ e))) ≤
                (diffNum : ℝ) / (3088 * (stepInv : ℝ) * (SCALE : ℝ)) := by
              rw [div_mul_div_comm, mul_one,
                div_le_div_iff₀ (mul_pos (by norm_num) (mul_pos hmPow_pos hdPow_pos))
                  (mul_pos (mul_pos (by norm_num) hsiR) SCALE_real_pos)]
              have hpow2 : (10 : ℝ) ^ (2 * e) = (10 : ℝ) ^ e * (10 : ℝ) ^ e := by
                rw [two_mul, zpow_add₀ h10.ne']
              have hcrossR : (9264 : ℝ) * (stepInv : ℝ) * (SCALE : ℝ) ≤
                  5 * (diffNum : ℝ) * (m : ℝ) * (dLo : ℝ) * ((10 : ℝ) ^ e * (10 : ℝ) ^ e) := by
                rw [← hpow2]; push_cast at hcross; linarith
              linarith
            exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
          have : -(((2 : ℕ) : ℝ) * t) = -((2 : ℕ) : ℝ) * t := by ring
          rw [this, mul_div_assoc]; linarith

theorem checkBetaZeroTabRange_sound {grid : SharedPrimeGrid} {maxK : ℕ}
    (h : checkBetaZeroTabRange grid maxK = true) :
    ∀ k ≤ maxK, 0 ≤ grid.betaZeroTab.get k ∧
      betaZeroBoundReal ((k : ℝ) / (grid.stepInv : ℝ)) ((k : ℝ) / (grid.stepInv : ℝ)) ≤
        (grid.betaZeroTab.get k : ℝ) / (SCALE : ℝ) := by
  have hgo : ∀ (rem start : ℕ), checkBetaZeroTabRange.go grid rem start = true →
      ∀ k, start ≤ k → k < start + rem →
        0 ≤ grid.betaZeroTab.get k ∧
        betaZeroBoundReal ((k : ℝ) / (grid.stepInv : ℝ)) ((k : ℝ) / (grid.stepInv : ℝ)) ≤
          (grid.betaZeroTab.get k : ℝ) / (SCALE : ℝ) := by
    intro rem
    induction rem with
    | zero => intro start _ k h1 h2; lia
    | succ r ih =>
      intro start hstep k h1 h2
      unfold checkBetaZeroTabRange.go at hstep
      simp only [Bool.and_eq_true] at hstep
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact checkBetaZeroBound_sound hstep.1
      · exact ih (start + 1) hstep.2 k (by lia) (by lia)
  intro k hk
  exact hgo (maxK + 1) 0 h k (Nat.zero_le k) (by lia)

theorem checkGridQuadBinsRange_sound {grid : SharedPrimeGrid} {maxJ : ℕ}
    (h : checkGridQuadBinsRange grid maxJ = true) :
    ∀ j, 1 ≤ j → j ≤ maxJ →
      ∃ box : PrimeBinData, grid.bins.get j = some box ∧ PrimeBinQuadValid grid.stepInv j box := by
  have hgo : ∀ (rem start : ℕ), checkGridQuadBinsRange.go grid rem start = true →
      ∀ j, start ≤ j → j < start + rem →
        ∃ box : PrimeBinData, grid.bins.get j = some box ∧ PrimeBinQuadValid grid.stepInv j box := by
    intro rem
    induction rem with
    | zero => intro start _ j h1 h2; lia
    | succ r ih =>
      intro start hstep j h1 h2
      unfold checkGridQuadBinsRange.go at hstep
      simp only [Bool.and_eq_true] at hstep
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · cases hget : grid.bins.get start with
        | none => simp [hget] at hstep
        | some box =>
          simp only [hget, Bool.and_eq_true] at hstep
          refine ⟨box, rfl, ?_⟩
          have hm1 := (checkBetaZeroBound_sound hstep.1.1.1).2
          have hm2 := (checkBetaZeroBound_sound hstep.1.1.2).2
          refine ⟨hm1, ?_, ?_, ?_⟩
          · have h1 : ((2 * start : ℕ) : ℝ) / (grid.stepInv : ℝ) = 2 * binHi grid.stepInv start := by
              unfold binHi; push_cast; ring
            have h2 : ((2 * (start - 1) : ℕ) : ℝ) / (grid.stepInv : ℝ) = 2 * binLo grid.stepInv start := by
              unfold binLo; push_cast; ring
            rwa [h1, h2] at hm2
          · intro hj2
            have hp1 : checkQPrimBase 1 start grid.stepInv box.qPrim1NoExtraHi = true := by
              have := hstep.1.2; simp [hj2] at this; exact this.1
            exact (checkQPrimBase_sound (Or.inl rfl) hp1).2.2.2
          · intro hj2
            have hp2 : checkQPrimBase 2 start grid.stepInv box.qPrim2NoExtraHi = true := by
              have := hstep.1.2; simp [hj2] at this; exact this.2
            exact (checkQPrimBase_sound (Or.inr rfl) hp2).2.2.2
      · exact ih (start + 1) hstep.2 j (by lia) (by lia)
  intro j hj1 hj2
  exact hgo maxJ 1 h j hj1 (by lia)

/-! ### `oddPrimes52` Primality, Strict Order, Completeness (`≤ 241`), and Certified `log` Bounds -/

private def isSmallPrime241 (p : ℕ) : Bool :=
  Nat.ble 2 p && (List.range 16).all fun d => Nat.blt d 2 || Nat.blt p (d * d) || (p % d != 0)

private lemma isSmallPrime241_iff {p : ℕ} (hp241 : p ≤ 241) :
    isSmallPrime241 p = true ↔ p.Prime := by
  unfold isSmallPrime241
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Nat.ble_eq, Nat.blt_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hp2, hdiv⟩
    rw [Nat.prime_def_lt']
    refine ⟨hp2, fun d hd2 hdp hd => ?_⟩
    rcases hd with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      rcases eq_or_ne k 0 with rfl | hne
      · simp at hk; lia
      · exact Nat.pos_of_ne_zero hne
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by lia
      subst hk1; simp at hk; lia
    set m := min d k
    have hm2 : 2 ≤ m := le_min hd2 hk2
    have hm_sq : m * m ≤ p := by
      have h1 : m ≤ d := min_le_left d k
      have h2 : m ≤ k := min_le_right d k
      calc m * m ≤ d * k := Nat.mul_le_mul h1 h2
        _ = p := hk.symm
    have hm16 : m < 16 := by nlinarith
    have hm_dvd : m ∣ p := by
      rcases min_cases d k with ⟨heq, _⟩ | ⟨heq, _⟩
      · dsimp only [m]; rw [heq]; exact ⟨k, hk⟩
      · dsimp only [m]; rw [heq]; exact ⟨d, by rw [mul_comm]; exact hk⟩
    have hmod0 : p % m = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
    rcases hdiv m hm16 with (hlt2 | hsq) | hne0
    · lia
    · lia
    · exact hne0 hmod0
  · intro hpr
    refine ⟨hpr.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl (Or.inl hd2)
    · by_cases hsq : p < d * d
      · exact Or.inl (Or.inr hsq)
      · right
        intro hmod0
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod0
        rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hEq
        · lia
        · subst hEq; nlinarith

theorem oddPrimes52_length : oddPrimes52.length = 52 := by decide +kernel

theorem oddPrimes52_prime_and_ge3 : ∀ p ∈ oddPrimes52, p.Prime ∧ 3 ≤ p := by
  have hchk : oddPrimes52.all (fun p => Nat.ble p 241 && isSmallPrime241 p && Nat.ble 3 p) = true := by decide +kernel
  intro p hp
  have h1 := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  exact ⟨(isSmallPrime241_iff h1.1.1).mp h1.1.2, h1.2⟩

theorem oddPrimes52_pairwise_lt : oddPrimes52.Pairwise (· < ·) := by
  decide +kernel

theorem oddPrimes52_nodup : oddPrimes52.Nodup :=
  oddPrimes52_pairwise_lt.imp (fun h => ne_of_lt h)

theorem oddPrimes52_complete_le_241 :
    ∀ p ≤ 241, p.Prime → 3 ≤ p → p ∈ oddPrimes52 := by
  have hchk : (List.range 242).all
      (fun p => !(isSmallPrime241 p && Nat.ble 3 p) || oddPrimes52.contains p) = true := by decide +kernel
  intro p hp hpr hp3
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (by lia))
  have hsp : isSmallPrime241 p = true := (isSmallPrime241_iff hp).mpr hpr
  have h3 : Nat.ble 3 p = true := Nat.ble_eq.mpr hp3
  simp only [hsp, h3, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_eq_mem,
    decide_eq_true_eq] at h1
  exact h1

theorem oddPrimes52_getD_prime_ge3 {i : ℕ} (hi : i < 52) :
    (oddPrimes52.getD i 3).Prime ∧ 3 ≤ oddPrimes52.getD i 3 := by
  have hmem : oddPrimes52.getD i 3 ∈ oddPrimes52 := by
    have hlt : i < oddPrimes52.length := by rw [oddPrimes52_length]; exact hi
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  exact oddPrimes52_prime_and_ge3 _ hmem

theorem oddPrimes52_getD_strictMono {i j : ℕ} (hi : i < j) (hj : j < 52) :
    oddPrimes52.getD i 3 < oddPrimes52.getD j 3 := by
  have hi' : i < oddPrimes52.length := by rw [oddPrimes52_length]; lia
  have hj' : j < oddPrimes52.length := by rw [oddPrimes52_length]; exact hj
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
  exact List.pairwise_iff_getElem.mp oddPrimes52_pairwise_lt i j hi' hj' hi

theorem oddPrimes52_getD_inj {i j : ℕ} (hi : i < 52) (hj : j < 52) (hne : i ≠ j) :
    oddPrimes52.getD i 3 ≠ oddPrimes52.getD j 3 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (oddPrimes52_getD_strictMono hlt hj)
  · exact ne_of_gt (oddPrimes52_getD_strictMono hgt hi)

private theorem checkLogOddPrimes52Aux_sound :
    ∀ (ps : List ℕ) (his : List ℤ),
      checkLogOddPrimes52Aux ps his = true →
      ps.length = his.length ∧
      ∀ i, i < ps.length →
        0 < his.getD i 0 ∧
        (ps.getD i 3 : ℝ) ≤ Real.exp ((his.getD i 0 : ℝ) / (OrdS18 : ℝ))
  | [], [], _ => ⟨rfl, fun i hi => by simp at hi⟩
  | p :: ps, hi :: his, h => by
    unfold checkLogOddPrimes52Aux at h
    by_cases hhi0 : hi ≤ 0
    · simp [bleInt_eq, hhi0] at h
    · have hhi_pos : 0 < hi := by lia
      simp only [bleInt_eq, decide_eq_false hhi0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨hlen, hrec⟩ := checkLogOddPrimes52Aux_sound ps his h.2
      refine ⟨by simp [hlen], ?_⟩
      intro i hi_lt
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        refine ⟨hhi_pos, ?_⟩
        have hs18_pos : 0 < OrdS18.toNat := by decide
        have hs18_eq : (OrdS18.toNat : ℤ) = OrdS18 := by decide
        have hhi_eq : (hi.toNat : ℤ) = hi := Int.toNat_of_nonneg hhi_pos.le
        have hexp_s := expPosLo20_sound hi.toNat hs18_pos
        generalize expPosLo20 hi.toNat OrdS18.toNat = me at hexp_s h
        rcases me with ⟨m, e⟩
        rcases hexp_s with ⟨hm_pos, hexp_le⟩
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        have hle_m : (p : ℝ) ≤ (m : ℝ) * (10 : ℝ) ^ e := by
          have hok := h.1
          by_cases he0 : 0 ≤ e
          · simp only [decide_eq_true he0, ↓reduceIte, decide_eq_true_eq] at hok
            have heN : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he0
            have hR : (p : ℝ) ≤ (m : ℝ) * (10 : ℝ) ^ e.toNat := by
              have := (Int.cast_le (R := ℝ)).mpr hok; simpa [pow10Int_real] using this
            rwa [← zpow_natCast, heN] at hR
          · simp only [decide_eq_false he0, Bool.false_eq_true, ↓reduceIte] at hok
            set negE := (-e).toNat
            have hnegE : (negE : ℤ) = -e := Int.toNat_of_nonneg (by lia)
            by_cases h30 : negE > 30
            · simp [h30] at hok
            · simp only [h30, ↓reduceIte, decide_eq_true_eq] at hok
              have hR : (p : ℝ) * (10 : ℝ) ^ negE ≤ (m : ℝ) := by
                have := (Int.cast_le (R := ℝ)).mpr hok; simpa [pow10Int_real] using this
              have hpow_neg : (10 : ℝ) ^ e = ((10 : ℝ) ^ negE)⁻¹ := by
                rw [show e = -(negE : ℤ) by lia, zpow_neg, zpow_natCast]
              rw [hpow_neg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h10 negE)]
              exact hR
        have hcast : ((hi.toNat : ℝ) / (OrdS18.toNat : ℝ)) = (hi : ℝ) / (OrdS18 : ℝ) := by
          rw [show (hi.toNat : ℝ) = (hi : ℝ) by exact_mod_cast hhi_eq,
              show (OrdS18.toNat : ℝ) = (OrdS18 : ℝ) by exact_mod_cast hs18_eq]
        rw [← hcast]
        exact hle_m.trans hexp_le
      | succ k =>
        simp only [List.getD_cons_succ]
        exact hrec k (Nat.lt_of_succ_lt_succ hi_lt)
  | [], _ :: _, h => by simp [checkLogOddPrimes52Aux] at h
  | _ :: _, [], h => by simp [checkLogOddPrimes52Aux] at h

/-- Certified `10^18`-precision upper bound on `Real.log (oddPrimes52[i])` for all `i < 52`,
    proved directly from `checkLogOddPrimes52_ok` (`by decide +kernel`). -/
theorem log_oddPrimes52_le {i : ℕ} (hi : i < 52) :
    0 < logOddPrimes52Hi18.getD i 0 ∧
    Real.log (oddPrimes52.getD i 3 : ℝ) ≤ (logOddPrimes52Hi18.getD i 0 : ℝ) / (OrdS18 : ℝ) := by
  have ⟨_, hbd⟩ := checkLogOddPrimes52Aux_sound oddPrimes52 logOddPrimes52Hi18 checkLogOddPrimes52_ok
  have hi' : i < oddPrimes52.length := by rw [oddPrimes52_length]; exact hi
  obtain ⟨hpos, hexp⟩ := hbd i hi'
  have hp_pos : (0 : ℝ) < (oddPrimes52.getD i 3 : ℝ) :=
    Nat.cast_pos.mpr (oddPrimes52_getD_prime_ge3 hi).1.pos
  exact ⟨hpos, (Real.log_le_iff_le_exp hp_pos).mpr hexp⟩

/-! ## Section 2: Stopping-Tree Exact Metadata Soundness (`treeGap18` & `computeTreeMoments18`) -/

/-- Exact suffix-product soundness of `computeTreeStops18`:
    for every `j < m ≤ 52`, the `j`-th entry of `computeTreeStops18 m` is nonnegative and
    upper-bounds `OrdS18 * g(j) / ∏_{k ∈ Ico j m} (1 - g(k))` where `g(k) = 1 / (p_k - 1)`. -/
theorem computeTreeStops18_sound {m : ℕ} (hm : m ≤ 52) :
    (computeTreeStops18 m).length = m ∧
    ∀ j < m,
      let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
      0 ≤ (computeTreeStops18 m).getD j 0 ∧
      g j / (∏ k ∈ Finset.Ico j m, (1 - g k)) ≤
        ((computeTreeStops18 m).getD j 0 : ℝ) / (OrdS18 : ℝ) := by
  let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
  have hgo : ∀ (r : ℕ) (sufNum sufDen : ℕ) (acc : List ℤ),
      r ≤ m →
      0 < sufNum → 0 < sufDen →
      (sufNum : ℝ) / (sufDen : ℝ) = ∏ k ∈ Finset.Ico r m, (1 - g k) →
      acc.length = m - r →
      (∀ t < m - r, 0 ≤ acc.getD t 0 ∧
        g (r + t) / (∏ k ∈ Finset.Ico (r + t) m, (1 - g k)) ≤ (acc.getD t 0 : ℝ) / (OrdS18 : ℝ)) →
      let res := computeTreeStops18.go (oddPrimes52.take r).reverse sufNum sufDen acc
      res.length = m ∧
      ∀ j < m, 0 ≤ res.getD j 0 ∧
        g j / (∏ k ∈ Finset.Ico j m, (1 - g k)) ≤ (res.getD j 0 : ℝ) / (OrdS18 : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro sufNum sufDen acc _ _ _ _ hlen hacc
      simp only [List.take_zero, List.reverse_nil, computeTreeStops18.go, Nat.sub_zero] at hlen hacc ⊢
      refine ⟨hlen, fun j hj => ?_⟩
      simpa using hacc j hj
    | succ r' ih =>
      intro sufNum sufDen acc hr hsn hsd hprod hlen hacc
      have hr'_lt52 : r' < 52 := by lia
      have hr'_ltL : r' < oddPrimes52.length := by rw [oddPrimes52_length]; exact hr'_lt52
      have htake : (oddPrimes52.take (r' + 1)).reverse =
          oddPrimes52.getD r' 3 :: (oddPrimes52.take r').reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hr'_ltL, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.getD_eq_getElem _ _ hr'_ltL]
      rw [htake]
      unfold computeTreeStops18.go
      set p := oddPrimes52.getD r' 3
      have hp3 : 3 ≤ p := (oddPrimes52_getD_prime_ge3 hr'_lt52).2
      have hpR3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      set nNum := sufNum * (p - 2)
      set nDen := sufDen * (p - 1)
      have hnNum_pos : 0 < nNum := mul_pos hsn (by lia)
      have hnDen_pos : 0 < nDen := mul_pos hsd (by lia)
      have hprod' : (nNum : ℝ) / (nDen : ℝ) = ∏ k ∈ Finset.Ico r' m, (1 - g k) := by
        have hIco : Finset.Ico r' m = insert r' (Finset.Ico (r' + 1) m) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
        have hr'_not : r' ∉ Finset.Ico (r' + 1) m := by simp
        rw [hIco, Finset.prod_insert hr'_not, ← hprod]
        have h1mg : 1 - g r' = ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
          have hp1 : 1 ≤ p := by lia
          have hp2 : 2 ≤ p := by lia
          change 1 - 1 / ((p : ℝ) - 1) = ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)
          rw [Nat.cast_sub hp2, Nat.cast_sub hp1]; push_cast
          field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [h1mg]; dsimp [nNum, nDen]; push_cast; ring
      set stopHi : ℤ := ceilDiv (OrdS18 * (nDen : ℤ)) ((((p - 1) * nNum : ℕ) : ℤ))
      have hden_pos : (0 : ℤ) < (((p - 1) * nNum : ℕ) : ℤ) := by
        exact_mod_cast mul_pos (by lia : 0 < p - 1) hnNum_pos
      have hstop_nn : 0 ≤ stopHi := by
        have h1 := self_le_ceilDiv_mul (OrdS18 * (nDen : ℤ)) hden_pos
        have hnum_nn : (0 : ℤ) ≤ OrdS18 * (nDen : ℤ) := mul_nonneg S18_pos.le (Int.natCast_nonneg nDen)
        nlinarith
      have hstop_bd : g r' / (∏ k ∈ Finset.Ico r' m, (1 - g k)) ≤ (stopHi : ℝ) / (OrdS18 : ℝ) := by
        rw [← hprod']
        have hdenR : (0 : ℝ) < (((p - 1) * nNum : ℕ) : ℝ) := by exact_mod_cast hden_pos
        have hcd : (OrdS18 : ℝ) * (nDen : ℝ) ≤ (stopHi : ℝ) * (((p - 1) * nNum : ℕ) : ℝ) := by
          have := self_le_ceilDiv_mul (OrdS18 * (nDen : ℤ)) hden_pos
          exact_mod_cast this
        have h1 : g r' / ((nNum : ℝ) / (nDen : ℝ)) = (nDen : ℝ) / (((p - 1) * nNum : ℕ) : ℝ) := by
          have hp1 : 1 ≤ p := by lia
          have hmulR : (((p - 1) * nNum : ℕ) : ℝ) = ((p : ℝ) - 1) * (nNum : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
          change (1 / ((p : ℝ) - 1)) / ((nNum : ℝ) / (nDen : ℝ)) = (nDen : ℝ) / (((p - 1) * nNum : ℕ) : ℝ)
          rw [hmulR]
          have hsnR : (nNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnNum_pos.ne'
          have hsdR : (nDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnDen_pos.ne'
          have hp1R : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hsnR, hsdR, hp1R]
        rw [h1, div_le_div_iff₀ hdenR S18_real_pos]
        linarith
      apply ih nNum nDen (stopHi :: acc) (by lia) hnNum_pos hnDen_pos hprod'
        (by simp [hlen]; lia)
      intro t ht
      cases t with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        exact ⟨hstop_nn, hstop_bd⟩
      | succ t' =>
        simp only [List.getD_cons_succ]
        have hidx : r' + (t' + 1) = (r' + 1) + t' := by lia
        rw [hidx]
        exact hacc t' (by lia)
  unfold computeTreeStops18
  exact hgo m 1 1 [] le_rfl one_pos one_pos (by simp) (by simp) (fun t ht => by simp at ht)

private theorem sumRejStops_sound (accIdxs : List ℕ) (limitIdx phi : ℕ) (hphi : 0 < phi)
    (stops : List ℤ) (m : ℕ) (hlim : limitIdx ≤ m) (hm : m ≤ 52)
    (hstops_len : stops.length = m)
    (hstops_bd : ∀ j < m,
      let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
      0 ≤ stops.getD j 0 ∧ g j / (∏ k ∈ Finset.Ico j m, (1 - g k)) ≤ (stops.getD j 0 : ℝ) / (OrdS18 : ℝ)) :
    let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
    0 ≤ sumRejStops accIdxs limitIdx phi 0 stops 0 ∧
    OddStoppingTree.localRejectedGap g m limitIdx accIdxs / (phi : ℝ) ≤
      (sumRejStops accIdxs limitIdx phi 0 stops 0 : ℝ) / (OrdS18 : ℝ) := by
  let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
  have hphiR : (0 : ℝ) < (phi : ℝ) := Nat.cast_pos.mpr hphi
  have hphiZ : (0 : ℤ) < (phi : ℤ) := Int.natCast_pos.mpr hphi
  have haux : ∀ (ss : List ℤ) (j : ℕ) (acc : ℤ),
      j + ss.length = m →
      (∀ t < ss.length, ss.getD t 0 = stops.getD (j + t) 0) →
      0 ≤ acc →
      0 ≤ sumRejStops accIdxs limitIdx phi j ss acc ∧
      ((acc : ℝ) / (OrdS18 : ℝ)) +
        (∑ i ∈ Finset.Ico j limitIdx,
          if !(accIdxs.contains i) then (g i / (∏ k ∈ Finset.Ico i m, (1 - g k))) / (phi : ℝ) else 0) ≤
        (sumRejStops accIdxs limitIdx phi j ss acc : ℝ) / (OrdS18 : ℝ) := by
    intro ss
    induction ss with
    | nil =>
      intro j acc hj _ hacc0
      simp only [List.length_nil, Nat.add_zero] at hj
      subst hj
      unfold sumRejStops
      have hemp : Finset.Ico j limitIdx = ∅ := Finset.Ico_eq_empty (by lia)
      rw [hemp, Finset.sum_empty, add_zero]
      exact ⟨hacc0, le_rfl⟩
    | cons s rest ih =>
      intro j acc hj hget hacc0
      unfold sumRejStops
      by_cases hjge : j ≥ limitIdx
      · simp only [hjge, ↓reduceIte]
        have hemp : Finset.Ico j limitIdx = ∅ := Finset.Ico_eq_empty (by lia)
        rw [hemp, Finset.sum_empty, add_zero]
        exact ⟨hacc0, le_rfl⟩
      · simp only [hjge, ↓reduceIte]
        have hjlt : j < m := by simp only [List.length_cons] at hj; lia
        have hs_eq : s = stops.getD j 0 := by simpa using hget 0 (Nat.succ_pos _)
        obtain ⟨hs_nn, hs_bd⟩ := hstops_bd j hjlt
        rw [← hs_eq] at hs_nn hs_bd
        have hIco : Finset.Ico j limitIdx = insert j (Finset.Ico (j + 1) limitIdx) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
        have hj_not : j ∉ Finset.Ico (j + 1) limitIdx := by simp
        rw [hIco, Finset.sum_insert hj_not]
        set acc' : ℤ := if accIdxs.contains j then acc else acc + ceilDiv s (phi : ℤ)
        have hcd_nn : 0 ≤ ceilDiv s (phi : ℤ) := by
          have h1 := self_le_ceilDiv_mul s hphiZ; nlinarith
        have hacc'_nn : 0 ≤ acc' := by dsimp [acc']; split_ifs <;> lia
        have ⟨hnn', hrec'⟩ := ih (j + 1) acc' (by simp only [List.length_cons] at hj; lia)
          (fun t ht => by
            have h1 := hget (t + 1) (Nat.succ_lt_succ ht)
            simp only [List.getD_cons_succ] at h1
            have hidx : j + (t + 1) = j + 1 + t := by lia
            rwa [hidx] at h1)
          hacc'_nn
        refine ⟨hnn', le_trans ?_ hrec'⟩
        have hstep : ((acc : ℝ) / (OrdS18 : ℝ)) +
            (if !(accIdxs.contains j) then (g j / (∏ k ∈ Finset.Ico j m, (1 - g k))) / (phi : ℝ) else 0) ≤
            (acc' : ℝ) / (OrdS18 : ℝ) := by
          dsimp [acc']
          cases accIdxs.contains j
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            have hcdR : (s : ℝ) / (phi : ℝ) ≤ (ceilDiv s (phi : ℤ) : ℝ) := by
              rw [div_le_iff₀ hphiR]; exact_mod_cast self_le_ceilDiv_mul s hphiZ
            have hdiv_le : (g j / (∏ k ∈ Finset.Ico j m, (1 - g k))) / (phi : ℝ) ≤
                (ceilDiv s (phi : ℤ) : ℝ) / (OrdS18 : ℝ) := by
              calc (g j / (∏ k ∈ Finset.Ico j m, (1 - g k))) / (phi : ℝ)
                  ≤ ((s : ℝ) / (OrdS18 : ℝ)) / (phi : ℝ) := div_le_div_of_nonneg_right hs_bd hphiR.le
                _ = ((s : ℝ) / (phi : ℝ)) / (OrdS18 : ℝ) := by ring
                _ ≤ (ceilDiv s (phi : ℤ) : ℝ) / (OrdS18 : ℝ) :=
                    div_le_div_of_nonneg_right hcdR S18_real_pos.le
            push_cast; rw [add_div]; linarith
          · simp
        linarith
  obtain ⟨hnn, hle⟩ := haux stops 0 0 (by simp [hstops_len]) (fun t _ => by simp) le_rfl
  refine ⟨hnn, ?_⟩
  unfold OddStoppingTree.localRejectedGap
  rw [Finset.sum_div]
  have hIco0 : Finset.Ico 0 limitIdx = Finset.range limitIdx := by ext i; simp
  rw [hIco0] at hle
  have hrew : (∑ i ∈ Finset.range limitIdx,
      (if !(accIdxs.contains i) then g i / (∏ k ∈ Finset.Ico i m, (1 - g k)) else 0) / (phi : ℝ)) =
      ∑ i ∈ Finset.range limitIdx,
        if !(accIdxs.contains i) then (g i / (∏ k ∈ Finset.Ico i m, (1 - g k))) / (phi : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hrew]
  simpa using hle

/-- **Stopping-Tree Gap Soundness (`treeGap18_sound`)**:
    for any `WellFormed m T` with `m ≤ 52`, `treeGap18 (computeTreeStops18 m) m 1 T / 10^18`
    upper-bounds `OddStoppingTree.normalizedTreeGap (i ↦ 1 / (p_i - 1)) m m T`! -/
theorem treeGap18_sound {m : ℕ} (hm : m ≤ 52) (T : OddStoppingTree)
    (hwf : OddStoppingTree.WellFormed m T) :
    let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
    0 ≤ treeGap18 (computeTreeStops18 m) m 1 T ∧
    OddStoppingTree.normalizedTreeGap g m m T ≤
      (treeGap18 (computeTreeStops18 m) m 1 T : ℝ) / (OrdS18 : ℝ) := by
  let g : ℕ → ℝ := fun k => 1 / ((oddPrimes52.getD k 3 : ℝ) - 1)
  set stops := computeTreeStops18 m
  obtain ⟨hstops_len, hstops_bd⟩ := computeTreeStops18_sound hm
  have recAll :
      ∀ (T : OddStoppingTree) (limitIdx phi : ℕ), limitIdx ≤ m → 0 < phi →
        OddStoppingTree.checkWellFormed limitIdx T = true →
        0 ≤ treeGap18 stops limitIdx phi T ∧
        OddStoppingTree.normalizedTreeGap g m limitIdx T / (phi : ℝ) ≤
          (treeGap18 stops limitIdx phi T : ℝ) / (OrdS18 : ℝ) := by
    intro T
    refine OddStoppingTree.rec (motive_1 := fun T =>
        ∀ limitIdx phi : ℕ, limitIdx ≤ m → 0 < phi →
          OddStoppingTree.checkWellFormed limitIdx T = true →
          0 ≤ treeGap18 stops limitIdx phi T ∧
          OddStoppingTree.normalizedTreeGap g m limitIdx T / (phi : ℝ) ≤
            (treeGap18 stops limitIdx phi T : ℝ) / (OrdS18 : ℝ))
      (motive_2 := fun acc =>
        ∀ limitIdx phi : ℕ, limitIdx ≤ m → 0 < phi →
          OddStoppingTree.checkAccepted limitIdx acc = true →
          0 ≤ treeGapAcc18 stops phi acc ∧
          OddStoppingTree.gapAccepted g m acc / (phi : ℝ) ≤
            (treeGapAcc18 stops phi acc : ℝ) / (OrdS18 : ℝ))
      (motive_3 := fun pair =>
        ∀ limitIdx phi : ℕ, limitIdx ≤ m → 0 < phi →
          pair.1 < limitIdx → pair.2.length = pair.1 →
          OddStoppingTree.checkSubs 0 pair.2 = true →
          0 ≤ treeGapSubs18 stops (phi * (oddPrimes52.getD pair.1 3 - 1)) 0 pair.2 ∧
          (g pair.1 * OddStoppingTree.gapSubs g m 0 pair.2) / (phi : ℝ) ≤
            (treeGapSubs18 stops (phi * (oddPrimes52.getD pair.1 3 - 1)) 0 pair.2 : ℝ) / (OrdS18 : ℝ))
      (motive_4 := fun subs =>
        ∀ k phi : ℕ, k + subs.length ≤ m → 0 < phi →
          OddStoppingTree.checkSubs k subs = true →
          0 ≤ treeGapSubs18 stops phi k subs ∧
          OddStoppingTree.gapSubs g m k subs / (phi : ℝ) ≤
            (treeGapSubs18 stops phi k subs : ℝ) / (OrdS18 : ℝ))
      ?_ ?_ ?_ ?_ ?_ ?_ T
    · -- evenNode accepted
      intro acc ih limitIdx phi hlim hphi hchk
      simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hchk
      unfold treeGap18 OddStoppingTree.normalizedTreeGap
      obtain ⟨hloc_nn, hloc_bd⟩ := sumRejStops_sound (acc.map Prod.fst) limitIdx phi hphi stops m
        hlim hm hstops_len hstops_bd
      obtain ⟨hacc_nn, hacc_bd⟩ := ih limitIdx phi hlim hphi hchk.2
      refine ⟨add_nonneg hloc_nn hacc_nn, ?_⟩
      rw [add_div, Int.cast_add, add_div]; linarith
    · -- acc = []
      intro limitIdx phi _ _ _
      simp [treeGapAcc18, OddStoppingTree.gapAccepted]
    · -- acc = hd :: tl
      intro hd tl ih_hd ih_tl limitIdx phi hlim hphi hchk
      rcases hd with ⟨j, subs⟩
      simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hchk
      unfold treeGapAcc18 OddStoppingTree.gapAccepted
      obtain ⟨h1_nn, h1_bd⟩ := ih_hd limitIdx phi hlim hphi hchk.1.1.1 hchk.1.1.2 hchk.1.2
      obtain ⟨h2_nn, h2_bd⟩ := ih_tl limitIdx phi hlim hphi hchk.2
      refine ⟨add_nonneg h1_nn h2_nn, ?_⟩
      rw [add_div, Int.cast_add, add_div]; linarith
    · -- pair = (j, subs)
      intro j subs ih_subs limitIdx phi hlim hphi hj hlen hchk
      have hj52 : j < 52 := by lia
      have hpj3 : 3 ≤ oddPrimes52.getD j 3 := (oddPrimes52_getD_prime_ge3 hj52).2
      have hphi1_pos : 0 < phi * (oddPrimes52.getD j 3 - 1) := mul_pos hphi (by lia)
      obtain ⟨hnn, hbd⟩ := ih_subs 0 (phi * (oddPrimes52.getD j 3 - 1)) (by lia) hphi1_pos hchk
      refine ⟨hnn, ?_⟩
      have hrew : (g j * OddStoppingTree.gapSubs g m 0 subs) / (phi : ℝ) =
          OddStoppingTree.gapSubs g m 0 subs / ((phi * (oddPrimes52.getD j 3 - 1) : ℕ) : ℝ) := by
        have hp1 : 1 ≤ oddPrimes52.getD j 3 := by lia
        have hpne : (oddPrimes52.getD j 3 : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (oddPrimes52.getD j 3 : ℝ) := by exact_mod_cast hpj3
          linarith
        have hphne : (phi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hphi.ne'
        dsimp [g]; rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
        field_simp [hpne, hphne]
      rw [hrew]; exact hbd
    · -- subs = []
      intro k phi _ _ _
      simp [treeGapSubs18, OddStoppingTree.gapSubs]
    · -- subs = sub :: rest
      intro sub rest ih_sub ih_rest k phi hkm hphi hchk
      simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hchk
      have hk52 : k < 52 := by simp only [List.length_cons] at hkm; lia
      have hpk3 : 3 ≤ oddPrimes52.getD k 3 := (oddPrimes52_getD_prime_ge3 hk52).2
      have hphi1_pos : 0 < phi * (oddPrimes52.getD k 3 - 1) := mul_pos hphi (by lia)
      unfold treeGapSubs18 OddStoppingTree.gapSubs
      obtain ⟨h1_nn, h1_bd⟩ := ih_sub k (phi * (oddPrimes52.getD k 3 - 1))
        (by simp only [List.length_cons] at hkm; lia) hphi1_pos hchk.1
      obtain ⟨h2_nn, h2_bd⟩ := ih_rest (k + 1) phi
        (by simp only [List.length_cons] at hkm; lia) hphi hchk.2
      refine ⟨add_nonneg h1_nn h2_nn, ?_⟩
      have hrew : (g k * OddStoppingTree.normalizedTreeGap g m k sub) / (phi : ℝ) =
          OddStoppingTree.normalizedTreeGap g m k sub / ((phi * (oddPrimes52.getD k 3 - 1) : ℕ) : ℝ) := by
        have hp1 : 1 ≤ oddPrimes52.getD k 3 := by lia
        have hpne : (oddPrimes52.getD k 3 : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (oddPrimes52.getD k 3 : ℝ) := by exact_mod_cast hpk3
          linarith
        have hphne : (phi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hphi.ne'
        dsimp [g]; rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
        field_simp [hpne, hphne]
      rw [add_div, hrew, Int.cast_add, add_div]; linarith
  have ⟨hnn, hbd⟩ := recAll T m 1 le_rfl one_pos hwf
  rw [Nat.cast_one, div_one] at hbd
  exact ⟨hnn, hbd⟩

/-! ### Stopping-Tree Conductor Moments Soundness (`computeTreeMoments18_sound`) -/

/-- Exact bitmask encoding of a finite set of prime indices `u ⊆ Finset.range 52`. -/
def idxMask (u : Finset ℕ) : ℕ := ∑ i ∈ u, 2 ^ i

private lemma testBit_two_pow_add :
    ∀ (a m k : ℕ), m.testBit a = false →
      (2 ^ a + m).testBit k = (decide (a = k) || m.testBit k)
  | 0, m, k, hm => by
    have hev : m % 2 = 0 := by
      rw [Nat.testBit_zero] at hm; simp only [decide_eq_false_iff_not] at hm; lia
    cases k with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or]
      have : (1 + m) % 2 = 1 := by lia
      simp [this]
    | succ k' =>
      simp only [pow_zero, Nat.testBit_succ, Nat.reduceEqDiff, decide_false, Bool.false_or]
      have hdiv : (1 + m) / 2 = m / 2 := by lia
      rw [hdiv]
  | a + 1, m, k, hm => by
    rw [Nat.testBit_succ] at hm
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
    cases k with
    | zero =>
      simp only [hpow, Nat.testBit_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        decide_false, Bool.false_or]
      have : (2 * 2 ^ a + m) % 2 = m % 2 := by lia
      rw [this]
    | succ k' =>
      simp only [hpow, Nat.testBit_succ, Nat.succ.injEq]
      have hdiv : (2 * 2 ^ a + m) / 2 = 2 ^ a + m / 2 := by lia
      rw [hdiv]
      exact testBit_two_pow_add a (m / 2) k' hm

/-- Bit-test characterization of `idxMask`. -/
theorem idxMask_testBit {u : Finset ℕ} (hu : ∀ i ∈ u, i < 52) (k : ℕ) :
    Nat.testBit (idxMask u) k = decide (k ∈ u) := by
  induction u using Finset.induction_on generalizing k with
  | empty => simp [idxMask]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, i < 52 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hmask : idxMask (insert a s) = 2 ^ a + idxMask s := by
      unfold idxMask; rw [Finset.sum_insert ha]
    have hbit0 : (idxMask s).testBit a = false := by
      rw [ih hs a]; simp [ha]
    rw [hmask, testBit_two_pow_add a (idxMask s) k hbit0, ih hs k]
    by_cases hka : k = a
    · subst hka; simp
    · simp [Finset.mem_insert, hka, Ne.symm hka]

theorem idxMask_lt_pow52 {u : Finset ℕ} (hu : ∀ i ∈ u, i < 52) : idxMask u < 2 ^ 52 := by
  have hsub : u ⊆ Finset.range 52 := fun i hi => Finset.mem_range.mpr (hu i hi)
  have hle : idxMask u ≤ ∑ i ∈ Finset.range 52, 2 ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hgeom : ∀ n : ℕ, (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; lia
  have h52 := hgeom 52
  lia

theorem idxMask_inj {u₁ u₂ : Finset ℕ} (hu₁ : ∀ i ∈ u₁, i < 52) (hu₂ : ∀ i ∈ u₂, i < 52)
    (heq : idxMask u₁ = idxMask u₂) : u₁ = u₂ := by
  ext k
  have hb := congrArg (fun n => Nat.testBit n k) heq
  rw [idxMask_testBit hu₁, idxMask_testBit hu₂] at hb
  simpa using hb

/-- Exact lookup in `CondTrie` keyed by LSB-first binary mask `mask : ℕ`. -/
def CondTrie.lookup : CondTrie → ℕ → Option (ℤ × ℤ × ℕ × ℕ)
  | .empty, _ => none
  | .node pres val logHi phi prim b0 b1, mask =>
    if mask == 0 then
      if pres then some (val, logHi, phi, prim) else none
    else if mask % 2 == 0 then b0.lookup (mask / 2)
    else b1.lookup (mask / 2)

/-- Adding a term at `mask < 2 ^ fuel` updates ONLY `lookup tr mask` and preserves all other masks! -/
theorem CondTrie.lookup_addTerm :
    ∀ (fuel mask : ℕ) (v lg : ℤ) (ph pr : ℕ) (tr : CondTrie) (q : ℕ),
      mask < 2 ^ fuel →
      (tr.addTerm fuel mask v lg ph pr).lookup q =
        if q = mask then
          match tr.lookup mask with
          | none => some (v, lg, ph, pr)
          | some (oldV, oldLg, oldPh, oldPr) => some (oldV + v, oldLg, oldPh, oldPr)
        else tr.lookup q
  | 0, mask, v, lg, ph, pr, tr, q, hlt => by
    have hm0 : mask = 0 := by simp at hlt; lia
    subst hm0
    cases tr with
    | empty =>
      by_cases hq : q = 0
      · subst hq; simp [addTerm, lookup]
      · simp [addTerm, lookup, beq_false_of_ne hq, hq]
    | node pres oldV oldLg oldPh oldPr b0 b1 =>
      by_cases hq : q = 0
      · subst hq; cases pres <;> simp [addTerm, lookup]
      · cases pres <;> simp [addTerm, lookup, beq_false_of_ne hq, hq]
  | fuel + 1, mask, v, lg, ph, pr, tr, q, hlt => by
    unfold addTerm
    by_cases hm0 : mask = 0
    · subst hm0
      simp only [beq_self_eq_true, ↓reduceIte]
      cases tr with
      | empty =>
        by_cases hq : q = 0
        · subst hq; simp [lookup]
        · simp [lookup, beq_false_of_ne hq, hq]
      | node pres oldV oldLg oldPh oldPr b0 b1 =>
        by_cases hq : q = 0
        · subst hq; cases pres <;> simp [lookup]
        · cases pres <;> simp [lookup, beq_false_of_ne hq, hq]
    · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte]
      have hhalf : mask / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        lia
      cases tr with
      | empty =>
        by_cases hbit : mask % 2 = 0
        · simp only [hbit, beq_self_eq_true, ↓reduceIte]
          by_cases hq0 : q = 0
          · subst hq0; simp [lookup, Ne.symm hm0]
          · simp only [lookup, beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqb : q % 2 = 0
            · simp only [hqb, beq_self_eq_true, ↓reduceIte]
              rw [lookup_addTerm fuel (mask / 2) v lg ph pr .empty (q / 2) hhalf]
              have hiff : q / 2 = mask / 2 ↔ q = mask := by lia
              simp [hiff, lookup]
            · simp only [beq_false_of_ne hqb, Bool.false_eq_true, ↓reduceIte]
              have hne : q ≠ mask := by lia
              simp [hne]
        · simp only [beq_false_of_ne hbit, Bool.false_eq_true, ↓reduceIte]
          by_cases hq0 : q = 0
          · subst hq0; simp [lookup, Ne.symm hm0]
          · simp only [lookup, beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqb : q % 2 = 0
            · simp only [hqb, beq_self_eq_true, ↓reduceIte]
              have hne : q ≠ mask := by lia
              simp [hne]
            · simp only [beq_false_of_ne hqb, Bool.false_eq_true, ↓reduceIte]
              rw [lookup_addTerm fuel (mask / 2) v lg ph pr .empty (q / 2) hhalf]
              have hiff : q / 2 = mask / 2 ↔ q = mask := by lia
              simp [hiff, lookup]
      | node pres oldV oldLg oldPh oldPr b0 b1 =>
        by_cases hbit : mask % 2 = 0
        · simp only [hbit, beq_self_eq_true, ↓reduceIte]
          by_cases hq0 : q = 0
          · subst hq0; simp [lookup, Ne.symm hm0]
          · simp only [lookup, beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqb : q % 2 = 0
            · simp only [hqb, beq_self_eq_true, ↓reduceIte]
              rw [lookup_addTerm fuel (mask / 2) v lg ph pr b0 (q / 2) hhalf]
              have hiff : q / 2 = mask / 2 ↔ q = mask := by lia
              simp [hiff, beq_false_of_ne hm0, hbit]
            · simp only [beq_false_of_ne hqb, Bool.false_eq_true, ↓reduceIte]
              have hne : q ≠ mask := by lia
              simp [hne]
        · simp only [beq_false_of_ne hbit, Bool.false_eq_true, ↓reduceIte]
          by_cases hq0 : q = 0
          · subst hq0; simp [lookup, Ne.symm hm0]
          · simp only [lookup, beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hqb : q % 2 = 0
            · simp only [hqb, beq_self_eq_true, ↓reduceIte]
              have hne : q ≠ mask := by lia
              simp [hne]
            · simp only [beq_false_of_ne hqb, Bool.false_eq_true, ↓reduceIte]
              rw [lookup_addTerm fuel (mask / 2) v lg ph pr b1 (q / 2) hhalf]
              have hiff : q / 2 = mask / 2 ↔ q = mask := by lia
              simp [hiff, beq_false_of_ne hm0, beq_false_of_ne hbit]

/-- Exact finite-sum semantics of `CondTrie.foldMoments`: it sums the 4 moment contributions
    over EVERY mask `q` where `tr.lookup q = some (val, logHi, phi, prim)`! -/
private def condEntryContrib (nodeCount : ℤ) (e : ℤ × ℤ × ℕ × ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let up := max (-e.1) (e.1 + nodeCount)
  let w := ceilDiv (up * (e.2.2.2 : ℤ)) (e.2.2.1 : ℤ)
  (up, ceilDiv (up * e.2.1) OrdS18, w, ceilDiv (w * e.2.1) OrdS18)

private theorem condEntryContrib_nonneg {nodeCount : ℤ} (hnc : 0 ≤ nodeCount)
    {e : ℤ × ℤ × ℕ × ℕ} (hlg : 0 ≤ e.2.1) (hph : 0 < e.2.2.1) :
    0 ≤ (condEntryContrib nodeCount e).1 ∧
    0 ≤ (condEntryContrib nodeCount e).2.1 ∧
    0 ≤ (condEntryContrib nodeCount e).2.2.1 ∧
    0 ≤ (condEntryContrib nodeCount e).2.2.2 := by
  dsimp [condEntryContrib]
  have hup : 0 ≤ max (-e.1) (e.1 + nodeCount) := by
    rcases le_total 0 (-e.1) with h | h
    · exact h.trans (le_max_left _ _)
    · exact (by lia : 0 ≤ e.1 + nodeCount).trans (le_max_right _ _)
  have hw : 0 ≤ ceilDiv (max (-e.1) (e.1 + nodeCount) * (e.2.2.2 : ℤ)) (e.2.2.1 : ℤ) := by
    have h1 := self_le_ceilDiv_mul (max (-e.1) (e.1 + nodeCount) * (e.2.2.2 : ℤ))
      (Int.natCast_pos.mpr hph)
    nlinarith [Int.natCast_nonneg e.2.2.2]
  have h1 : 0 ≤ ceilDiv (max (-e.1) (e.1 + nodeCount) * e.2.1) OrdS18 := by
    have := self_le_ceilDiv_mul (max (-e.1) (e.1 + nodeCount) * e.2.1) S18_pos
    nlinarith [mul_nonneg hup hlg, S18_pos]
  have h2 : 0 ≤ ceilDiv (ceilDiv (max (-e.1) (e.1 + nodeCount) * (e.2.2.2 : ℤ)) (e.2.2.1 : ℤ) * e.2.1) OrdS18 := by
    have := self_le_ceilDiv_mul
      (ceilDiv (max (-e.1) (e.1 + nodeCount) * (e.2.2.2 : ℤ)) (e.2.2.1 : ℤ) * e.2.1) S18_pos
    nlinarith [mul_nonneg hw hlg, S18_pos]
  exact ⟨hup, h1, hw, h2⟩

/-- Depth of a `CondTrie` (bounds all present masks by `2 ^ depth`). -/
def CondTrie.depth : CondTrie → ℕ
  | .empty => 0
  | .node _ _ _ _ _ b0 b1 => 1 + max b0.depth b1.depth

theorem CondTrie.lookup_eq_none_of_ge_pow_depth :
    ∀ (tr : CondTrie) (q : ℕ), 2 ^ tr.depth ≤ q → tr.lookup q = none
  | .empty, _, _ => rfl
  | .node _ _ _ _ _ b0 b1, q, hge => by
    have hq_ne : q ≠ 0 := by
      have : 1 ≤ 2 ^ (1 + max b0.depth b1.depth) := Nat.one_le_two_pow
      simp only [depth] at hge; lia
    simp only [lookup, beq_false_of_ne hq_ne, Bool.false_eq_true, ↓reduceIte]
    have hhalf0 : 2 ^ b0.depth ≤ q / 2 := by
      have h1 : 2 ^ b0.depth ≤ 2 ^ max b0.depth b1.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ (1 + max b0.depth b1.depth) = 2 * 2 ^ max b0.depth b1.depth := by rw [pow_add, pow_one]
      simp only [depth] at hge; lia
    have hhalf1 : 2 ^ b1.depth ≤ q / 2 := by
      have h1 : 2 ^ b1.depth ≤ 2 ^ max b0.depth b1.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have h2 : 2 ^ (1 + max b0.depth b1.depth) = 2 * 2 ^ max b0.depth b1.depth := by rw [pow_add, pow_one]
      simp only [depth] at hge; lia
    split_ifs
    · exact lookup_eq_none_of_ge_pow_depth b0 (q / 2) hhalf0
    · exact lookup_eq_none_of_ge_pow_depth b1 (q / 2) hhalf1

/-- Structural invariant preserved by `CondTrie.addTerm`: the zero-bit child `b0` never has a
    root entry (`pres = false` at `0`), because `addTerm` only descends into `b0` when `mask > 0`
    is even (`mask / 2 ≥ 1`). -/
def CondTrie.Valid : CondTrie → Prop
  | .empty => True
  | .node _ _ _ _ _ b0 b1 => b0.lookup 0 = none ∧ b0.Valid ∧ b1.Valid

theorem CondTrie.valid_empty : CondTrie.empty.Valid := trivial

theorem CondTrie.valid_addTerm :
    ∀ (fuel mask : ℕ) (v lg : ℤ) (ph pr : ℕ) (tr : CondTrie),
      mask < 2 ^ fuel → tr.Valid → (tr.addTerm fuel mask v lg ph pr).Valid
  | 0, mask, _, _, _, _, tr, hlt, hv => by
    have hm0 : mask = 0 := by simp at hlt; lia
    subst hm0
    cases tr with
    | empty => exact ⟨rfl, trivial, trivial⟩
    | node pres _ _ _ _ b0 b1 => cases pres <;> exact hv
  | fuel + 1, mask, v, lg, ph, pr, tr, hlt, hv => by
    unfold addTerm
    by_cases hm0 : mask = 0
    · subst hm0
      simp only [beq_self_eq_true, ↓reduceIte]
      cases tr with
      | empty => exact ⟨rfl, trivial, trivial⟩
      | node pres _ _ _ _ b0 b1 => cases pres <;> exact hv
    · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte]
      have hhalf : mask / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        lia
      cases tr with
      | empty =>
        by_cases hbit : mask % 2 = 0
        · simp only [hbit, beq_self_eq_true, ↓reduceIte]
          have hpos : 0 < mask / 2 := by lia
          have hlk0 : (CondTrie.empty.addTerm fuel (mask / 2) v lg ph pr).lookup 0 = none := by
            rw [lookup_addTerm fuel (mask / 2) v lg ph pr .empty 0 hhalf]
            simp [hpos.ne, lookup]
          exact ⟨hlk0, valid_addTerm fuel (mask / 2) v lg ph pr .empty hhalf trivial, trivial⟩
        · simp only [beq_false_of_ne hbit, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, trivial, valid_addTerm fuel (mask / 2) v lg ph pr .empty hhalf trivial⟩
      | node pres oldV oldLg oldPh oldPr b0 b1 =>
        rcases hv with ⟨hb0z, hb0v, hb1v⟩
        by_cases hbit : mask % 2 = 0
        · simp only [hbit, beq_self_eq_true, ↓reduceIte]
          have hpos : 0 < mask / 2 := by lia
          have hlk0 : (b0.addTerm fuel (mask / 2) v lg ph pr).lookup 0 = none := by
            rw [lookup_addTerm fuel (mask / 2) v lg ph pr b0 0 hhalf]
            simp [hpos.ne, hb0z]
          exact ⟨hlk0, valid_addTerm fuel (mask / 2) v lg ph pr b0 hhalf hb0v, hb1v⟩
        · simp only [beq_false_of_ne hbit, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hb0z, hb0v, valid_addTerm fuel (mask / 2) v lg ph pr b1 hhalf hb1v⟩

private lemma sum_range_two_mul (f : ℕ → ℤ) : ∀ K : ℕ,
    ∑ q ∈ Finset.range (2 * K), f q =
      (∑ k ∈ Finset.range K, f (2 * k)) + ∑ k ∈ Finset.range K, f (2 * k + 1)
  | 0 => by simp
  | K + 1 => by
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f K, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

theorem CondTrie.foldMoments_eq_sum (nodeCount : ℤ) :
    ∀ (tr : CondTrie) (acc : ℤ × ℤ × ℤ × ℤ) (N : ℕ),
      tr.Valid → 2 ^ tr.depth ≤ N →
      tr.foldMoments nodeCount acc =
        (acc.1 + ∑ q ∈ Finset.range N, (match tr.lookup q with | none => 0 | some e => (condEntryContrib nodeCount e).1),
         acc.2.1 + ∑ q ∈ Finset.range N, (match tr.lookup q with | none => 0 | some e => (condEntryContrib nodeCount e).2.1),
         acc.2.2.1 + ∑ q ∈ Finset.range N, (match tr.lookup q with | none => 0 | some e => (condEntryContrib nodeCount e).2.2.1),
         acc.2.2.2 + ∑ q ∈ Finset.range N, (match tr.lookup q with | none => 0 | some e => (condEntryContrib nodeCount e).2.2.2)) := by
  intro tr
  induction tr with
  | empty =>
    intro acc N _ _
    simp [foldMoments, lookup]
  | node pres val logHi phi prim b0 b1 ih0 ih1 =>
    intro acc N hval hN
    rcases hval with ⟨hb0z, hb0v, hb1v⟩
    have hsum_split : ∀ (f : Option (ℤ × ℤ × ℕ × ℕ) → ℤ), f none = 0 →
        (∑ q ∈ Finset.range N, f ((CondTrie.node pres val logHi phi prim b0 b1).lookup q)) =
        (if pres then f (some (val, logHi, phi, prim)) else 0) +
        (∑ k ∈ Finset.range (2 ^ b0.depth), f (b0.lookup k)) +
        (∑ k ∈ Finset.range (2 ^ b1.depth), f (b1.lookup k)) := by
      intro f hf0
      set M := max b0.depth b1.depth
      have hM_le : 2 ^ (1 + M) ≤ N := hN
      have htrim : ∑ q ∈ Finset.range N, f ((CondTrie.node pres val logHi phi prim b0 b1).lookup q) =
          ∑ q ∈ Finset.range (2 ^ (1 + M)), f ((CondTrie.node pres val logHi phi prim b0 b1).lookup q) := by
        symm
        refine Finset.sum_subset (Finset.range_mono hM_le) fun q _ hqM => ?_
        have hge : 2 ^ (CondTrie.node pres val logHi phi prim b0 b1).depth ≤ q := by
          simp only [Finset.mem_range, not_lt] at hqM; exact hqM
        rw [CondTrie.lookup_eq_none_of_ge_pow_depth _ q hge, hf0]
      rw [htrim, show 2 ^ (1 + M) = 2 * 2 ^ M by rw [pow_add, pow_one], sum_range_two_mul]
      have h2M_pos : 0 < 2 ^ M := Nat.one_le_two_pow
      have heven : ∑ k ∈ Finset.range (2 ^ M),
            f ((CondTrie.node pres val logHi phi prim b0 b1).lookup (2 * k)) =
          (if pres then f (some (val, logHi, phi, prim)) else 0) +
          ∑ k ∈ Finset.range (2 ^ M), f (b0.lookup k) := by
        have hsplit0 : Finset.range (2 ^ M) = insert 0 ((Finset.range (2 ^ M)).erase 0) :=
          (Finset.insert_erase (Finset.mem_range.mpr h2M_pos)).symm
        rw [hsplit0, Finset.sum_insert (Finset.notMem_erase 0 _),
          Finset.sum_insert (Finset.notMem_erase 0 _)]
        have h0_l : f ((CondTrie.node pres val logHi phi prim b0 b1).lookup (2 * 0)) =
            if pres then f (some (val, logHi, phi, prim)) else 0 := by
          cases pres <;> simp [lookup, hf0]
        have h0_r : f (b0.lookup 0) = 0 := by rw [hb0z, hf0]
        rw [h0_l, h0_r, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have h2k0 : 2 * k ≠ 0 := by lia
        have hmod : (2 * k) % 2 = 0 := by lia
        have hdiv : (2 * k) / 2 = k := by lia
        simp [lookup, beq_false_of_ne h2k0, hmod, hdiv]
      have hodd : ∑ k ∈ Finset.range (2 ^ M),
            f ((CondTrie.node pres val logHi phi prim b0 b1).lookup (2 * k + 1)) =
          ∑ k ∈ Finset.range (2 ^ M), f (b1.lookup k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1ne : 2 * k + 1 ≠ 0 := by lia
        have hdiv : (2 * k + 1) / 2 = k := by lia
        simp [lookup, beq_false_of_ne h1ne, hdiv]
      have htrim0 : ∑ k ∈ Finset.range (2 ^ M), f (b0.lookup k) =
          ∑ k ∈ Finset.range (2 ^ b0.depth), f (b0.lookup k) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))
          fun k _ hk => by
            simp only [Finset.mem_range, not_lt] at hk
            rw [CondTrie.lookup_eq_none_of_ge_pow_depth b0 k hk, hf0]
      have htrim1 : ∑ k ∈ Finset.range (2 ^ M), f (b1.lookup k) =
          ∑ k ∈ Finset.range (2 ^ b1.depth), f (b1.lookup k) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
          fun k _ hk => by
            simp only [Finset.mem_range, not_lt] at hk
            rw [CondTrie.lookup_eq_none_of_ge_pow_depth b1 k hk, hf0]
      rw [heven, hodd, htrim0, htrim1]
    unfold foldMoments
    dsimp only
    set acc1 : ℤ × ℤ × ℤ × ℤ :=
      if pres then
        let up := max (-val) (val + nodeCount)
        let w := ceilDiv (up * (prim : ℤ)) (phi : ℤ)
        (acc.1 + up, acc.2.1 + ceilDiv (up * logHi) OrdS18, acc.2.2.1 + w, acc.2.2.2 + ceilDiv (w * logHi) OrdS18)
      else acc
    rw [ih0 acc1 (2 ^ b0.depth) hb0v le_rfl, ih1 _ (2 ^ b1.depth) hb1v le_rfl]
    have h1 := hsum_split (fun o => match o with | none => 0 | some e => (condEntryContrib nodeCount e).1) rfl
    have h2 := hsum_split (fun o => match o with | none => 0 | some e => (condEntryContrib nodeCount e).2.1) rfl
    have h3 := hsum_split (fun o => match o with | none => 0 | some e => (condEntryContrib nodeCount e).2.2.1) rfl
    have h4 := hsum_split (fun o => match o with | none => 0 | some e => (condEntryContrib nodeCount e).2.2.2) rfl
    rw [h1, h2, h3, h4]
    cases pres <;> simp only [acc1, condEntryContrib, Bool.false_eq_true, ↓reduceIte, zero_add, add_assoc]

/-! ### Exact Tree Node Enumeration & `visitTreeEven` Invariant -/

-- Exact signed list of `(sign, indexSubset)` pairs for every even (`+1`) and odd (`-1`) node of `T`,
-- with `cur` accumulating the prime indices along the path from the root.
mutual
def treeNodesEven (cur : Finset ℕ) : OddStoppingTree → List (ℤ × Finset ℕ)
  | .evenNode accepted => (1, cur) :: treeNodesAcc cur accepted

def treeNodesAcc (cur : Finset ℕ) : List (ℕ × List OddStoppingTree) → List (ℤ × Finset ℕ)
  | [] => []
  | (j, subs) :: rest =>
    let curOdd := insert j cur
    (-1, curOdd) :: (treeNodesSubs curOdd 0 subs ++ treeNodesAcc cur rest)

def treeNodesSubs (curOdd : Finset ℕ) (k : ℕ) : List OddStoppingTree → List (ℤ × Finset ℕ)
  | [] => []
  | sub :: rest =>
    treeNodesEven (insert k curOdd) sub ++ treeNodesSubs curOdd (k + 1) rest
end

/-- Prime-index totient `∏_{i ∈ u} (p_i - 1)` for `oddPrimes52`. -/
def idxPhi (u : Finset ℕ) : ℕ := ∏ i ∈ u, (oddPrimes52.getD i 3 - 1)

/-- Prime-index primitive count `∏_{i ∈ u} (p_i - 2)` for `oddPrimes52`. -/
def idxPrim (u : Finset ℕ) : ℕ := ∏ i ∈ u, (oddPrimes52.getD i 3 - 2)

/-- Prime-index certified log upper bound `∑_{i ∈ u} logOddPrimes52Hi18[i]`. -/
def idxLogHi18 (u : Finset ℕ) : ℤ := ∑ i ∈ u, logOddPrimes52Hi18.getD i 0

/-- Exact signed conductor coefficient `A_u(T) = ∑_{(s, c) ∈ treeNodesEven ∅ T, u ⊆ c} s / idxPhi(c)`. -/
noncomputable def treeCondCoeff (T : OddStoppingTree) (u : Finset ℕ) : ℝ :=
  ((treeNodesEven ∅ T).map fun sc =>
    if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum

/-- Divisor-record correspondence: a `DivRec` list `divs` represents `cur.powerset` exactly (no duplicates!). -/
def DivsExact (cur : Finset ℕ) (divs : List DivRec) : Prop :=
  divs.length = 2 ^ cur.card ∧
  (∀ u ⊆ cur, (idxMask u, idxPhi u, idxLogHi18 u, idxPrim u) ∈ divs) ∧
  (∀ rec ∈ divs, ∃ u ⊆ cur, rec = (idxMask u, idxPhi u, idxLogHi18 u, idxPrim u)) ∧
  (divs.map Prod.fst).Nodup

theorem divsExact_empty : DivsExact ∅ [(0, 1, 0, 1)] := by
  refine ⟨by simp, ?_, ?_, by simp⟩
  · intro u hu
    have : u = ∅ := Finset.subset_empty.mp hu
    subst this; simp [idxMask, idxPhi, idxPrim, idxLogHi18]
  · intro rec hr
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨∅, Finset.Subset.refl _, by simp [idxMask, idxPhi, idxPrim, idxLogHi18]⟩

theorem divsExact_extend {cur : Finset ℕ} {divs : List DivRec} {j : ℕ}
    (hcur : ∀ i ∈ cur, i < 52) (hj : j < 52) (hj_not : j ∉ cur)
    (hdiv : DivsExact cur divs) :
    DivsExact (insert j cur)
      (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs) := by
  rcases hdiv with ⟨hlen, hmem, hall, hnodup⟩
  have hcur_ins : ∀ i ∈ insert j cur, i < 52 := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hc
    · exact hj
    · exact hcur i hc
  have hpow2 : (Nat.pow 2 j : ℕ) = 2 ^ j := by
    clear hlen hmem hall hnodup hcur_ins hj hj_not hcur
    induction j with | zero => rfl | succ n _ => simp [pow_succ]
  unfold extendDivs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hlen, Finset.card_insert_of_notMem hj_not, pow_succ]; ring
  · intro u hu
    by_cases hju : j ∈ u
    · set u' := u.erase j
      have hu'_sub : u' ⊆ cur := fun i hi => by
        have h1 := Finset.mem_erase.mp hi
        rcases Finset.mem_insert.mp (hu h1.2) with rfl | hc
        · exact absurd rfl h1.1
        · exact hc
      have hj_not_u' : j ∉ u' := Finset.notMem_erase j u
      have hu_eq : insert j u' = u := Finset.insert_erase hju
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(idxMask u', idxPhi u', idxLogHi18 u', idxPrim u'),
        hmem u' hu'_sub, ?_⟩)
      rw [← hu_eq]
      simp only [idxMask, idxPhi, idxLogHi18, idxPrim, Finset.sum_insert hj_not_u',
        Finset.prod_insert hj_not_u', hpow2]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    · have hu_sub : u ⊆ cur := fun i hi => by
        rcases Finset.mem_insert.mp (hu hi) with rfl | hc
        · exact absurd hi hju
        · exact hc
      exact List.mem_append_left _ (hmem u hu_sub)
  · intro rec hr
    rcases List.mem_append.mp hr with hr1 | hr2
    · rcases hall rec hr1 with ⟨u, hu, rfl⟩
      exact ⟨u, hu.trans (Finset.subset_insert j cur), rfl⟩
    · rcases List.mem_map.mp hr2 with ⟨rec0, hr0, rfl⟩
      rcases hall rec0 hr0 with ⟨u, hu, rfl⟩
      have hju : j ∉ u := fun h => hj_not (hu h)
      refine ⟨insert j u, Finset.insert_subset_insert j hu, ?_⟩
      simp only [idxMask, idxPhi, idxLogHi18, idxPrim, Finset.sum_insert hju,
        Finset.prod_insert hju, hpow2]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · rw [List.map_append, List.map_map, List.nodup_append]
    refine ⟨hnodup, ?_, ?_⟩
    · have hfun : (Prod.fst ∘ fun x : DivRec =>
          (x.1 + Nat.pow 2 j, x.2.1 * (oddPrimes52.getD j 3 - 1),
           x.2.2.1 + logOddPrimes52Hi18.getD j 0, x.2.2.2 * (oddPrimes52.getD j 3 - 2))) =
          (fun m => m + Nat.pow 2 j) ∘ Prod.fst := rfl
      rw [hfun, ← List.map_map]
      exact hnodup.map (fun a b hab => by lia)
    · intro m1 hm1 m2 hm2 heq
      rcases List.mem_map.mp hm1 with ⟨r1, hr1, rfl⟩
      rcases List.mem_map.mp hm2 with ⟨r0, hr0, rfl⟩
      rcases hall r1 hr1 with ⟨u1, hu1, rfl⟩
      rcases hall r0 hr0 with ⟨u0, hu0, rfl⟩
      have h1_lt : ∀ i ∈ u1, i < 52 := fun i hi => hcur i (hu1 hi)
      have h0_lt : ∀ i ∈ insert j u0, i < 52 := fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact hj
        · exact hcur i (hu0 h)
      have hju0 : j ∉ u0 := fun h => hj_not (hu0 h)
      have hmask_eq : idxMask u1 = idxMask (insert j u0) := by
        simpa [idxMask, Finset.sum_insert hju0, hpow2, add_comm] using heq
      have hu_eq := idxMask_inj h1_lt h0_lt hmask_eq
      have : j ∈ u1 := hu_eq ▸ Finset.mem_insert_self j u0
      exact hj_not (hu1 this)

/-- Trie invariant for `visitTreeEven`: relates `CondTrie.lookup tr q` to the visited nodes list `vis`. -/
def TrieMatches (m : ℕ) (vis : List (ℤ × Finset ℕ)) (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie) : Prop :=
  cnt = vis.length ∧
  tr.Valid ∧
  (∀ sc ∈ vis, (sc.1 = 1 ∨ sc.1 = -1) ∧ (∀ i ∈ sc.2, i < m) ∧ idxLogHi18 sc.2 ≤ maxLog) ∧
  (∀ q, match tr.lookup q with
    | none => ∀ u ⊆ Finset.range m, idxMask u = q → ∀ sc ∈ vis, ¬ u ⊆ sc.2
    | some (val, lg, ph, pr) =>
      ∃ u ⊆ Finset.range m, idxMask u = q ∧ lg = idxLogHi18 u ∧ ph = idxPhi u ∧ pr = idxPrim u ∧
        (val : ℝ) ≤ (OrdS18 : ℝ) * (idxPhi u : ℝ) *
          ((vis.map fun sc => if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum) ∧
        (OrdS18 : ℝ) * (idxPhi u : ℝ) *
          ((vis.map fun sc => if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum) ≤
          (val : ℝ) + (vis.length : ℝ))

private theorem idxPhi_pos {u : Finset ℕ} (hu : ∀ i ∈ u, i < 52) : 0 < idxPhi u := by
  unfold idxPhi
  refine Finset.prod_pos fun i hi => ?_
  have h3 := (oddPrimes52_getD_prime_ge3 (hu i hi)).2; lia

private theorem emitDivs_sound {m : ℕ} (hm : m ≤ 52) {vis : List (ℤ × Finset ℕ)}
    {cnt : ℕ} {maxLog : ℤ} {tr : CondTrie} (hTM : TrieMatches m vis cnt maxLog tr)
    {sign : ℤ} (hsign : sign = 1 ∨ sign = -1)
    {cur : Finset ℕ} (hcur : ∀ i ∈ cur, i < m) {divs : List DivRec} (hdiv : DivsExact cur divs) :
    TrieMatches m ((sign, cur) :: vis) (cnt + 1) (max maxLog (idxLogHi18 cur))
      (emitDivs sign (idxPhi cur) divs tr) := by
  have hcur52 : ∀ i ∈ cur, i < 52 := fun i hi => lt_of_lt_of_le (hcur i hi) hm
  have hphiD_pos : 0 < idxPhi cur := idxPhi_pos hcur52
  have hphiD_Z : (0 : ℤ) < (idxPhi cur : ℤ) := Int.natCast_pos.mpr hphiD_pos
  have hphiD_R : (0 : ℝ) < (idxPhi cur : ℝ) := Nat.cast_pos.mpr hphiD_pos
  -- Fold invariant over any prefix/suffix of `divs` (`Nodup` masks!)
  have hfold : ∀ (ds : List DivRec) (tr0 : CondTrie),
      (∀ rec ∈ ds, ∃ u ⊆ cur, rec = (idxMask u, idxPhi u, idxLogHi18 u, idxPrim u)) →
      (ds.map Prod.fst).Nodup →
      tr0.Valid →
      (ds.foldl (fun acc (r : DivRec) =>
        let v := (sign * OrdS18 * (r.2.1 : ℤ)) / (idxPhi cur : ℤ)
        CondTrie.addTerm 54 r.1 v r.2.2.1 r.2.1 r.2.2.2 acc) tr0).Valid ∧
      ∀ q, (ds.foldl (fun acc (r : DivRec) =>
        let v := (sign * OrdS18 * (r.2.1 : ℤ)) / (idxPhi cur : ℤ)
        CondTrie.addTerm 54 r.1 v r.2.2.1 r.2.1 r.2.2.2 acc) tr0).lookup q =
        match ds.find? (fun r => r.1 == q) with
        | none => tr0.lookup q
        | some r =>
          let v := (sign * OrdS18 * (r.2.1 : ℤ)) / (idxPhi cur : ℤ)
          match tr0.lookup q with
          | none => some (v, r.2.2.1, r.2.1, r.2.2.2)
          | some (oldV, oldLg, oldPh, oldPr) => some (oldV + v, oldLg, oldPh, oldPr) := by
    intro ds
    induction ds with
    | nil => intro tr0 _ _ hv0; exact ⟨hv0, fun _ => rfl⟩
    | cons r rest ih =>
      intro tr0 hall hnd hv0
      rcases hall r List.mem_cons_self with ⟨ur, hur, hr_eq⟩
      have hmask_lt : r.1 < 2 ^ 54 := by
        rw [hr_eq]
        have h1 := idxMask_lt_pow52 (fun i hi => hcur52 i (hur hi))
        have h2 : 2 ^ 52 < 2 ^ 54 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
        lia
      have hnd' : r.1 ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup :=
        List.nodup_cons.mp (by rw [List.map_cons] at hnd; exact hnd)
      set tr1 := CondTrie.addTerm 54 r.1 ((sign * OrdS18 * (r.2.1 : ℤ)) / (idxPhi cur : ℤ))
        r.2.2.1 r.2.1 r.2.2.2 tr0
      have hv1 : tr1.Valid := CondTrie.valid_addTerm 54 r.1 _ _ _ _ tr0 hmask_lt hv0
      obtain ⟨hv_end, hlk_end⟩ := ih tr1 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnd'.2 hv1
      refine ⟨hv_end, fun q => ?_⟩
      simp only [List.foldl_cons]
      rw [hlk_end q]
      by_cases hq : r.1 = q
      · subst hq
        have hnot_rest : rest.find? (fun x => x.1 == r.1) = none := by
          rw [List.find?_eq_none]
          intro x hx hbeq
          exact hnd'.1 (List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp hbeq⟩)
        rw [List.find?_cons_of_pos (p := fun x : DivRec => x.1 == r.1) (beq_self_eq_true r.1), hnot_rest]
        rw [CondTrie.lookup_addTerm 54 r.1 _ _ _ _ tr0 r.1 hmask_lt]
        simp
      · have hne_b : (r.1 == q) = false := beq_false_of_ne hq
        rw [List.find?_cons_of_neg (p := fun x : DivRec => x.1 == q) (by simp [hne_b])]
        rw [CondTrie.lookup_addTerm 54 r.1 _ _ _ _ tr0 q hmask_lt]
        simp [Ne.symm hq]
  rcases hTM with ⟨hcnt, htrv, hvis, hlk⟩
  rcases hdiv with ⟨_, hmem, hall, hnd⟩
  obtain ⟨hv_new, hlk_new⟩ := hfold divs tr hall hnd htrv
  refine ⟨by simp [hcnt], hv_new, ?_, ?_⟩
  · intro sc hsc
    rcases List.mem_cons.mp hsc with rfl | htail
    · exact ⟨hsign, hcur, le_max_right _ _⟩
    · obtain ⟨hs, hi, hl⟩ := hvis sc htail
      exact ⟨hs, hi, hl.trans (le_max_left _ _)⟩
  · intro q
    unfold emitDivs
    rw [hlk_new q]
    cases hfind : divs.find? (fun r => r.1 == q) with
    | none =>
      have hnot_sub : ∀ u ⊆ cur, idxMask u ≠ q := by
        intro u hu heq
        have hmem_u := hmem u hu
        have hnone := List.find?_eq_none.mp hfind _ hmem_u
        simp [heq] at hnone
      specialize hlk q
      cases htrq : tr.lookup q with
      | none =>
        rw [htrq] at hlk
        intro u hum hmu sc hsc
        rcases List.mem_cons.mp hsc with rfl | htail
        · intro husub; exact hnot_sub u husub hmu
        · exact hlk u hum hmu sc htail
      | some e =>
        rcases e with ⟨val, lg, ph, pr⟩
        rw [htrq] at hlk
        rcases hlk with ⟨u, hum, hmu, rfl, rfl, rfl, hlo, hhi⟩
        have hnu : ¬ u ⊆ cur := fun hs => hnot_sub u hs hmu
        refine ⟨u, hum, hmu, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [List.map_cons, hnu, ↓reduceIte, List.sum_cons, zero_add]; exact hlo
        · simp only [List.map_cons, hnu, ↓reduceIte, List.sum_cons, zero_add, List.length_cons]
          push_cast; linarith
    | some r =>
      have hr_mem : r ∈ divs := List.mem_of_find?_eq_some hfind
      have hr_eq_q : r.1 = q := beq_iff_eq.mp (List.find?_some (p := fun x : DivRec => x.1 == q) hfind)
      rcases hall r hr_mem with ⟨u, hu_sub, hr_def⟩
      have hu_m : u ⊆ Finset.range m := fun i hi => Finset.mem_range.mpr (hcur i (hu_sub hi))
      have hmu : idxMask u = q := by rw [← hr_eq_q, hr_def]
      set v : ℤ := (sign * OrdS18 * (idxPhi u : ℤ)) / (idxPhi cur : ℤ)
      have hv_bounds : (v : ℝ) ≤ (OrdS18 : ℝ) * (idxPhi u : ℝ) * ((sign : ℝ) / (idxPhi cur : ℝ)) ∧
          (OrdS18 : ℝ) * (idxPhi u : ℝ) * ((sign : ℝ) / (idxPhi cur : ℝ)) ≤ (v : ℝ) + 1 := by
        have h1 : (v : ℤ) * (idxPhi cur : ℤ) ≤ sign * OrdS18 * (idxPhi u : ℤ) :=
          ediv_mul_le_self _ hphiD_Z
        have h2 : sign * OrdS18 * (idxPhi u : ℤ) < (v + 1) * (idxPhi cur : ℤ) := by
          have hmod := Int.emod_lt_of_pos (sign * OrdS18 * (idxPhi u : ℤ)) hphiD_Z
          have hdm := Int.mul_ediv_add_emod (sign * OrdS18 * (idxPhi u : ℤ)) (idxPhi cur : ℤ)
          dsimp [v]; nlinarith
        have h1R : (v : ℝ) * (idxPhi cur : ℝ) ≤ (sign : ℝ) * (OrdS18 : ℝ) * (idxPhi u : ℝ) := by exact_mod_cast h1
        have h2R : (sign : ℝ) * (OrdS18 : ℝ) * (idxPhi u : ℝ) ≤ ((v : ℝ) + 1) * (idxPhi cur : ℝ) := by
          have : sign * OrdS18 * (idxPhi u : ℤ) ≤ (v + 1) * (idxPhi cur : ℤ) := le_of_lt h2
          exact_mod_cast this
        have hrew : (OrdS18 : ℝ) * (idxPhi u : ℝ) * ((sign : ℝ) / (idxPhi cur : ℝ)) =
            ((sign : ℝ) * (OrdS18 : ℝ) * (idxPhi u : ℝ)) / (idxPhi cur : ℝ) := by ring
        rw [hrew, le_div_iff₀ hphiD_R, div_le_iff₀ hphiD_R]
        exact ⟨h1R, h2R⟩
      have hterm_eq : (r.2.1 = idxPhi u ∧ r.2.2.1 = idxLogHi18 u ∧ r.2.2.2 = idxPrim u) := by
        rw [hr_def]; exact ⟨rfl, rfl, rfl⟩
      specialize hlk q
      cases htrq : tr.lookup q with
      | none =>
        rw [htrq] at hlk
        have hsum_tail : (vis.map fun sc => if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨sc, hsc, rfl⟩
          have hns := hlk u hu_m hmu sc hsc
          simp [hns]
        simp only [hterm_eq.1, hterm_eq.2.1, hterm_eq.2.2]
        refine ⟨u, hu_m, hmu, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [List.map_cons, hu_sub, ↓reduceIte, List.sum_cons, hsum_tail, add_zero]
          exact hv_bounds.1
        · simp only [List.map_cons, hu_sub, ↓reduceIte, List.sum_cons, hsum_tail, add_zero, List.length_cons]
          push_cast; linarith [hv_bounds.2, Nat.cast_nonneg (α := ℝ) vis.length]
      | some e =>
        rcases e with ⟨oldV, oldLg, oldPh, oldPr⟩
        rw [htrq] at hlk
        rcases hlk with ⟨u', hu'_m, hmu', rfl, rfl, rfl, hlo, hhi⟩
        have hu_eq : u' = u := idxMask_inj
          (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu'_m hi)) hm)
          (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu_m hi)) hm)
          (hmu'.trans hmu.symm)
        subst hu_eq
        simp only [hterm_eq.1]
        refine ⟨u', hu_m, hmu, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [List.map_cons, hu_sub, ↓reduceIte, List.sum_cons, mul_add]
          push_cast; linarith [hv_bounds.1]
        · simp only [List.map_cons, hu_sub, ↓reduceIte, List.sum_cons, mul_add, List.length_cons]
          push_cast; linarith [hv_bounds.2]

private theorem visitTreeEven_sound {m : ℕ} (hm : m ≤ 52) (T : OddStoppingTree)
    (hwf : OddStoppingTree.WellFormed m T) :
    let st := visitTreeEven [(0, 1, 0, 1)] 1 0 (0, 0, .empty) T
    TrieMatches m (treeNodesEven ∅ T).reverse st.1 st.2.1 st.2.2 := by
  -- Mutual structural induction via `OddStoppingTree.rec`!
  have hrec :
      ∀ (limitIdx : ℕ) (cur : Finset ℕ) (divs : List DivRec) (vis : List (ℤ × Finset ℕ))
        (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
        limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i ∧ i < m) →
        DivsExact cur divs →
        OddStoppingTree.checkWellFormed limitIdx T = true →
        TrieMatches m vis cnt maxLog tr →
        let st := visitTreeEven divs (idxPhi cur) (idxLogHi18 cur) (cnt, maxLog, tr) T
        TrieMatches m ((treeNodesEven cur T).reverse ++ vis) st.1 st.2.1 st.2.2 := by
    refine OddStoppingTree.rec
      (motive_1 := fun T =>
        ∀ (limitIdx : ℕ) (cur : Finset ℕ) (divs : List DivRec) (vis : List (ℤ × Finset ℕ))
          (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
          limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i ∧ i < m) →
          DivsExact cur divs →
          OddStoppingTree.checkWellFormed limitIdx T = true →
          TrieMatches m vis cnt maxLog tr →
          let st := visitTreeEven divs (idxPhi cur) (idxLogHi18 cur) (cnt, maxLog, tr) T
          TrieMatches m ((treeNodesEven cur T).reverse ++ vis) st.1 st.2.1 st.2.2)
      (motive_2 := fun acc =>
        ∀ (limitIdx : ℕ) (cur : Finset ℕ) (divs : List DivRec) (vis : List (ℤ × Finset ℕ))
          (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
          limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i ∧ i < m) →
          DivsExact cur divs →
          OddStoppingTree.checkAccepted limitIdx acc = true →
          TrieMatches m vis cnt maxLog tr →
          let st := visitTreeAcc divs (idxPhi cur) (idxLogHi18 cur) (cnt, maxLog, tr) acc
          TrieMatches m ((treeNodesAcc cur acc).reverse ++ vis) st.1 st.2.1 st.2.2)
      (motive_3 := fun pair =>
        ∀ (limitIdx : ℕ) (cur : Finset ℕ) (divs : List DivRec) (vis : List (ℤ × Finset ℕ))
          (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
          limitIdx ≤ m → (∀ i ∈ cur, limitIdx ≤ i ∧ i < m) →
          DivsExact cur divs →
          pair.1 < limitIdx → pair.2.length = pair.1 → OddStoppingTree.checkSubs 0 pair.2 = true →
          TrieMatches m vis cnt maxLog tr →
          let pj := oddPrimes52.getD pair.1 3
          let lpj := logOddPrimes52Hi18.getD pair.1 0
          let divsOdd := extendDivs pair.1 pj lpj divs
          let phiOdd := idxPhi cur * (pj - 1)
          let logOdd := idxLogHi18 cur + lpj
          let trOdd := emitDivs (-1) phiOdd divsOdd tr
          let st := visitTreeSubs divsOdd phiOdd logOdd 0 (cnt + 1, max maxLog logOdd, trOdd) pair.2
          TrieMatches m ((treeNodesSubs (insert pair.1 cur) 0 pair.2).reverse ++ (-1, insert pair.1 cur) :: vis)
            st.1 st.2.1 st.2.2)
      (motive_4 := fun subs =>
        ∀ (k : ℕ) (curOdd : Finset ℕ) (divsOdd : List DivRec) (vis : List (ℤ × Finset ℕ))
          (cnt : ℕ) (maxLog : ℤ) (tr : CondTrie),
          k + subs.length ≤ m → (∀ i ∈ curOdd, k + subs.length ≤ i ∧ i < m) →
          DivsExact curOdd divsOdd →
          OddStoppingTree.checkSubs k subs = true →
          TrieMatches m vis cnt maxLog tr →
          let st := visitTreeSubs divsOdd (idxPhi curOdd) (idxLogHi18 curOdd) k (cnt, maxLog, tr) subs
          TrieMatches m ((treeNodesSubs curOdd k subs).reverse ++ vis) st.1 st.2.1 st.2.2)
      ?_ ?_ ?_ ?_ ?_ ?_ T
    · -- evenNode
      intro acc ih limitIdx cur divs vis cnt maxLog tr hlim hcur hdiv hchk hTM
      simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hchk
      unfold visitTreeEven treeNodesEven
      have hTM1 := emitDivs_sound hm hTM (Or.inl rfl) (fun i hi => (hcur i hi).2) hdiv
      have hTM2 := ih limitIdx cur divs ((1, cur) :: vis) (cnt + 1) (max maxLog (idxLogHi18 cur))
        (emitDivs 1 (idxPhi cur) divs tr) hlim hcur hdiv hchk.2 hTM1
      simpa [List.reverse_cons, List.append_assoc] using hTM2
    · -- acc = []
      intro limitIdx cur divs vis cnt maxLog tr _ _ _ _ hTM
      simpa [visitTreeAcc, treeNodesAcc] using hTM
    · -- acc = hd :: tl
      intro hd tl ih_hd ih_tl limitIdx cur divs vis cnt maxLog tr hlim hcur hdiv hchk hTM
      rcases hd with ⟨j, subs⟩
      simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hchk
      unfold visitTreeAcc treeNodesAcc
      have hTM1 := ih_hd limitIdx cur divs vis cnt maxLog tr hlim hcur hdiv hchk.1.1.1 hchk.1.1.2 hchk.1.2 hTM
      set st1 := visitTreeSubs (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs)
        (idxPhi cur * (oddPrimes52.getD j 3 - 1)) (idxLogHi18 cur + logOddPrimes52Hi18.getD j 0) 0
        (cnt + 1, max maxLog (idxLogHi18 cur + logOddPrimes52Hi18.getD j 0),
          emitDivs (-1) (idxPhi cur * (oddPrimes52.getD j 3 - 1))
            (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs) tr) subs
      have hTM2 := ih_tl limitIdx cur divs ((treeNodesSubs (insert j cur) 0 subs).reverse ++ (-1, insert j cur) :: vis)
        st1.1 st1.2.1 st1.2.2 hlim hcur hdiv hchk.2 hTM1
      simpa [st1, List.reverse_cons, List.reverse_append, List.append_assoc] using hTM2
    · -- pair = (j, subs)
      intro j subs ih_subs limitIdx cur divs vis cnt maxLog tr hlim hcur hdiv hj hlen hchk hTM
      have hj_not : j ∉ cur := fun h => by have := (hcur j h).1; lia
      have hj52 : j < 52 := by lia
      have hcur52 : ∀ i ∈ cur, i < 52 := fun i hi => lt_of_lt_of_le (hcur i hi).2 hm
      have hdivOdd := divsExact_extend hcur52 hj52 hj_not hdiv
      have hphiOdd : idxPhi (insert j cur) = idxPhi cur * (oddPrimes52.getD j 3 - 1) := by
        unfold idxPhi; rw [Finset.prod_insert hj_not, mul_comm]
      have hlogOdd : idxLogHi18 (insert j cur) = idxLogHi18 cur + logOddPrimes52Hi18.getD j 0 := by
        unfold idxLogHi18; rw [Finset.sum_insert hj_not, add_comm]
      have hcurOdd : ∀ i ∈ insert j cur, 0 + subs.length ≤ i ∧ i < m := fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hc
        · exact ⟨by lia, by lia⟩
        · have := hcur i hc; exact ⟨by lia, this.2⟩
      have hTM1 := emitDivs_sound hm hTM (Or.inr rfl) (fun i hi => (hcurOdd i hi).2) hdivOdd
      rw [hphiOdd, hlogOdd] at hTM1
      have hTM2 := ih_subs 0 (insert j cur)
        (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs)
        ((-1, insert j cur) :: vis) (cnt + 1) (max maxLog (idxLogHi18 cur + logOddPrimes52Hi18.getD j 0))
        (emitDivs (-1) (idxPhi cur * (oddPrimes52.getD j 3 - 1))
          (extendDivs j (oddPrimes52.getD j 3) (logOddPrimes52Hi18.getD j 0) divs) tr)
        (by lia) hcurOdd hdivOdd hchk hTM1
      simpa [hphiOdd, hlogOdd] using hTM2
    · -- subs = []
      intro k curOdd divsOdd vis cnt maxLog tr _ _ _ _ hTM
      simpa [visitTreeSubs, treeNodesSubs] using hTM
    · -- subs = sub :: rest
      intro sub rest ih_sub ih_rest k curOdd divsOdd vis cnt maxLog tr hkm hcurOdd hdivOdd hchk hTM
      simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hchk
      simp only [List.length_cons] at hkm hcurOdd
      have hk_not : k ∉ curOdd := fun h => by have := (hcurOdd k h).1; lia
      have hk52 : k < 52 := by lia
      have hcurOdd52 : ∀ i ∈ curOdd, i < 52 := fun i hi => lt_of_lt_of_le (hcurOdd i hi).2 hm
      have hdivEven := divsExact_extend hcurOdd52 hk52 hk_not hdivOdd
      have hphiEven : idxPhi (insert k curOdd) = idxPhi curOdd * (oddPrimes52.getD k 3 - 1) := by
        unfold idxPhi; rw [Finset.prod_insert hk_not, mul_comm]
      have hlogEven : idxLogHi18 (insert k curOdd) = idxLogHi18 curOdd + logOddPrimes52Hi18.getD k 0 := by
        unfold idxLogHi18; rw [Finset.sum_insert hk_not, add_comm]
      have hcurEven : ∀ i ∈ insert k curOdd, k ≤ i ∧ i < m := fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hc
        · exact ⟨le_rfl, by lia⟩
        · have := hcurOdd i hc; exact ⟨by lia, this.2⟩
      unfold visitTreeSubs treeNodesSubs
      have hTM1 := ih_sub k (insert k curOdd)
        (extendDivs k (oddPrimes52.getD k 3) (logOddPrimes52Hi18.getD k 0) divsOdd)
        vis cnt maxLog tr (by lia) hcurEven hdivEven hchk.1 hTM
      rw [hphiEven, hlogEven] at hTM1
      set st1 := visitTreeEven (extendDivs k (oddPrimes52.getD k 3) (logOddPrimes52Hi18.getD k 0) divsOdd)
        (idxPhi curOdd * (oddPrimes52.getD k 3 - 1)) (idxLogHi18 curOdd + logOddPrimes52Hi18.getD k 0)
        (cnt, maxLog, tr) sub
      have hTM2 := ih_rest (k + 1) curOdd divsOdd ((treeNodesEven (insert k curOdd) sub).reverse ++ vis)
        st1.1 st1.2.1 st1.2.2 (by lia) (fun i hi => by have := hcurOdd i hi; exact ⟨by lia, this.2⟩)
        hdivOdd hchk.2 hTM1
      simpa [st1, List.reverse_append, List.append_assoc] using hTM2
  -- Instantiate at root (`limitIdx = m`, `cur = ∅`, `vis = []`)!
  have hTM0 : TrieMatches m [] 0 0 .empty := ⟨rfl, trivial, fun _ h => by simp at h, fun _ => by simp [CondTrie.lookup]⟩
  have hres := hrec m ∅ [(0, 1, 0, 1)] [] 0 0 .empty le_rfl (fun _ h => by simp at h) divsExact_empty hwf hTM0
  simpa [idxPhi, idxLogHi18] using hres

/-- Exact prime-set tree coefficient `c ↦ ∑_{(s, u) ∈ treeNodesEven ∅ T, u.image ps = c} s / φ(∏ p ∈ c, p)`
    matching `FoldedHead.upperConductorCoeff` & `fullConductorSum`! -/
noncomputable def treePrimeCoeff (T : OddStoppingTree) (c : Finset ℕ) : ℝ :=
  ((treeNodesEven ∅ T).map fun sc =>
    if sc.2.image (fun i => oddPrimes52.getD i 3) = c then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum

/-- **Stopping-Tree 4-Moment & `maxLog18` Soundness (`computeTreeMoments18_sound`)**:
    for any `WellFormed m T` (`m ≤ 52`), `computeTreeMoments18 T = (aM, lA, pM, lP, maxLog)`
    simultaneously upper-bounds all 4 `FoldedHead.fullConductorSum` moments over `E = {p_0, ..., p_{m-1}}`
    AND `∑_{i ∈ c} Real.log p_i ≤ maxLog / 10^18` for every node `c` of `T`! -/
theorem computeTreeMoments18_sound {m : ℕ} (hm : m ≤ 52) (T : OddStoppingTree)
    (hwf : OddStoppingTree.WellFormed m T) :
    let ps : ℕ → ℕ := fun i => oddPrimes52.getD i 3
    let E : Finset ℕ := (Finset.range m).image ps
    let res := computeTreeMoments18 T
    0 ≤ res.1 ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧ 0 ≤ res.2.2.2.1 ∧ 0 ≤ res.2.2.2.2 ∧
    fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E)
      (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E ≤ (res.1 : ℝ) / (OrdS18 : ℝ) ∧
    fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E)
      (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * ∑ p ∈ u, Real.log (p : ℝ)) E ≤ (res.2.1 : ℝ) / (OrdS18 : ℝ) ∧
    fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E)
      (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E ≤ (res.2.2.1 : ℝ) / (OrdS18 : ℝ) ∧
    fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E)
      (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * ∑ p ∈ u, Real.log (p : ℝ)) E ≤ (res.2.2.2.1 : ℝ) / (OrdS18 : ℝ) ∧
    (∀ sc ∈ treeNodesEven ∅ T, ∑ i ∈ sc.2, Real.log (ps i : ℝ) ≤ (res.2.2.2.2 : ℝ) / (OrdS18 : ℝ)) := by
  intro ps E
  have hTM := visitTreeEven_sound hm T hwf
  set st := visitTreeEven [(0, 1, 0, 1)] 1 0 (0, 0, .empty) T
  set cnt := st.1
  set maxLog := st.2.1
  set tr := st.2.2
  rcases hTM with ⟨hcnt, htrv, hvis, hlk⟩
  have hps_inj : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, ps i = ps j → i = j := by
    intro i hi j hj heq
    by_contra hne
    exact oddPrimes52_getD_inj (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
      (lt_of_lt_of_le (Finset.mem_range.mp hj) hm) hne heq
  -- Match `upperConductorCoeff (treePrimeCoeff T) E (u.image ps)` with `treeCondCoeff T u`!
  have hcond_eq : ∀ u ⊆ Finset.range m,
      upperConductorCoeff (treePrimeCoeff T) E (u.image ps) = treeCondCoeff T u := by
    intro u hu
    unfold upperConductorCoeff treePrimeCoeff treeCondCoeff
    have hswap : ∀ l : List (ℤ × Finset ℕ),
        (∀ sc ∈ l, ∀ i ∈ sc.2, i < m) →
        (∑ c ∈ E.powerset, if u.image ps ⊆ c then
          (l.map fun sc => if sc.2.image ps = c then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum else 0) =
        (l.map fun sc => if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons sc rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hsplit : (∑ c ∈ E.powerset, if u.image ps ⊆ c then
            (if sc.2.image ps = c then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0) +
            (rest.map fun x => if x.2.image ps = c then (x.1 : ℝ) / (idxPhi x.2 : ℝ) else 0).sum else 0) =
          (∑ c ∈ E.powerset, if u.image ps ⊆ c then
            if sc.2.image ps = c then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0 else 0) +
          (∑ c ∈ E.powerset, if u.image ps ⊆ c then
            (rest.map fun x => if x.2.image ps = c then (x.1 : ℝ) / (idxPhi x.2 : ℝ) else 0).sum else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        rw [hsplit, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        congr 1
        have hsc_sub : sc.2.image ps ∈ E.powerset := by
          rw [Finset.mem_powerset]
          exact Finset.image_subset_image fun i hi => Finset.mem_range.mpr (hl sc List.mem_cons_self i hi)
        rw [Finset.sum_eq_single (sc.2.image ps)]
        · have hiff : u.image ps ⊆ sc.2.image ps ↔ u ⊆ sc.2 := by
            constructor
            · intro hsub i hi
              have hmem := hsub (Finset.mem_image_of_mem ps hi)
              rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
              have hj_eq := hps_inj j (Finset.mem_range.mpr (hl sc List.mem_cons_self j hj))
                i (hu hi) hjeq
              rwa [← hj_eq]
            · exact Finset.image_subset_image
          simp [hiff]
        · intro c _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hsc_sub hnot
    exact hswap (treeNodesEven ∅ T) (fun sc hsc => (hvis sc (List.mem_reverse.mpr hsc)).2.1)
  -- Express `computeTreeMoments18 T` via `CondTrie.foldMoments_eq_sum` at `N = max (2 ^ tr.depth) (2 ^ 52)`
  set N := max (2 ^ tr.depth) (2 ^ 52)
  have hfm := CondTrie.foldMoments_eq_sum (cnt : ℤ) tr (0, 0, 0, 0) N htrv (le_max_left _ _)
  unfold computeTreeMoments18
  dsimp only
  change 0 ≤ (tr.foldMoments (cnt : ℤ) (0, 0, 0, 0)).1 ∧
    0 ≤ (tr.foldMoments (cnt : ℤ) (0, 0, 0, 0)).2.1 ∧
    0 ≤ (tr.foldMoments (cnt : ℤ) (0, 0, 0, 0)).2.2.1 ∧
    0 ≤ (tr.foldMoments (cnt : ℤ) (0, 0, 0, 0)).2.2.2 ∧
    0 ≤ maxLog ∧ _
  rw [hfm]
  simp only [zero_add]
  -- Nonnegativity of every trie entry contribution
  have hentry_nn : ∀ q,
      0 ≤ (match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).1) ∧
      0 ≤ (match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.1) ∧
      0 ≤ (match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.2.1) ∧
      0 ≤ (match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.2.2) := by
    intro q
    specialize hlk q
    cases htrq : tr.lookup q with
    | none => simp
    | some e =>
      rw [htrq] at hlk
      rcases e with ⟨val, lg, ph, pr⟩
      rcases hlk with ⟨u, hum, _, rfl, rfl, rfl, _, _⟩
      have hu52 : ∀ i ∈ u, i < 52 := fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hum hi)) hm
      have hlg_nn : 0 ≤ idxLogHi18 u := Finset.sum_nonneg fun i hi => (log_oddPrimes52_le (hu52 i hi)).1.le
      exact condEntryContrib_nonneg (Int.natCast_nonneg cnt) hlg_nn (idxPhi_pos hu52)
  have hmaxLog_nn : 0 ≤ maxLog := by
    -- Root `(1, ∅)` is in `treeNodesEven ∅ T`, and `idxLogHi18 ∅ = 0 ≤ maxLog`!
    have hroot : (1, ∅) ∈ (treeNodesEven ∅ T).reverse := by
      cases T with | evenNode acc => simp [treeNodesEven]
    have hle := (hvis (1, ∅) hroot).2.2
    simpa [idxLogHi18] using hle
  -- Real helpers for `idxPhi`, `idxPrim`, `idxLogHi18` on `u ⊆ range m`
  have hphi_eq : ∀ u ⊆ Finset.range m, (idxPhi u : ℝ) = ∏ p ∈ u.image ps, ((p : ℝ) - 1) := by
    intro u hu
    unfold idxPhi
    rw [Nat.cast_prod, Finset.prod_image (fun a ha b hb h => hps_inj a (hu ha) b (hu hb) h)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h3 := (oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm)).2
    rw [Nat.cast_sub (by lia), Nat.cast_one]
  have hprim_eq : ∀ u ⊆ Finset.range m, (idxPrim u : ℝ) = ∏ p ∈ u.image ps, ((p : ℝ) - 2) := by
    intro u hu
    unfold idxPrim
    rw [Nat.cast_prod, Finset.prod_image (fun a ha b hb h => hps_inj a (hu ha) b (hu hb) h)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h3 := (oddPrimes52_getD_prime_ge3 (lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm)).2
    rw [Nat.cast_sub (by lia)]; push_cast; rfl
  have hlog_le : ∀ u ⊆ Finset.range m,
      (∑ p ∈ u.image ps, Real.log (p : ℝ)) ≤ (idxLogHi18 u : ℝ) / (OrdS18 : ℝ) := by
    intro u hu
    unfold idxLogHi18
    rw [Finset.sum_image (fun a ha b hb h => hps_inj a (hu ha) b (hu hb) h),
      Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun i hi =>
      (log_oddPrimes52_le (lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm)).2
  -- Generic bijection lemma: `fullConductorSum ... E = ∑ u ∈ (range m).powerset, F u`, bounded by `∑ q ∈ range N, G q`!
  have hfull_eq : ∀ w : Finset ℕ → ℝ,
      fullConductorSum (upperConductorCoeff (treePrimeCoeff T) E) w E =
      ∑ u ∈ (Finset.range m).powerset, w (u.image ps) * |treeCondCoeff T u| := by
    intro w
    unfold fullConductorSum
    symm
    refine Finset.sum_nbij (fun u => u.image ps) ?_ ?_ ?_ ?_
    · intro u hu; exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hu))
    · intro u1 hu1 u2 hu2 heq
      dsimp only at heq
      ext i
      constructor
      · intro hi
        have hmem : ps i ∈ u2.image ps := heq ▸ Finset.mem_image_of_mem ps hi
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
        have := hps_inj j (Finset.mem_powerset.mp hu2 hj) i (Finset.mem_powerset.mp hu1 hi) hjeq
        rwa [← this]
      · intro hi
        have hmem : ps i ∈ u1.image ps := heq.symm ▸ Finset.mem_image_of_mem ps hi
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
        have := hps_inj j (Finset.mem_powerset.mp hu1 hj) i (Finset.mem_powerset.mp hu2 hi) hjeq
        rwa [← this]
    · intro c hc
      have hcE : c ⊆ E := Finset.mem_powerset.mp (Finset.mem_coe.mp hc)
      refine ⟨(Finset.range m).filter (fun i => ps i ∈ c),
        Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), ?_⟩
      ext p
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hip⟩, rfl⟩; exact hip
      · intro hp
        rcases Finset.mem_image.mp (hcE hp) with ⟨i, hi, rfl⟩
        exact ⟨i, ⟨hi, hp⟩, rfl⟩
    · intro u hu
      rw [hcond_eq u (Finset.mem_powerset.mp hu)]
  -- Sum over `u ∈ (range m).powerset` ≤ sum over `q ∈ range N` via injective `idxMask`!
  have hsum_via_mask : ∀ (F : Finset ℕ → ℝ) (G : ℕ → ℤ),
      (∀ q, 0 ≤ G q) →
      (∀ u ⊆ Finset.range m, F u ≤ (G (idxMask u) : ℝ) / (OrdS18 : ℝ)) →
      (∑ u ∈ (Finset.range m).powerset, F u) ≤ ((∑ q ∈ Finset.range N, G q : ℤ) : ℝ) / (OrdS18 : ℝ) := by
    intro F G hGnn hFG
    rw [Int.cast_sum, Finset.sum_div]
    calc (∑ u ∈ (Finset.range m).powerset, F u)
        ≤ ∑ u ∈ (Finset.range m).powerset, (G (idxMask u) : ℝ) / (OrdS18 : ℝ) :=
          Finset.sum_le_sum fun u hu => hFG u (Finset.mem_powerset.mp hu)
      _ = ∑ q ∈ (Finset.range m).powerset.image idxMask, (G q : ℝ) / (OrdS18 : ℝ) := by
          symm
          refine Finset.sum_image fun u1 hu1 u2 hu2 heq =>
            idxMask_inj
              (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_powerset.mp hu1 hi)) hm)
              (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_powerset.mp hu2 hi)) hm) heq
      _ ≤ ∑ q ∈ Finset.range N, (G q : ℝ) / (OrdS18 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ =>
            div_nonneg (by exact_mod_cast hGnn q) S18_real_pos.le
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
          exact Finset.mem_range.mpr (lt_of_lt_of_le
            (idxMask_lt_pow52 (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_powerset.mp hu hi)) hm))
            (le_max_right _ _))
  -- Pointwise bound on `u ⊆ range m` for all 4 moments!
  have hpoint4 : ∀ u ⊆ Finset.range m,
      let q := idxMask u
      (∏ p ∈ u.image ps, ((p : ℝ) - 1)) * |treeCondCoeff T u| ≤
        ((match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).1 : ℤ) : ℝ) / (OrdS18 : ℝ) ∧
      ((∏ p ∈ u.image ps, ((p : ℝ) - 1)) * ∑ p ∈ u.image ps, Real.log (p : ℝ)) * |treeCondCoeff T u| ≤
        ((match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.1 : ℤ) : ℝ) / (OrdS18 : ℝ) ∧
      (∏ p ∈ u.image ps, ((p : ℝ) - 2)) * |treeCondCoeff T u| ≤
        ((match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.2.1 : ℤ) : ℝ) / (OrdS18 : ℝ) ∧
      ((∏ p ∈ u.image ps, ((p : ℝ) - 2)) * ∑ p ∈ u.image ps, Real.log (p : ℝ)) * |treeCondCoeff T u| ≤
        ((match tr.lookup q with | none => 0 | some e => (condEntryContrib (cnt : ℤ) e).2.2.2 : ℤ) : ℝ) / (OrdS18 : ℝ) := by
    intro u hu
    set q := idxMask u
    have hsum_rev : ((treeNodesEven ∅ T).reverse.map fun sc =>
          if u ⊆ sc.2 then (sc.1 : ℝ) / (idxPhi sc.2 : ℝ) else 0).sum = treeCondCoeff T u := by
      unfold treeCondCoeff; rw [List.map_reverse, List.sum_reverse]
    specialize hlk q
    cases htrq : tr.lookup q with
    | none =>
      rw [htrq] at hlk
      have hzero : treeCondCoeff T u = 0 := by
        rw [← hsum_rev]
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨sc, hsc, rfl⟩
        simp [hlk u hu rfl sc hsc]
      simp [hzero, htrq]
    | some e =>
      rw [htrq] at hlk
      rcases e with ⟨val, lg, ph, pr⟩
      rcases hlk with ⟨u', hu'_m, hmu', rfl, rfl, rfl, hlo, hhi⟩
      have hu_eq : u' = u := idxMask_inj
        (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu'_m hi)) hm)
        (fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm) hmu'
      rcases hu_eq.symm with rfl
      rw [hsum_rev] at hlo hhi
      rw [← hcnt] at hhi
      have hu52 : ∀ i ∈ u, i < 52 := fun i hi => lt_of_lt_of_le (Finset.mem_range.mp (hu hi)) hm
      have hphi_pos : 0 < idxPhi u := idxPhi_pos hu52
      have hphi_Z : (0 : ℤ) < (idxPhi u : ℤ) := Int.natCast_pos.mpr hphi_pos
      have hphi_R : (0 : ℝ) < (idxPhi u : ℝ) := Nat.cast_pos.mpr hphi_pos
      set up : ℤ := max (-val) (val + (cnt : ℤ))
      set w : ℤ := ceilDiv (up * (idxPrim u : ℤ)) (idxPhi u : ℤ)
      have hup_bd : (idxPhi u : ℝ) * |treeCondCoeff T u| ≤ (up : ℝ) / (OrdS18 : ℝ) := by
        rw [le_div_iff₀ S18_real_pos]
        have habs : |(OrdS18 : ℝ) * (idxPhi u : ℝ) * treeCondCoeff T u| ≤ (up : ℝ) := by
          rw [abs_le]
          constructor
          · have h1 : (-val : ℤ) ≤ up := le_max_left _ _
            have h1R : -(val : ℝ) ≤ (up : ℝ) := by exact_mod_cast h1
            linarith
          · have h2 : val + (cnt : ℤ) ≤ up := le_max_right _ _
            have h2R : (val : ℝ) + (cnt : ℝ) ≤ (up : ℝ) := by exact_mod_cast h2
            linarith
        rw [abs_mul, abs_mul, abs_of_pos S18_real_pos, abs_of_pos hphi_R] at habs
        linarith
      have hup_nn : 0 ≤ (up : ℝ) := by
        have := mul_nonneg hphi_R.le (abs_nonneg (treeCondCoeff T u))
        have := le_trans this hup_bd
        exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith [S18_real_pos, h.2]) |>.1
      have hlog_nn : 0 ≤ ∑ p ∈ u.image ps, Real.log (p : ℝ) :=
        Finset.sum_nonneg fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          exact Real.log_nonneg (by exact_mod_cast (oddPrimes52_getD_prime_ge3 (hu52 i hi)).1.one_lt.le)
      have hlog_bd := hlog_le u hu
      have hw_bd : (idxPrim u : ℝ) * |treeCondCoeff T u| ≤ (w : ℝ) / (OrdS18 : ℝ) := by
        have hcd : (up : ℝ) * (idxPrim u : ℝ) / (idxPhi u : ℝ) ≤ (w : ℝ) := by
          rw [div_le_iff₀ hphi_R]; exact_mod_cast self_le_ceilDiv_mul (up * (idxPrim u : ℤ)) hphi_Z
        have hrew : (idxPrim u : ℝ) * |treeCondCoeff T u| =
            ((idxPhi u : ℝ) * |treeCondCoeff T u|) * ((idxPrim u : ℝ) / (idxPhi u : ℝ)) := by
          field_simp [hphi_R.ne']
        rw [hrew]
        calc ((idxPhi u : ℝ) * |treeCondCoeff T u|) * ((idxPrim u : ℝ) / (idxPhi u : ℝ))
            ≤ ((up : ℝ) / (OrdS18 : ℝ)) * ((idxPrim u : ℝ) / (idxPhi u : ℝ)) :=
              mul_le_mul_of_nonneg_right hup_bd (div_nonneg (Nat.cast_nonneg _) hphi_R.le)
          _ = ((up : ℝ) * (idxPrim u : ℝ) / (idxPhi u : ℝ)) / (OrdS18 : ℝ) := by ring
          _ ≤ (w : ℝ) / (OrdS18 : ℝ) := div_le_div_of_nonneg_right hcd S18_real_pos.le
      have hw_nn : 0 ≤ (w : ℝ) := by
        have := le_trans (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hw_bd
        exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith [S18_real_pos, h.2]) |>.1
      have hcd_lA : ((up : ℝ) * (idxLogHi18 u : ℝ)) / (OrdS18 : ℝ) ≤ (ceilDiv (up * idxLogHi18 u) OrdS18 : ℝ) := by
        rw [div_le_iff₀ S18_real_pos]; exact_mod_cast self_le_ceilDiv_mul (up * idxLogHi18 u) S18_pos
      have hcd_lP : ((w : ℝ) * (idxLogHi18 u : ℝ)) / (OrdS18 : ℝ) ≤ (ceilDiv (w * idxLogHi18 u) OrdS18 : ℝ) := by
        rw [div_le_iff₀ S18_real_pos]; exact_mod_cast self_le_ceilDiv_mul (w * idxLogHi18 u) S18_pos
      simp only [htrq, condEntryContrib]
      rw [← hphi_eq u hu, ← hprim_eq u hu]
      refine ⟨hup_bd, ?_, hw_bd, ?_⟩
      · calc ((idxPhi u : ℝ) * ∑ p ∈ u.image ps, Real.log (p : ℝ)) * |treeCondCoeff T u|
            = ((idxPhi u : ℝ) * |treeCondCoeff T u|) * (∑ p ∈ u.image ps, Real.log (p : ℝ)) := by ring
          _ ≤ ((up : ℝ) / (OrdS18 : ℝ)) * ((idxLogHi18 u : ℝ) / (OrdS18 : ℝ)) :=
              mul_le_mul hup_bd hlog_bd hlog_nn (div_nonneg hup_nn S18_real_pos.le)
          _ = (((up : ℝ) * (idxLogHi18 u : ℝ)) / (OrdS18 : ℝ)) / (OrdS18 : ℝ) := by ring
          _ ≤ (ceilDiv (up * idxLogHi18 u) OrdS18 : ℝ) / (OrdS18 : ℝ) :=
              div_le_div_of_nonneg_right hcd_lA S18_real_pos.le
      · calc ((idxPrim u : ℝ) * ∑ p ∈ u.image ps, Real.log (p : ℝ)) * |treeCondCoeff T u|
            = ((idxPrim u : ℝ) * |treeCondCoeff T u|) * (∑ p ∈ u.image ps, Real.log (p : ℝ)) := by ring
          _ ≤ ((w : ℝ) / (OrdS18 : ℝ)) * ((idxLogHi18 u : ℝ) / (OrdS18 : ℝ)) :=
              mul_le_mul hw_bd hlog_bd hlog_nn (div_nonneg hw_nn S18_real_pos.le)
          _ = (((w : ℝ) * (idxLogHi18 u : ℝ)) / (OrdS18 : ℝ)) / (OrdS18 : ℝ) := by ring
          _ ≤ (ceilDiv (w * idxLogHi18 u) OrdS18 : ℝ) / (OrdS18 : ℝ) :=
              div_le_div_of_nonneg_right hcd_lP S18_real_pos.le
  refine ⟨Finset.sum_nonneg fun q _ => (hentry_nn q).1,
    Finset.sum_nonneg fun q _ => (hentry_nn q).2.1,
    Finset.sum_nonneg fun q _ => (hentry_nn q).2.2.1,
    Finset.sum_nonneg fun q _ => (hentry_nn q).2.2.2,
    hmaxLog_nn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfull_eq]
    exact hsum_via_mask _ _ (fun q => (hentry_nn q).1) (fun u hu => (hpoint4 u hu).1)
  · rw [hfull_eq]
    exact hsum_via_mask _ _ (fun q => (hentry_nn q).2.1) (fun u hu => (hpoint4 u hu).2.1)
  · rw [hfull_eq]
    exact hsum_via_mask _ _ (fun q => (hentry_nn q).2.2.1) (fun u hu => (hpoint4 u hu).2.2.1)
  · rw [hfull_eq]
    exact hsum_via_mask _ _ (fun q => (hentry_nn q).2.2.2) (fun u hu => (hpoint4 u hu).2.2.2)
  · intro sc hsc
    obtain ⟨_, hsci, hlog_le_max⟩ := hvis sc (List.mem_reverse.mpr hsc)
    have h1 : (∑ i ∈ sc.2, Real.log (ps i : ℝ)) ≤ (idxLogHi18 sc.2 : ℝ) / (OrdS18 : ℝ) := by
      unfold idxLogHi18; rw [Int.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun i hi => (log_oddPrimes52_le (lt_of_lt_of_le (hsci i hi) hm)).2
    have h2 : (idxLogHi18 sc.2 : ℝ) / (OrdS18 : ℝ) ≤ (maxLog : ℝ) / (OrdS18 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlog_le_max) S18_real_pos.le
    exact h1.trans h2

/-- Complete soundness of `checkTreeMetaEntry e tm = true`! -/
theorem checkTreeMetaEntry_sound {e : TreeCertEntry} {tm : TreeMetaEntry}
    (h : checkTreeMetaEntry e tm = true) :
    let ps : ℕ → ℕ := fun i => oddPrimes52.getD i 3
    let E : Finset ℕ := (Finset.range tm.numPrimes).image ps
    tm.numPrimes = e.numPrimes ∧
    tm.wCap = e.wCap ∧
    tm.numPrimes ≤ 52 ∧
    1 ≤ tm.wCap ∧
    OddStoppingTree.WellFormed tm.numPrimes e.tree ∧
    OddStoppingTree.treeExactMaxWeight tm.numPrimes e.tree ≤ tm.wCap ∧
    OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes e.tree ≤
      (tm.gapHi : ℝ) / (SCALE : ℝ) ∧
    SciHi.MemUpper
      (fullConductorSum (upperConductorCoeff (treePrimeCoeff e.tree) E)
        (fun u => ∏ p ∈ u, ((p : ℝ) - 1)) E) tm.absMass ∧
    SciHi.MemUpper
      (fullConductorSum (upperConductorCoeff (treePrimeCoeff e.tree) E)
        (fun u => (∏ p ∈ u, ((p : ℝ) - 1)) * ∑ p ∈ u, Real.log (p : ℝ)) E) tm.logAbs ∧
    SciHi.MemUpper
      (fullConductorSum (upperConductorCoeff (treePrimeCoeff e.tree) E)
        (fun u => ∏ p ∈ u, ((p : ℝ) - 2)) E) tm.primMass ∧
    SciHi.MemUpper
      (fullConductorSum (upperConductorCoeff (treePrimeCoeff e.tree) E)
        (fun u => (∏ p ∈ u, ((p : ℝ) - 2)) * ∑ p ∈ u, Real.log (p : ℝ)) E) tm.logPrim ∧
    (∀ sc ∈ treeNodesEven ∅ e.tree,
      ∑ i ∈ sc.2, Real.log (ps i : ℝ) ≤ ((computeTreeMoments18 e.tree).2.2.2.2 : ℝ) / (OrdS18 : ℝ)) := by
  unfold checkTreeMetaEntry checkTreeGapOnly at h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, bleInt_eq, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨hnp, hwcap, hm52, hw1, hwf, hmaxw, _, _, _, _, _, hgap, haM, hlA, hpM, hlP⟩
  have hwf' : OddStoppingTree.WellFormed tm.numPrimes e.tree := hnp ▸ hwf
  have hm52' : tm.numPrimes ≤ 52 := hnp ▸ hm52
  obtain ⟨_, hgap18⟩ := treeGap18_sound hm52' e.tree hwf'
  obtain ⟨h0a, h0la, h0p, h0lp, _, haM_bd, hlA_bd, hpM_bd, hlP_bd, hmaxL⟩ :=
    computeTreeMoments18_sound hm52' e.tree hwf'
  have hgap_scale : (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree : ℝ) / (OrdS18 : ℝ) ≤
      (tm.gapHi : ℝ) / (SCALE : ℝ) := by
    have hcd : (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree : ℝ) ≤
        (ceilDiv (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree) S18_TO_10 : ℝ) * (S18_TO_10 : ℝ) := by
      exact_mod_cast self_le_ceilDiv_mul _ S18_TO_10_pos
    have hgap' : ceilDiv (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree) S18_TO_10 ≤ tm.gapHi :=
      hnp ▸ hgap
    have hleR : (ceilDiv (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree) S18_TO_10 : ℝ) ≤
        (tm.gapHi : ℝ) := by exact_mod_cast hgap'
    have hmul : (OrdS18 : ℝ) = (SCALE : ℝ) * (S18_TO_10 : ℝ) := by exact_mod_cast S18_eq_SCALE_mul
    have hs10_pos : (0 : ℝ) < (S18_TO_10 : ℝ) := by exact_mod_cast S18_TO_10_pos
    have hstep := mul_le_mul_of_nonneg_right hleR hs10_pos.le
    rw [hmul, div_le_div_iff₀ (mul_pos SCALE_real_pos hs10_pos) SCALE_real_pos]
    have hfin : (treeGap18 (computeTreeStops18 tm.numPrimes) tm.numPrimes 1 e.tree : ℝ) ≤
        (tm.gapHi : ℝ) * (S18_TO_10 : ℝ) := hcd.trans hstep
    have hfin2 := mul_le_mul_of_nonneg_right hfin SCALE_real_pos.le
    linarith
  obtain ⟨hb_a, hv_a⟩ := leS18SciHi_sound haM h0a
  obtain ⟨hb_la, hv_la⟩ := leS18SciHi_sound hlA h0la
  obtain ⟨hb_p, hv_p⟩ := leS18SciHi_sound hpM h0p
  obtain ⟨hb_lp, hv_lp⟩ := leS18SciHi_sound hlP h0lp
  refine ⟨hnp, hwcap, hm52', by lia, hwf', by rw [hnp, hwcap]; exact hmaxw,
    hgap18.trans hgap_scale,
    ⟨hb_a, haM_bd.trans hv_a⟩, ⟨hb_la, hlA_bd.trans hv_la⟩,
    ⟨hb_p, hpM_bd.trans hv_p⟩, ⟨hb_lp, hlP_bd.trans hv_lp⟩, hmaxL⟩

theorem checkTreeMetaTab_get {entries : List TreeCertEntry} {tab : TreeMetaTab}
    (h : checkTreeMetaTab entries tab = true) {idx : ℕ} (hidx : idx < entries.length) :
    ∃ tm : TreeMetaEntry, tab.get idx = some tm ∧ checkTreeMetaEntry entries[idx] tm = true := by
  have haux : ∀ (base : ℕ) (es : List TreeCertEntry),
      checkTreeMetaAux tab base es = true →
      ∀ (k : ℕ) (hk : k < es.length),
        ∃ tm : TreeMetaEntry, tab.get (base + k) = some tm ∧ checkTreeMetaEntry es[k] tm = true := by
    intro base es
    induction es generalizing base with
    | nil => intro _ k hk; simp at hk
    | cons e rest ih =>
      intro hc k hk
      unfold checkTreeMetaAux at hc
      simp only [Bool.and_eq_true] at hc
      cases k with
      | zero =>
        cases hg : tab.get base with
        | none => simp [hg] at hc
        | some tm =>
          simp only [hg] at hc
          exact ⟨tm, by simp, hc.1⟩
      | succ k' =>
        have hrec := ih (base + 1) hc.2 k' (Nat.lt_of_succ_lt_succ hk)
        have hadd : base + 1 + k' = base + (k' + 1) := by lia
        rwa [hadd] at hrec
  simpa using haux 0 entries h idx hidx

end BuchstabSwitchingK2.FiniteSlabs


