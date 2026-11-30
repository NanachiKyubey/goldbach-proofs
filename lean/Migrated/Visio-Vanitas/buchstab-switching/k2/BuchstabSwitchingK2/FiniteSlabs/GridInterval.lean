import BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Real-Number Soundness of `GridI`, `SciHi` & `[42.83, 922]` Endpoint Bridge (`GridInterval.lean`)

Proves `ℝ`-membership soundness for the executable `10^-12` interval arithmetic (`SCALE`,
`ceilDiv`, `GridI`, `SciHi`, `rootCeilNat`, `rootScaled`, `root4Ceil`) defined in `CertTypes.lean`,
and certifies the boundary bridge inequalities:
- `Real.exp (4283 / 100) < 4 * 10 ^ 18`
- `(10 : ℝ) ^ 400 < Real.exp 922`
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

theorem SCALE_eq_pow : SCALE = (10 : ℤ) ^ 10 := by decide

theorem SCALE_pos : (0 : ℤ) < SCALE := by decide

theorem SCALE_nonneg : (0 : ℤ) ≤ SCALE := SCALE_pos.le

theorem SCALE_real_pos : (0 : ℝ) < (SCALE : ℝ) := by
  exact_mod_cast SCALE_pos

theorem SCALE_real_ne_zero : (SCALE : ℝ) ≠ 0 := SCALE_real_pos.ne'

theorem ediv_mul_le_self (n : ℤ) {d : ℤ} (hd : 0 < d) : (n / d) * d ≤ n := by
  have hmod : 0 ≤ n % d := Int.emod_nonneg n hd.ne'
  have hdiv : d * (n / d) + n % d = n := Int.mul_ediv_add_emod n d
  linarith [mul_comm d (n / d)]

@[simp] theorem bleInt_eq (a b : ℤ) : bleInt a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;>
    simp only [bleInt, Nat.ble_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, decide_eq_true_eq,
      eq_self, true_iff, Bool.false_eq_true, false_iff] <;> omega

@[simp] theorem bltInt_eq (a b : ℤ) : bltInt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;>
    simp only [bltInt, Nat.ble_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, decide_eq_true_eq,
      eq_self, true_iff, Bool.false_eq_true, false_iff] <;> omega

@[simp] private theorem nat_ble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq, decide_eq_true_eq]

theorem self_le_ceilDiv_mul (n : ℤ) {d : ℤ} (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  unfold ceilDiv
  cases n with
  | ofNat nn =>
    cases d with
    | ofNat dd =>
      cases dd with
      | zero => exact absurd hd (by decide)
      | succ k =>
        change (nn : ℤ) ≤ (((nn + k) / (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ)
        have hmod : (nn + k) % (k + 1) < k + 1 := Nat.mod_lt (nn + k) (Nat.succ_pos k)
        have hdiv : (k + 1) * ((nn + k) / (k + 1)) + (nn + k) % (k + 1) = nn + k :=
          Nat.div_add_mod (nn + k) (k + 1)
        have hle_nat : nn ≤ ((nn + k) / (k + 1)) * (k + 1) := by
          linarith [Nat.mul_comm (k + 1) ((nn + k) / (k + 1))]
        exact_mod_cast hle_nat
    | negSucc dd =>
      simp only [Int.negSucc_eq] at hd
      omega
  | negSucc nn =>
    have h := ediv_mul_le_self (-Int.negSucc nn) hd
    linarith [neg_mul ((-Int.negSucc nn) / d) d]

theorem ediv_real_le (n : ℤ) {d : ℤ} (hd : 0 < d) :
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  exact_mod_cast ediv_mul_le_self n hd

theorem le_ceilDiv_real (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ ((ceilDiv n d : ℤ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  exact_mod_cast self_le_ceilDiv_mul n hd

namespace GridI

/-- Real membership predicate: `lo / 10^28 ≤ x ≤ hi / 10^28`. -/
def Mem (x : ℝ) (I : GridI) : Prop :=
  (I.lo : ℝ) / (SCALE : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (SCALE : ℝ)

theorem le_of_mem {x : ℝ} {I : GridI} (h : Mem x I) : I.lo ≤ I.hi := by
  have hle : (I.lo : ℝ) / (SCALE : ℝ) ≤ (I.hi : ℝ) / (SCALE : ℝ) := h.1.trans h.2
  have hmul := (div_le_div_iff_of_pos_right SCALE_real_pos).mp hle
  exact_mod_cast hmul

theorem ofInt_mem (k : ℤ) : Mem (k : ℝ) (ofInt k) := by
  unfold Mem ofInt
  have hS := SCALE_real_ne_zero
  constructor <;> push_cast <;> field_simp [hS] <;> linarith

theorem ofRatParts_mem (num : ℤ) {den : ℕ} (hden : 0 < den) :
    Mem ((num : ℝ) / (den : ℝ)) (ofRatParts num den) := by
  unfold Mem ofRatParts
  dsimp only
  have hd : (0 : ℤ) < (den : ℤ) := by exact_mod_cast hden
  have hlo := ediv_real_le (num * SCALE) hd
  have hhi := le_ceilDiv_real (num * SCALE) hd
  push_cast at hlo hhi
  constructor
  · rw [div_le_iff₀ SCALE_real_pos]
    calc
      ((num * SCALE / (den : ℤ) : ℤ) : ℝ) ≤ (num : ℝ) * (SCALE : ℝ) / (den : ℝ) := hlo
      _ = ((num : ℝ) / (den : ℝ)) * (SCALE : ℝ) := by ring
  · rw [le_div_iff₀ SCALE_real_pos]
    calc
      ((num : ℝ) / (den : ℝ)) * (SCALE : ℝ) = (num : ℝ) * (SCALE : ℝ) / (den : ℝ) := by ring
      _ ≤ ((ceilDiv (num * SCALE) (den : ℤ) : ℤ) : ℝ) := hhi

theorem add_mem {x y : ℝ} {a b : GridI} (hx : Mem x a) (hy : Mem y b) :
    Mem (x + y) (a.add b) := by
  unfold Mem add
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem neg_mem {x : ℝ} {a : GridI} (hx : Mem x a) : Mem (-x) a.neg := by
  unfold Mem neg
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem sub_mem {x y : ℝ} {a b : GridI} (hx : Mem x a) (hy : Mem y b) :
    Mem (x - y) (a.sub b) := by
  unfold sub
  simpa only [sub_eq_add_neg] using add_mem hx (neg_mem hy)

theorem positive_mem_of_nonneg {x : ℝ} {a : GridI} (hx0 : 0 ≤ x) (hx : Mem x a) :
    Mem x a.positive := by
  unfold Mem positive
  dsimp only
  have hS := SCALE_real_pos
  constructor
  · rw [div_le_iff₀ hS, Int.cast_max, Int.cast_zero]
    exact max_le (mul_nonneg hx0 hS.le) ((div_le_iff₀ hS).mp hx.1)
  · rw [le_div_iff₀ hS, Int.cast_max, Int.cast_zero]
    exact ((le_div_iff₀ hS).mp hx.2).trans (le_max_right 0 (a.hi : ℝ))

private theorem mul_mem_box {x y a₁ a₂ b₁ b₂ : ℝ}
    (hx : a₁ ≤ x ∧ x ≤ a₂) (hy : b₁ ≤ y ∧ y ≤ b₂) :
    min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ x * y ∧
    x * y ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
  by_cases hxp : 0 ≤ x
  · have h₁ : min (a₁ * b₁) (a₂ * b₁) ≤ x * b₁ := by
      by_cases hb₁ : 0 ≤ b₁
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hb₁)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hb₁))
    have h₂ : x * b₂ ≤ max (a₁ * b₂) (a₂ * b₂) := by
      by_cases hb₂ : 0 ≤ b₂
      · exact (mul_le_mul_of_nonneg_right hx.2 hb₂).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hb₂)).trans (le_max_left _ _)
    constructor
    · have hxy : x * b₁ ≤ x * y := mul_le_mul_of_nonneg_left hy.1 hxp
      have hm : min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤
          min (a₁ * b₁) (a₂ * b₁) :=
        min_le_min (min_le_left _ _) (min_le_left _ _)
      exact hm.trans (h₁.trans hxy)
    · have hxy : x * y ≤ x * b₂ := mul_le_mul_of_nonneg_left hy.2 hxp
      have hm : max (a₁ * b₂) (a₂ * b₂) ≤
          max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) :=
        max_le_max (le_max_right _ _) (le_max_right _ _)
      exact (hxy.trans h₂).trans hm
  · have hxn : x ≤ 0 := le_of_not_ge hxp
    have h₁ : min (a₁ * b₂) (a₂ * b₂) ≤ x * b₂ := by
      by_cases hb₂ : 0 ≤ b₂
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hb₂)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hb₂))
    have h₂ : x * b₁ ≤ max (a₁ * b₁) (a₂ * b₁) := by
      by_cases hb₁ : 0 ≤ b₁
      · exact (mul_le_mul_of_nonneg_right hx.2 hb₁).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hb₁)).trans (le_max_left _ _)
    constructor
    · have hxy : x * b₂ ≤ x * y := mul_le_mul_of_nonpos_left hy.2 hxn
      have hm : min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤
          min (a₁ * b₂) (a₂ * b₂) :=
        min_le_min (min_le_right _ _) (min_le_right _ _)
      exact hm.trans (h₁.trans hxy)
    · have hxy : x * y ≤ x * b₁ := mul_le_mul_of_nonpos_left hy.1 hxn
      have hm : max (a₁ * b₁) (a₂ * b₁) ≤
          max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) :=
        max_le_max (le_max_left _ _) (le_max_left _ _)
      exact (hxy.trans h₂).trans hm

theorem mul_mem {x y : ℝ} {a b : GridI} (hx : Mem x a) (hy : Mem y b) :
    Mem (x * y) (a.mul b) := by
  unfold Mem mul min4 max4
  dsimp only
  have hS := SCALE_real_pos
  have hx' : (a.lo : ℝ) ≤ x * SCALE ∧ x * SCALE ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hx.1, (le_div_iff₀ hS).mp hx.2⟩
  have hy' : (b.lo : ℝ) ≤ y * SCALE ∧ y * SCALE ≤ (b.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hy.1, (le_div_iff₀ hS).mp hy.2⟩
  have hbox := mul_mem_box hx' hy'
  let mlo : ℤ := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
  let mhi : ℤ := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
  have hcast_lo : (mlo : ℝ) =
      min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
          (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) := by
    simp only [mlo, Int.cast_min, Int.cast_mul]
  have hcast_hi : (mhi : ℝ) =
      max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
          (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) := by
    simp only [mhi, Int.cast_max, Int.cast_mul]
  constructor
  · rw [div_le_iff₀ hS]
    have hed := ediv_real_le mlo SCALE_pos
    have hle : (mlo : ℝ) / SCALE ≤ x * y * SCALE := by
      rw [div_le_iff₀ hS]
      calc
        (mlo : ℝ) ≤ (x * SCALE) * (y * SCALE) := hcast_lo ▸ hbox.1
        _ = x * y * SCALE * SCALE := by ring
    exact hed.trans hle
  · rw [le_div_iff₀ hS]
    have hcd := le_ceilDiv_real mhi SCALE_pos
    have hle : x * y * SCALE ≤ (mhi : ℝ) / SCALE := by
      rw [le_div_iff₀ hS]
      calc
        x * y * SCALE * SCALE = (x * SCALE) * (y * SCALE) := by ring
        _ ≤ (mhi : ℝ) := hcast_hi ▸ hbox.2
    exact hle.trans hcd

theorem mulNonneg_eq_mul {a b : GridI}
    (ha0 : 0 ≤ a.lo) (ha1 : a.lo ≤ a.hi) (hb0 : 0 ≤ b.lo) (hb1 : b.lo ≤ b.hi) :
    a.mulNonneg b = a.mul b := by
  unfold mulNonneg mul min4 max4
  dsimp only
  have h12 : a.lo * b.lo ≤ a.lo * b.hi := mul_le_mul_of_nonneg_left hb1 ha0
  have h13 : a.lo * b.lo ≤ a.hi * b.lo := mul_le_mul_of_nonneg_right ha1 hb0
  have h24 : a.lo * b.hi ≤ a.hi * b.hi := mul_le_mul_of_nonneg_right ha1 (hb0.trans hb1)
  have h34 : a.hi * b.lo ≤ a.hi * b.hi := mul_le_mul_of_nonneg_left hb1 (ha0.trans ha1)
  have hmin : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) = a.lo * b.lo := by
    rw [min_eq_left h12, min_eq_left h34, min_eq_left h13]
  have hmax : max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) = a.hi * b.hi := by
    rw [max_eq_right h12, max_eq_right h34, max_eq_right h24]
  rw [hmin, hmax]

theorem mulNonneg_mem {x y : ℝ} {a b : GridI}
    (ha0 : 0 ≤ a.lo) (hb0 : 0 ≤ b.lo) (hx : Mem x a) (hy : Mem y b) :
    Mem (x * y) (a.mulNonneg b) := by
  rw [mulNonneg_eq_mul ha0 (le_of_mem hx) hb0 (le_of_mem hy)]
  exact mul_mem hx hy

theorem divPos_mem {x y : ℝ} {a b : GridI} (hx : Mem x a) (hy : Mem y b) (hblo : 0 < b.lo) :
    Mem (x / y) (a.divPos b) := by
  unfold Mem divPos
  dsimp only
  have hS := SCALE_real_pos
  have hbhi : 0 < b.hi := lt_of_lt_of_le hblo (le_of_mem hy)
  have hbloR : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hblo
  have hbhiR : (0 : ℝ) < (b.hi : ℝ) := by exact_mod_cast hbhi
  have hypos : 0 < y := lt_of_lt_of_le (div_pos hbloR hS) hy.1
  have hx' : (a.lo : ℝ) ≤ x * SCALE ∧ x * SCALE ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hx.1, (le_div_iff₀ hS).mp hx.2⟩
  have hy' : (b.lo : ℝ) ≤ y * SCALE ∧ y * SCALE ≤ (b.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hy.1, (le_div_iff₀ hS).mp hy.2⟩
  constructor
  · rw [div_le_iff₀ hS]
    by_cases halo : 0 ≤ a.lo
    · simp only [halo, ↓reduceIte]
      have hed := ediv_real_le (a.lo * SCALE) hbhi
      push_cast at hed
      apply hed.trans
      rw [div_le_iff₀ hbhiR]
      have haloR : (0 : ℝ) ≤ a.lo := by exact_mod_cast halo
      have h1 : (a.lo : ℝ) * (y * SCALE) ≤ (a.lo : ℝ) * b.hi :=
        mul_le_mul_of_nonneg_left hy'.2 haloR
      have h2 : (a.lo : ℝ) * b.hi ≤ (x * SCALE) * b.hi :=
        mul_le_mul_of_nonneg_right hx'.1 hbhiR.le
      calc
        (a.lo : ℝ) * SCALE = (a.lo : ℝ) * (y * SCALE) / y := by field_simp [hypos.ne']
        _ ≤ (a.lo : ℝ) * b.hi / y := div_le_div_of_nonneg_right h1 hypos.le
        _ ≤ (x * SCALE) * b.hi / y := div_le_div_of_nonneg_right h2 hypos.le
        _ = x / y * SCALE * b.hi := by ring
    · simp only [halo, ↓reduceIte]
      have hed := ediv_real_le (a.lo * SCALE) hblo
      push_cast at hed
      apply hed.trans
      rw [div_le_iff₀ hbloR]
      have haloR : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge halo)
      have h1 : (a.lo : ℝ) * (y * SCALE) ≤ (a.lo : ℝ) * b.lo :=
        mul_le_mul_of_nonpos_left hy'.1 haloR
      have h2 : (a.lo : ℝ) * b.lo ≤ (x * SCALE) * b.lo :=
        mul_le_mul_of_nonneg_right hx'.1 hbloR.le
      calc
        (a.lo : ℝ) * SCALE = (a.lo : ℝ) * (y * SCALE) / y := by field_simp [hypos.ne']
        _ ≤ (a.lo : ℝ) * b.lo / y := div_le_div_of_nonneg_right h1 hypos.le
        _ ≤ (x * SCALE) * b.lo / y := div_le_div_of_nonneg_right h2 hypos.le
        _ = x / y * SCALE * b.lo := by ring
  · rw [le_div_iff₀ hS]
    by_cases hahi : 0 ≤ a.hi
    · simp only [hahi, ↓reduceIte]
      have hcd := le_ceilDiv_real (a.hi * SCALE) hblo
      push_cast at hcd
      apply le_trans _ hcd
      rw [le_div_iff₀ hbloR]
      have hahiR : (0 : ℝ) ≤ a.hi := by exact_mod_cast hahi
      have h1 : (x * SCALE) * b.lo ≤ (a.hi : ℝ) * b.lo :=
        mul_le_mul_of_nonneg_right hx'.2 hbloR.le
      have h2 : (a.hi : ℝ) * b.lo ≤ (a.hi : ℝ) * (y * SCALE) :=
        mul_le_mul_of_nonneg_left hy'.1 hahiR
      calc
        x / y * SCALE * b.lo = (x * SCALE) * b.lo / y := by ring
        _ ≤ (a.hi : ℝ) * b.lo / y := div_le_div_of_nonneg_right h1 hypos.le
        _ ≤ (a.hi : ℝ) * (y * SCALE) / y := div_le_div_of_nonneg_right h2 hypos.le
        _ = (a.hi : ℝ) * SCALE := by field_simp [hypos.ne']
    · simp only [hahi, ↓reduceIte]
      have hcd := le_ceilDiv_real (a.hi * SCALE) hbhi
      push_cast at hcd
      apply le_trans _ hcd
      rw [le_div_iff₀ hbhiR]
      have hahiR : (a.hi : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hahi)
      have h1 : (x * SCALE) * b.hi ≤ (a.hi : ℝ) * b.hi :=
        mul_le_mul_of_nonneg_right hx'.2 hbhiR.le
      have h2 : (a.hi : ℝ) * b.hi ≤ (a.hi : ℝ) * (y * SCALE) :=
        mul_le_mul_of_nonpos_left hy'.2 hahiR
      calc
        x / y * SCALE * b.hi = (x * SCALE) * b.hi / y := by ring
        _ ≤ (a.hi : ℝ) * b.hi / y := div_le_div_of_nonneg_right h1 hypos.le
        _ ≤ (a.hi : ℝ) * (y * SCALE) / y := div_le_div_of_nonneg_right h2 hypos.le
        _ = (a.hi : ℝ) * SCALE := by field_simp [hypos.ne']

end GridI

theorem checkRootCeil_upper {y : ℝ} {prod g : ℤ}
    (hchk : checkRootCeil prod g = true)
    (hy : y ≤ (prod : ℝ) / ((SCALE : ℝ) ^ 2)) :
    Real.sqrt y ≤ (g : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  unfold checkRootCeil at hchk
  by_cases hp0 : prod ≤ 0
  · simp only [hp0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_div] at hy ⊢
    rw [Real.sqrt_le_iff]
    exact ⟨le_rfl, by linarith⟩
  · simp only [hp0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hg0 : (0 : ℝ) ≤ (g : ℝ) / (SCALE : ℝ) :=
      div_nonneg (by exact_mod_cast hchk.1.1.le) hS.le
    rw [Real.sqrt_le_iff]
    refine ⟨hg0, ?_⟩
    have hsq : (prod : ℝ) ≤ (g : ℝ) * (g : ℝ) := by exact_mod_cast hchk.2
    calc
      y ≤ (prod : ℝ) / ((SCALE : ℝ) ^ 2) := hy
      _ ≤ ((g : ℝ) * (g : ℝ)) / ((SCALE : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = ((g : ℝ) / (SCALE : ℝ)) ^ 2 := by ring

theorem sq_rootCeilNat_ge (n : ℕ) : n ≤ rootCeilNat n * rootCeilNat n := by
  unfold rootCeilNat
  dsimp only
  split_ifs with h
  · exact Nat.le_of_lt (Nat.lt_succ_sqrt n)
  · exact le_of_not_gt h

theorem rootScaled_upper {y : ℝ} (n : ℕ) (hy : y ≤ (n : ℝ) / ((SCALE : ℝ) ^ 2)) :
    Real.sqrt y ≤ ((rootScaled n).hi : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  have hc_nonneg : (0 : ℝ) ≤ ((rootScaled n).hi : ℝ) / (SCALE : ℝ) := by
    unfold rootScaled
    exact div_nonneg (by positivity) hS.le
  rw [Real.sqrt_le_iff]
  refine ⟨hc_nonneg, ?_⟩
  have hnat : (n : ℝ) ≤ (rootCeilNat n : ℝ) * (rootCeilNat n : ℝ) := by
    exact_mod_cast sq_rootCeilNat_ge n
  calc
    y ≤ (n : ℝ) / ((SCALE : ℝ) ^ 2) := hy
    _ ≤ ((rootCeilNat n : ℝ) * (rootCeilNat n : ℝ)) / ((SCALE : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hnat (sq_nonneg _)
    _ = (((rootScaled n).hi : ℝ) / (SCALE : ℝ)) ^ 2 := by
      unfold rootScaled
      dsimp only
      push_cast
      ring

theorem pow4_root4Ceil_ge (scaled : ℕ) {divisor : ℕ} (hd : 0 < divisor) :
    scaled ≤ root4Ceil scaled divisor ^ 4 * divisor := by
  unfold root4Ceil
  dsimp only
  split_ifs with h
  · let r := Nat.sqrt (Nat.sqrt (scaled / divisor))
    have h1 : scaled / divisor < (Nat.sqrt (scaled / divisor) + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt (scaled / divisor)
    have h2 : Nat.sqrt (scaled / divisor) < (r + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt (Nat.sqrt (scaled / divisor))
    have h3 : Nat.sqrt (scaled / divisor) + 1 ≤ (r + 1) ^ 2 := Nat.succ_le_of_lt h2
    have h4 : scaled / divisor < ((r + 1) ^ 2) ^ 2 :=
      lt_of_lt_of_le h1 (Nat.pow_le_pow_left h3 2)
    have h5 : scaled / divisor + 1 ≤ (r + 1) ^ 4 := by
      have hpow : ((r + 1) ^ 2) ^ 2 = (r + 1) ^ 4 := by ring
      exact Nat.succ_le_of_lt (hpow ▸ h4)
    have hdiv : scaled < (scaled / divisor + 1) * divisor := by
      have hmod : scaled % divisor < divisor := Nat.mod_lt scaled hd
      have heq : divisor * (scaled / divisor) + scaled % divisor = scaled := Nat.div_add_mod scaled divisor
      linarith [Nat.mul_comm divisor (scaled / divisor), Nat.add_mul (scaled / divisor) 1 divisor]
    exact le_of_lt (lt_of_lt_of_le hdiv (Nat.mul_le_mul_right divisor h5))
  · exact le_of_not_gt h

/-! ## Exact Base-10 Outward Upper-Bound (`SciHi`) Soundness in `ℝ` -/

namespace SciHi

/-- Real value `(mant : ℝ) * 10 ^ exp10` represented by `a : SciHi`. -/
noncomputable def val (a : SciHi) : ℝ :=
  (a.mant : ℝ) * (10 : ℝ) ^ a.exp10

/-- Real upper-bound membership predicate: `0 ≤ a.mant` and `x ≤ a.val`. -/
def MemUpper (x : ℝ) (a : SciHi) : Prop :=
  0 ≤ a.mant ∧ x ≤ a.val

private theorem ten_pos : (0 : ℝ) < 10 := by norm_num
private theorem ten_ne : (10 : ℝ) ≠ 0 := by norm_num

private theorem ceilDiv_ten_step (m e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ (ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1) := by
  have hm : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
    exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
  have hpow : (0 : ℝ) < (10 : ℝ) ^ e := zpow_pos ten_pos e
  calc
    (m : ℝ) * (10 : ℝ) ^ e ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right hm hpow.le
    _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * (10 : ℝ) ^ (1 : ℤ)) := by
      rw [zpow_one]; ring
    _ = (ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1) := by
      rw [← zpow_add₀ ten_ne e 1]

private theorem mul_ten_step (m e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e = ((m * 10 : ℤ) : ℝ) * (10 : ℝ) ^ (e - 1) := by
  have he : e = (e - 1) + 1 := by ring
  conv_lhs => rw [he, zpow_add₀ ten_ne (e - 1) 1, zpow_one]
  push_cast
  ring

private theorem ceilDiv_nonneg_of_nonneg {m d : ℤ} (hm : 0 ≤ m) (hd : 0 < d) :
    0 ≤ ceilDiv m d := by
  have h := self_le_ceilDiv_mul m hd
  have hlt : -d < ceilDiv m d * d := lt_of_lt_of_le (by linarith) (hm.trans h)
  nlinarith

private theorem upLoop_mem (fuel : ℕ) : ∀ (m e : ℤ) (x : ℝ),
    0 ≤ m → x ≤ (m : ℝ) * (10 : ℝ) ^ e → MemUpper x (upLoop fuel m e) := by
  induction fuel with
  | zero =>
    intro m e x hm hx
    exact ⟨hm, hx⟩
  | succ f ih =>
    intro m e x hm hx
    unfold upLoop
    simp only [bltInt_eq]
    split_ifs with hlt
    · apply ih (m * 10) (e - 1) x (by linarith)
      rwa [← mul_ten_step m e]
    · exact ⟨hm, hx⟩

private theorem downLoop_mem (fuel : ℕ) : ∀ (m e : ℤ) (x : ℝ),
    0 ≤ m → x ≤ (m : ℝ) * (10 : ℝ) ^ e → MemUpper x (downLoop fuel m e) := by
  induction fuel with
  | zero =>
    intro m e x hm hx
    exact ⟨hm, hx⟩
  | succ f ih =>
    intro m e x hm hx
    unfold downLoop
    simp only [bleInt_eq]
    split_ifs with hge
    · apply ih (ceilDiv m 10) (e + 1) x (ceilDiv_nonneg_of_nonneg hm (by norm_num))
      exact hx.trans (ceilDiv_ten_step m e)
    · exact ⟨hm, hx⟩

theorem normPos_mem {x : ℝ} (hx0 : 0 ≤ x) (m e : ℤ) (hx : x ≤ (m : ℝ) * (10 : ℝ) ^ e) :
    MemUpper x (normPos m e) := by
  unfold normPos
  simp only [bleInt_eq, bltInt_eq]
  by_cases hm0 : m ≤ 0
  · simp only [hm0, decide_true, ↓reduceIte]
    have hpow : (0 : ℝ) < (10 : ℝ) ^ e := zpow_pos ten_pos e
    have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have hle0 : (m : ℝ) * (10 : ℝ) ^ e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmR hpow.le
    have hxeq : x = 0 := le_antisymm (hx.trans hle0) hx0
    simp [MemUpper, val, hxeq]
  · have hm_pos : 0 ≤ m := le_of_not_ge hm0
    simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact upLoop_mem 14 m e x hm_pos hx
    · exact downLoop_mem 20 m e x hm_pos hx
    · exact ⟨hm_pos, hx⟩

theorem mul_mem {x y : ℝ} {a b : SciHi} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : MemUpper x a) (hy : MemUpper y b) :
    MemUpper (x * y) (a.mul b) := by
  unfold mul
  simp only [bleInt_eq]
  by_cases hz : decide (a.mant ≤ 0) || decide (b.mant ≤ 0)
  · simp only [hz, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hz
    rcases hz with ha | hb
    · have ha0 : a.mant = 0 := le_antisymm ha hx.1
      have hxa : x ≤ 0 := by simpa [val, ha0] using hx.2
      have hxeq : x = 0 := le_antisymm hxa hx0
      simp [MemUpper, val, hxeq]
    · have hb0 : b.mant = 0 := le_antisymm hb hy.1
      have hyb : y ≤ 0 := by simpa [val, hb0] using hy.2
      have hyeq : y = 0 := le_antisymm hyb hy0
      simp [MemUpper, val, hyeq]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hxy : x * y ≤ a.val * b.val := mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)
    have hprod_eq : a.val * b.val = ((a.mant * b.mant : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) := by
      unfold val
      rw [zpow_add₀ ten_ne]
      push_cast
      ring
    let m := ceilDiv (a.mant * b.mant) SCALE
    have hm_nonneg : 0 ≤ m := ceilDiv_nonneg_of_nonneg (mul_nonneg hx.1 hy.1) SCALE_pos
    have hm_step : ((a.mant * b.mant : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10) ≤
        (m : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 10) := by
      have hcd : ((a.mant * b.mant : ℤ) : ℝ) ≤ (m : ℝ) * (SCALE : ℝ) := by
        exact_mod_cast self_le_ceilDiv_mul (a.mant * b.mant) SCALE_pos
      have hS10 : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℤ) := by
        rw [SCALE_eq_pow]
        norm_num
      have hpow : (0 : ℝ) < (10 : ℝ) ^ (a.exp10 + b.exp10) := zpow_pos ten_pos _
      calc
        ((a.mant * b.mant : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10)
            ≤ ((m : ℝ) * (SCALE : ℝ)) * (10 : ℝ) ^ (a.exp10 + b.exp10) :=
          mul_le_mul_of_nonneg_right hcd hpow.le
        _ = (m : ℝ) * ((10 : ℝ) ^ (a.exp10 + b.exp10) * (10 : ℝ) ^ (10 : ℤ)) := by
          rw [hS10]; ring
        _ = (m : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 10) := by
          rw [← zpow_add₀ ten_ne]
    have hbase : x * y ≤ (m : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 10) :=
      hxy.trans (hprod_eq ▸ hm_step)
    split_ifs with hhi
    · refine ⟨ceilDiv_nonneg_of_nonneg hm_nonneg (by norm_num), ?_⟩
      dsimp only [val]
      have he : a.exp10 + b.exp10 + 11 = (a.exp10 + b.exp10 + 10) + 1 := by ring
      rw [he]
      exact hbase.trans (ceilDiv_ten_step m _)
    · exact ⟨hm_nonneg, hbase⟩

theorem toScaleHi_mem {x : ℝ} {a : SciHi} {r : ℤ}
    (hx : MemUpper x a) (hconv : a.toScaleHi = some r) :
    x ≤ (r : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  have hS10 : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℤ) := by rw [SCALE_eq_pow]; norm_num
  unfold toScaleHi at hconv
  simp only [bleInt_eq, nat_ble_eq_decide, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.cast_ofNat] at hconv
  by_cases hm0 : a.mant ≤ 0
  · simp only [hm0, decide_true, ↓reduceIte, Option.some.injEq] at hconv
    subst hconv
    have ha0 : a.mant = 0 := le_antisymm hm0 hx.1
    have hxa : x ≤ 0 := by simpa [val, ha0] using hx.2
    simpa using hxa
  · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte] at hconv
    by_cases hsh : 0 ≤ a.exp10 + 10
    · simp only [hsh, decide_true, ↓reduceIte] at hconv
      split_ifs at hconv with hs4
      simp only [Option.some.injEq] at hconv
      subst hconv
      rw [le_div_iff₀ hS]
      have hnat : ((a.exp10 + 10).toNat : ℤ) = a.exp10 + 10 := Int.toNat_of_nonneg hsh
      have hval : a.val * (SCALE : ℝ) = (a.mant : ℝ) * (10 : ℝ) ^ ((a.exp10 + 10).toNat) := by
        unfold val
        conv_lhs => rw [hS10, mul_assoc, ← zpow_add₀ ten_ne, ← hnat, zpow_natCast]
      calc
        x * (SCALE : ℝ) ≤ a.val * (SCALE : ℝ) := mul_le_mul_of_nonneg_right hx.2 hS.le
        _ = ((a.mant * (10 : ℤ) ^ (a.exp10 + 10).toNat : ℤ) : ℝ) := by
          rw [hval]
          push_cast
          rfl
    · simp only [hsh, decide_false, Bool.false_eq_true, ↓reduceIte] at hconv
      have hneg_pos : 0 ≤ -(a.exp10 + 10) := by omega
      let neg := (-(a.exp10 + 10)).toNat
      have hnat : (neg : ℤ) = -(a.exp10 + 10) := Int.toNat_of_nonneg hneg_pos
      have hexp : a.exp10 = -10 - (neg : ℤ) := by omega
      rw [le_div_iff₀ hS]
      have hval : a.val * (SCALE : ℝ) = (a.mant : ℝ) / ((10 : ℝ) ^ neg) := by
        unfold val
        rw [hS10, mul_assoc, ← zpow_add₀ ten_ne, hexp]
        have hsub : (-10 - (neg : ℤ)) + 10 = -(neg : ℤ) := by ring
        rw [hsub, zpow_neg, zpow_natCast, div_eq_mul_inv]
      by_cases h12 : 12 ≤ neg
      · simp only [neg, h12, decide_true, ↓reduceIte] at hconv
        split_ifs at hconv with hm12
        simp only [Option.some.injEq] at hconv
        subst hconv
        have hm12' : a.mant ≤ 1000000000000 := of_decide_eq_true hm12
        have hp_ge : (10 : ℝ) ^ 12 ≤ (10 : ℝ) ^ neg := pow_le_pow_right₀ (by norm_num) h12
        have hmR : (a.mant : ℝ) ≤ (10 : ℝ) ^ 12 := by
          have h12_eq : ((1000000000000 : ℤ) : ℝ) = (10 : ℝ) ^ 12 := by norm_num
          exact h12_eq ▸ (by exact_mod_cast hm12')
        have hdiv1 : (a.mant : ℝ) / ((10 : ℝ) ^ neg) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact hmR.trans hp_ge
        calc
          x * (SCALE : ℝ) ≤ a.val * (SCALE : ℝ) := mul_le_mul_of_nonneg_right hx.2 hS.le
          _ = (a.mant : ℝ) / ((10 : ℝ) ^ neg) := hval
          _ ≤ ((1 : ℤ) : ℝ) := by exact_mod_cast hdiv1
      · simp only [neg, h12, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hconv
        subst hconv
        have hpZ : (0 : ℤ) < (10 : ℤ) ^ neg := pow_pos (by norm_num) neg
        have hcd := le_ceilDiv_real a.mant hpZ
        have hpR : (((10 : ℤ) ^ neg : ℤ) : ℝ) = (10 : ℝ) ^ neg := by push_cast; rfl
        rw [hpR] at hcd
        calc
          x * (SCALE : ℝ) ≤ a.val * (SCALE : ℝ) := mul_le_mul_of_nonneg_right hx.2 hS.le
          _ = (a.mant : ℝ) / ((10 : ℝ) ^ neg) := hval
          _ ≤ ((ceilDiv a.mant ((10 : ℤ) ^ neg) : ℤ) : ℝ) := hcd

end SciHi

/-! ## Dyadic Rational `exp` & `log` Enclosures and `[42.83, 922]` Endpoint Bridge -/

theorem exp_lower_of_dyadic {x b : ℝ} (k n : ℕ) (hk : 0 < k) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hsum : b ≤ ∑ i ∈ Finset.range n, (x / (k : ℝ)) ^ i / (i.factorial : ℝ)) :
    b ^ k ≤ Real.exp x := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hstep : b ≤ Real.exp (x / (k : ℝ)) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (div_nonneg hx hkR.le) n)
  have hpow := pow_le_pow_left₀ hb hstep k
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (k : ℝ) * (x / (k : ℝ)) = x := by field_simp [hkR.ne']
  rwa [hmul] at hpow

theorem exp_upper_of_dyadic {x u : ℝ} (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (habs : |x / (k : ℝ)| ≤ 1)
    (hub : (∑ m ∈ Finset.range n, (x / (k : ℝ)) ^ m / (m.factorial : ℝ)) +
      |x / (k : ℝ)| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤ u) :
    Real.exp x ≤ u ^ k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbnd := Real.exp_bound habs hn
  have hle : Real.exp (x / (k : ℝ)) ≤ u := by
    linarith [(abs_sub_le_iff.mp hbnd).1]
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hle k
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (k : ℝ) * (x / (k : ℝ)) = x := by field_simp [hkR.ne']
  rwa [hmul] at hpow

/-- Lower endpoint bridge: `Real.exp (4283 / 100) < 4 * 10 ^ 18`. -/
theorem exp_42p83_lt_4e18 : Real.exp (4283 / 100 : ℝ) < (4 * 10 ^ 18 : ℝ) := by
  have hstep : Real.exp (4283 / 100 : ℝ) ≤ (195272 / 100000 : ℝ) ^ 64 := by
    apply exp_upper_of_dyadic 64 10 (by decide) (by decide)
    · rw [abs_of_nonneg (by norm_num)]
      norm_num
    · rw [abs_of_nonneg (by norm_num)]
      norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_le_of_lt hstep (by norm_num)

/-- Upper endpoint bridge for Track 2 (`X_tail = 10 ^ 400`): `(10 : ℝ) ^ 400 < Real.exp 922`. -/
theorem ten_pow_400_lt_exp_922 : (10 : ℝ) ^ 400 < Real.exp 922 := by
  have hbase : (10024 : ℝ) / 1000 ≤ Real.exp (922 / 400 : ℝ) := by
    have h1 := exp_lower_of_dyadic (x := (922 / 400 : ℝ)) (b := (10024 / 1000 : ℝ))
      1 16 (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    simpa only [pow_one] using h1
  have hlt : (10 : ℝ) < Real.exp (922 / 400 : ℝ) := lt_of_lt_of_le (by norm_num) hbase
  have hlog : Real.log 10 < 922 / 400 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
  have hmul : ((400 : ℕ) : ℝ) * Real.log 10 < 922 := by
    have hc : ((400 : ℕ) : ℝ) = 400 := by norm_num
    rw [hc]
    linarith
  have h10 : (10 : ℝ) ^ (400 : ℕ) = Real.exp (((400 : ℕ) : ℝ) * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  change (10 : ℝ) ^ (400 : ℕ) < Real.exp 922
  rw [h10]
  exact Real.exp_lt_exp.mpr hmul

/-- Integer-to-log lower bridge: `4 * 10 ^ 18 ≤ N → 4283 / 100 ≤ Real.log N`. -/
theorem log_ge_42p83_of_ge_4e18 {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    (4283 / 100 : ℝ) ≤ Real.log (N : ℝ) := by
  have hNR : (4 * 10 ^ 18 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) hNR
  rw [Real.le_log_iff_exp_le hpos]
  exact exp_42p83_lt_4e18.le.trans hNR

/-- Integer-to-log upper bridge: `0 < N → N ≤ 10 ^ 400 → Real.log N ≤ 922`. -/
theorem log_le_922_of_le_1e400 {N : ℕ} (hpos : 0 < N) (hN : N ≤ 10 ^ 400) :
    Real.log (N : ℝ) ≤ 922 := by
  have hposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos
  have hNR : (N : ℝ) ≤ (10 : ℝ) ^ 400 := by exact_mod_cast hN
  rw [Real.log_le_iff_le_exp hposR]
  exact hNR.trans ten_pow_400_lt_exp_922.le

end BuchstabSwitchingK2.FiniteSlabs
