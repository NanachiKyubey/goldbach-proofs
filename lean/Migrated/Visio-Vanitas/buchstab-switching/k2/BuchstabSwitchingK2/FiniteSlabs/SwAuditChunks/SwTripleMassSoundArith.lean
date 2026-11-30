import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Sound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundArith
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundHarmonics
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Switched Triple-Mass Arithmetic, Abel Summation, Missing-Prime & Tiling Soundness
(`SwTripleMassSoundArith.lean`)

Layer 1 of the 4-module `SwTripleMassSound` stack:
1. Pure-`Nat` GMP `SW18` outward arithmetic (`mulLoN`, `mulHiN`, `ceilDivN`, `divHiN`,
   `absDiffN`, `ceilDivS`, `floorDivS`, `mulLo18S`, `mulHi18S`, `IntIv.*`) and `expPosLo18`/`expPosHi18`.
2. `fastLogRatioLo18`/`fastLogRatioHi18` (`log(k / (k - 1))`) and `sumInv128GroupNat`.
3. `abelDeltaHi18`/`abelDeltaFromPre18` and discrete Abel summation bounds
   (`abel_sum_mono_inc_sub_le`, `abel_sum_mono_dec_le`, `abel_sum_unimodal_le`, `abel_sum_tv_le`).
4. `checkMissConsec_tm_sound` and `checkCellTiling_sound` (`switchedTripleSum ≤ ∑ groups`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open scoped BigOperators Classical
open BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. Pure-`Nat` GMP `SW18` Arithmetic & `IntIv` Outward Bounds -/

theorem S18N_eq_SW18 : (S18N : ℤ) = SW18 := by decide
theorem S18N_pos : 0 < S18N := by decide
theorem S18N_real_eq : (S18N : ℝ) = (SW18 : ℝ) := by exact_mod_cast S18N_eq_SW18
theorem S18N_real_pos : (0 : ℝ) < (S18N : ℝ) := by rw [S18N_real_eq]; exact SW18_real_pos

theorem floorDivN_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_ceilDivN (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivN a b : ℝ) := by
  unfold ceilDivN
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdm
    lia
  exact_mod_cast h1

theorem mulLoN_le_exact (a b : ℕ) :
    (mulLoN a b : ℝ) / (S18N : ℝ) ≤ ((a : ℝ) / (S18N : ℝ)) * ((b : ℝ) / (S18N : ℝ)) := by
  unfold mulLoN
  have hS := S18N_real_pos
  have h1 := floorDivN_le (a * b) S18N_pos
  have h2 := div_le_div_of_nonneg_right h1 hS.le
  refine h2.trans_eq ?_
  push_cast; ring

theorem mulLoN_sound {x y : ℝ} {a b : ℕ}
    (ha : (a : ℝ) / (S18N : ℝ) ≤ x) (hb : (b : ℝ) / (S18N : ℝ) ≤ y) :
    (mulLoN a b : ℝ) / (S18N : ℝ) ≤ x * y := by
  refine (mulLoN_le_exact a b).trans ?_
  exact mul_le_mul ha hb (by positivity) ((by positivity : (0 : ℝ) ≤ (a : ℝ) / (S18N : ℝ)).trans ha)

theorem exact_le_mulHiN (a b : ℕ) :
    ((a : ℝ) / (S18N : ℝ)) * ((b : ℝ) / (S18N : ℝ)) ≤ (mulHiN a b : ℝ) / (S18N : ℝ) := by
  unfold mulHiN
  have hS := S18N_real_pos
  have h1 := le_ceilDivN (a * b) S18N_pos
  unfold ceilDivN at h1
  have h2 := div_le_div_of_nonneg_right h1 hS.le
  refine (le_of_eq ?_).trans h2
  push_cast; ring

theorem mulHiN_sound {x y : ℝ} {a b : ℕ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : x ≤ (a : ℝ) / (S18N : ℝ)) (hb : y ≤ (b : ℝ) / (S18N : ℝ)) :
    x * y ≤ (mulHiN a b : ℝ) / (S18N : ℝ) :=
  (mul_le_mul ha hb hy0 (hx0.trans ha)).trans (exact_le_mulHiN a b)

theorem exact_le_divHiN (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a : ℝ) / (S18N : ℝ)) / ((b : ℝ) / (S18N : ℝ)) ≤ (divHiN a b : ℝ) / (S18N : ℝ) := by
  unfold divHiN
  have hS := S18N_real_pos
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1 := le_ceilDivN (a * S18N) hb
  unfold ceilDivN at h1
  have h2 := div_le_div_of_nonneg_right h1 hS.le
  refine (le_of_eq ?_).trans h2
  push_cast; field_simp [hS.ne', hbR.ne']

theorem divHiN_sound {x y : ℝ} {a b : ℕ} (hx0 : 0 ≤ x) (hb : 0 < b)
    (ha : x ≤ (a : ℝ) / (S18N : ℝ)) (hby : (b : ℝ) / (S18N : ℝ) ≤ y) :
    x / y ≤ (divHiN a b : ℝ) / (S18N : ℝ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) / (S18N : ℝ) := div_pos (Nat.cast_pos.mpr hb) S18N_real_pos
  have h1 : x / y ≤ ((a : ℝ) / (S18N : ℝ)) / ((b : ℝ) / (S18N : ℝ)) :=
    (div_le_div_of_nonneg_right ha (hbpos.le.trans hby)).trans
      (div_le_div_of_nonneg_left (hx0.trans ha) hbpos hby)
  exact h1.trans (exact_le_divHiN a hb)

theorem absDiffN_eq (a b : ℕ) :
    |(a : ℝ) / (S18N : ℝ) - (b : ℝ) / (S18N : ℝ)| = (absDiffN a b : ℝ) / (S18N : ℝ) := by
  unfold absDiffN
  have hS := S18N_real_pos
  split_ifs with h
  · have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub h
    rw [hsub, sub_div, abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) hS.le))]
    ring
  · have hlt : b ≤ a := by lia
    have hsub : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hlt
    rw [hsub, sub_div, abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hS.le))]

theorem le_ceilDivS (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) ≤ (ceilDivS x (d : ℤ) : ℝ) := by
  cases x with
  | ofNat a =>
    change ((a : ℕ) : ℝ) / (d : ℝ) ≤ ((ceilDivN a d : ℕ) : ℝ)
    exact le_ceilDivN a hd
  | negSucc a =>
    change (Int.negSucc a : ℝ) / (d : ℝ) ≤ -(((a + 1) / d : ℕ) : ℝ)
    rw [Int.cast_negSucc, div_le_iff₀ (Nat.cast_pos.mpr hd)]
    have h1 : ((a + 1) / d) * d ≤ a + 1 := Nat.div_mul_le_self (a + 1) d
    have h1R : (((a + 1) / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast h1
    push_cast; linarith

theorem floorDivS_le (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (floorDivS x (d : ℤ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  cases x with
  | ofNat a =>
    change ((a / d : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) / (d : ℝ)
    exact floorDivN_le a hd
  | negSucc a =>
    change -((ceilDivN (a + 1) d : ℕ) : ℝ) ≤ (Int.negSucc a : ℝ) / (d : ℝ)
    rw [Int.cast_negSucc, le_div_iff₀ (Nat.cast_pos.mpr hd)]
    have h1 := le_ceilDivN (a + 1) hd
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd)] at h1
    push_cast at h1 ⊢; linarith

theorem exact_le_mulHi18S (a b : ℤ) :
    ((a : ℝ) / (S18N : ℝ)) * ((b : ℝ) / (S18N : ℝ)) ≤ (mulHi18S a b : ℝ) / (S18N : ℝ) := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => simpa [mulHi18S] using exact_le_mulHiN x y
    | negSucc y =>
      simp only [mulHi18S, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, Int.cast_neg]
      have h := mulLoN_le_exact x (y + 1)
      push_cast at h ⊢; simp only [neg_div, mul_neg]; linarith
  | negSucc x =>
    cases b with
    | ofNat y =>
      simp only [mulHi18S, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, Int.cast_neg]
      have h := mulLoN_le_exact (x + 1) y
      push_cast at h ⊢; simp only [neg_div, neg_mul]; linarith
    | negSucc y =>
      simp only [mulHi18S, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc]
      have h := exact_le_mulHiN (x + 1) (y + 1)
      push_cast at h ⊢; simp only [neg_div, mul_neg, neg_mul, neg_neg]; linarith

theorem mulLo18S_le_exact (a b : ℤ) :
    (mulLo18S a b : ℝ) / (S18N : ℝ) ≤ ((a : ℝ) / (S18N : ℝ)) * ((b : ℝ) / (S18N : ℝ)) := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => simpa [mulLo18S] using mulLoN_le_exact x y
    | negSucc y =>
      simp only [mulLo18S, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, Int.cast_neg]
      have h := exact_le_mulHiN x (y + 1)
      push_cast at h ⊢; simp only [neg_div, mul_neg]; linarith
  | negSucc x =>
    cases b with
    | ofNat y =>
      simp only [mulLo18S, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, Int.cast_neg]
      have h := exact_le_mulHiN (x + 1) y
      push_cast at h ⊢; simp only [neg_div, neg_mul]; linarith
    | negSucc y =>
      simp only [mulLo18S, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc]
      have h := mulLoN_le_exact (x + 1) (y + 1)
      push_cast at h ⊢; simp only [neg_div, mul_neg, neg_mul, neg_neg]; linarith

def IntIv.Mem (x : ℝ) (iv : IntIv) : Prop :=
  (iv.lo : ℝ) / (S18N : ℝ) ≤ x ∧ x ≤ (iv.hi : ℝ) / (S18N : ℝ)

theorem IntIv.add_mem {x y : ℝ} {ix iy : IntIv} (hx : ix.Mem x) (hy : iy.Mem y) :
    (ix.add iy).Mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [IntIv.add, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem IntIv.sub_mem {x y : ℝ} {ix iy : IntIv} (hx : ix.Mem x) (hy : iy.Mem y) :
    (ix.sub iy).Mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [IntIv.sub, Int.cast_sub, sub_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem IntIv.scaleNat_mem {x : ℝ} {ix : IntIv} (hx : ix.Mem x) (c : ℕ) :
    (ix.scaleNat c).Mem ((c : ℝ) * x) := by
  refine ⟨?_, ?_⟩ <;> simp only [IntIv.scaleNat, Int.cast_mul, Int.cast_natCast]
  · rw [mul_div_right_comm, mul_comm (a := (ix.lo : ℝ) / (S18N : ℝ))]
    exact mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg c)
  · rw [mul_div_right_comm, mul_comm (a := (ix.hi : ℝ) / (S18N : ℝ))]
    exact mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg c)

private lemma mul_mem_corners {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : min (x * c) (x * d) ≤ x * y ∧ x * y ≤ max (x * c) (x * d) := by
    by_cases hx : 0 ≤ x
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hx),
             (mul_le_mul_of_nonneg_left hy2 hx).trans (le_max_right _ _)⟩
    · have hxn : x ≤ 0 := le_of_not_ge hx
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hxn),
             (mul_le_mul_of_nonpos_left hy1 hxn).trans (le_max_left _ _)⟩
  have hc : min (a * c) (b * c) ≤ x * c ∧ x * c ≤ max (a * c) (b * c) := by
    by_cases hcs : 0 ≤ c
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hcs),
             (mul_le_mul_of_nonneg_right hx2 hcs).trans (le_max_right _ _)⟩
    · have hcn : c ≤ 0 := le_of_not_ge hcs
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hcn),
             (mul_le_mul_of_nonpos_right hx1 hcn).trans (le_max_left _ _)⟩
  have hd : min (a * d) (b * d) ≤ x * d ∧ x * d ≤ max (a * d) (b * d) := by
    by_cases hds : 0 ≤ d
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hds),
             (mul_le_mul_of_nonneg_right hx2 hds).trans (le_max_right _ _)⟩
    · have hdn : d ≤ 0 := le_of_not_ge hds
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hdn),
             (mul_le_mul_of_nonpos_right hx1 hdn).trans (le_max_left _ _)⟩
  refine ⟨le_trans ?_ h1.1, le_trans h1.2 ?_⟩
  · exact le_min (le_trans (min_le_min (min_le_left _ _) (min_le_left _ _)) hc.1)
      (le_trans (min_le_min (min_le_right _ _) (min_le_right _ _)) hd.1)
  · exact max_le (le_trans hc.2 (max_le_max (le_max_left _ _) (le_max_left _ _)))
      (le_trans hd.2 (max_le_max (le_max_right _ _) (le_max_right _ _)))

private lemma int_min_div_le (a b : ℤ) {c : ℝ} (hc : 0 < c) :
    ((min a b : ℤ) : ℝ) / c = min ((a : ℝ) / c) ((b : ℝ) / c) := by
  by_cases h : a ≤ b
  · have hR : (a : ℝ) / c ≤ (b : ℝ) / c := div_le_div_of_nonneg_right (by exact_mod_cast h) hc.le
    rw [min_eq_left h, min_eq_left hR]
  · have h' : b ≤ a := by lia
    have hR : (b : ℝ) / c ≤ (a : ℝ) / c := div_le_div_of_nonneg_right (by exact_mod_cast h') hc.le
    rw [min_eq_right h', min_eq_right hR]

private lemma int_max_div_le (a b : ℤ) {c : ℝ} (hc : 0 < c) :
    ((max a b : ℤ) : ℝ) / c = max ((a : ℝ) / c) ((b : ℝ) / c) := by
  by_cases h : a ≤ b
  · have hR : (a : ℝ) / c ≤ (b : ℝ) / c := div_le_div_of_nonneg_right (by exact_mod_cast h) hc.le
    rw [max_eq_right h, max_eq_right hR]
  · have h' : b ≤ a := by lia
    have hR : (b : ℝ) / c ≤ (a : ℝ) / c := div_le_div_of_nonneg_right (by exact_mod_cast h') hc.le
    rw [max_eq_left h', max_eq_left hR]

theorem IntIv.mul18_mem {x y : ℝ} {ix iy : IntIv} (hx : ix.Mem x) (hy : iy.Mem y) :
    (ix.mul18 iy).Mem (x * y) := by
  rcases ix with ⟨xlo, xhi⟩
  rcases iy with ⟨ylo, yhi⟩
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  dsimp only at hx1 hx2 hy1 hy2
  have hS := S18N_real_pos
  have hgen :
      (((min (min (mulLo18S xlo ylo) (mulLo18S xlo yhi))
             (min (mulLo18S xhi ylo) (mulLo18S xhi yhi)) : ℤ) : ℝ) / (S18N : ℝ) ≤ x * y) ∧
      (x * y ≤ ((max (max (mulHi18S xlo ylo) (mulHi18S xlo yhi))
             (max (mulHi18S xhi ylo) (mulHi18S xhi yhi)) : ℤ) : ℝ) / (S18N : ℝ)) := by
    have hc := mul_mem_corners hx1 hx2 hy1 hy2
    refine ⟨?_, ?_⟩
    · rw [int_min_div_le _ _ hS, int_min_div_le _ _ hS, int_min_div_le _ _ hS]
      exact (min_le_min (min_le_min (mulLo18S_le_exact _ _) (mulLo18S_le_exact _ _))
        (min_le_min (mulLo18S_le_exact _ _) (mulLo18S_le_exact _ _))).trans hc.1
    · rw [int_max_div_le _ _ hS, int_max_div_le _ _ hS, int_max_div_le _ _ hS]
      exact hc.2.trans (max_le_max (max_le_max (exact_le_mulHi18S _ _) (exact_le_mulHi18S _ _))
        (max_le_max (exact_le_mulHi18S _ _) (exact_le_mulHi18S _ _)))
  cases xlo with
  | ofNat xl =>
    cases xhi with
    | ofNat xh =>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hx1 hx2
      have hxl0 : (0 : ℝ) ≤ (xl : ℝ) / (S18N : ℝ) := by positivity
      have hx0 : 0 ≤ x := hxl0.trans hx1
      cases ylo with
      | ofNat yl =>
        cases yhi with
        | ofNat yh =>
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hy1 hy2
          have hy0 : 0 ≤ y := (by positivity : (0 : ℝ) ≤ (yl : ℝ) / (S18N : ℝ)).trans hy1
          exact ⟨mulLoN_sound hx1 hy1, mulHiN_sound hx0 hy0 hx2 hy2⟩
        | negSucc yh =>
          exfalso
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at hy1 hy2
          have h1 : (0 : ℝ) ≤ (yl : ℝ) / (S18N : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((yh + 1 : ℕ) : ℝ) / (S18N : ℝ) := by positivity
          rw [neg_div] at hy2; linarith
      | negSucc yl =>
        cases yhi with
        | ofNat yh =>
          dsimp [IntIv.mul18, IntIv.Mem]
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, Int.cast_neg] at hy1 hy2 ⊢
          rw [neg_div] at hy1 ⊢
          have h1 := exact_le_mulHiN xh (yl + 1)
          have h2 := exact_le_mulHiN xh yh
          have hyl : (0 : ℝ) ≤ ((yl + 1 : ℕ) : ℝ) / (S18N : ℝ) := by positivity
          have hyh : (0 : ℝ) ≤ (yh : ℝ) / (S18N : ℝ) := by positivity
          exact ⟨by nlinarith only [hx0, hx2, hy1, h1, hyl], by nlinarith only [hx0, hx2, hy2, h2, hyh]⟩
        | negSucc yh =>
          dsimp [IntIv.mul18, IntIv.Mem]
          simp only [Int.cast_natCast, Int.cast_negSucc, Int.cast_neg] at hy1 hy2 ⊢
          simp only [neg_div] at hy1 hy2 ⊢
          have h1 := exact_le_mulHiN xh (yl + 1)
          have h2 := mulLoN_le_exact xl (yh + 1)
          have hyh : (0 : ℝ) ≤ ((yh + 1 : ℕ) : ℝ) / (S18N : ℝ) := by positivity
          exact ⟨by nlinarith only [hx0, hx2, hy1, hy2, h1, hyh], by nlinarith only [hx0, hx1, hy2, h2, hyh]⟩
    | negSucc xh =>
      exfalso
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at hx1 hx2
      have h1 : (0 : ℝ) ≤ (xl : ℝ) / (S18N : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((xh + 1 : ℕ) : ℝ) / (S18N : ℝ) := by positivity
      rw [neg_div] at hx2; linarith
  | negSucc xl =>
    cases xhi with
    | ofNat xh => simpa [IntIv.mul18, IntIv.Mem] using hgen
    | negSucc xh =>
      simp only [Int.cast_negSucc] at hx1 hx2
      rw [neg_div] at hx1 hx2
      have hxh : (0 : ℝ) ≤ ((xh + 1 : ℕ) : ℝ) / (S18N : ℝ) := by positivity
      have hx0 : x ≤ 0 := hx2.trans (by linarith)
      cases ylo with
      | ofNat yl =>
        cases yhi with
        | ofNat yh =>
          dsimp [IntIv.mul18, IntIv.Mem]
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_neg] at hy1 hy2 ⊢
          simp only [neg_div]
          have h1 := exact_le_mulHiN (xl + 1) yh
          have h2 := mulLoN_le_exact (xh + 1) yl
          have hyl : (0 : ℝ) ≤ (yl : ℝ) / (S18N : ℝ) := by positivity
          exact ⟨by nlinarith only [hx0, hx1, hy1, hy2, h1, hyl], by nlinarith only [hx0, hx2, hy1, h2, hyl]⟩
        | negSucc yh =>
          exfalso
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc] at hy1 hy2
          have h1 : (0 : ℝ) ≤ (yl : ℝ) / (S18N : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((yh + 1 : ℕ) : ℝ) / (S18N : ℝ) := by positivity
          rw [neg_div] at hy2; linarith
      | negSucc yl =>
        cases yhi with
        | ofNat yh =>
          dsimp [IntIv.mul18, IntIv.Mem]
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, Int.cast_neg] at hy1 hy2 ⊢
          rw [neg_div] at hy1 ⊢
          have h1 := exact_le_mulHiN (xl + 1) yh
          have h2 := exact_le_mulHiN (xl + 1) (yl + 1)
          have hxl : (0 : ℝ) ≤ ((xl + 1 : ℕ) : ℝ) / (S18N : ℝ) := by positivity
          have hyh : (0 : ℝ) ≤ (yh : ℝ) / (S18N : ℝ) := by positivity
          have hyl : (0 : ℝ) ≤ ((yl + 1 : ℕ) : ℝ) / (S18N : ℝ) := by positivity
          exact ⟨by nlinarith only [hx0, hx1, hy2, h1, hxl, hyh], by nlinarith only [hx0, hx1, hy1, h2, hxl, hyl]⟩
        | negSucc yh =>
          dsimp [IntIv.mul18, IntIv.Mem]
          simp only [Int.cast_natCast, Int.cast_negSucc] at hy1 hy2 ⊢
          rw [neg_div] at hy1 hy2
          have h1 := mulLoN_le_exact (xh + 1) (yh + 1)
          have h2 := exact_le_mulHiN (xl + 1) (yl + 1)
          have hyh : (0 : ℝ) ≤ ((yh + 1 : ℕ) : ℝ) / (S18N : ℝ) := by positivity
          exact ⟨by nlinarith only [hx0, hx2, hy2, h1, hxh, hyh], by nlinarith only [hx0, hx1, hy1, hy2, h2, hyh]⟩

/-! ### Exponent Range Helpers & `expPosLo18` / `expPosHi18` Soundness -/

private lemma swDownFloor_exp_le (f : ℕ) (m e : ℤ) :
    e ≤ (swDownFloor f m e).2 ∧ (swDownFloor f m e).2 ≤ e + f := by
  induction f generalizing m e with
  | zero => simp [swDownFloor]
  | succ f ih =>
    unfold swDownFloor
    split_ifs
    · have h := ih (m / 10) (e + 1); lia
    · lia

private lemma swDownCeil_exp_le (f : ℕ) (m e : ℤ) :
    e ≤ (swDownCeil f m e).2 ∧ (swDownCeil f m e).2 ≤ e + f := by
  induction f generalizing m e with
  | zero => simp [swDownCeil]
  | succ f ih =>
    unfold swDownCeil
    split_ifs
    · have h := ih (ceilDiv m 10) (e + 1); lia
    · lia

private lemma swSquareLo_exp_bounds (k : ℕ) (m e : ℤ) :
    e * (2 : ℤ) ^ k ≤ (swSquareLo k m e).2 ∧
    (swSquareLo k m e).2 ≤ (e + 64) * (2 : ℤ) ^ k := by
  induction k generalizing m e with
  | zero => simp [swSquareLo]
  | succ k ih =>
    unfold swSquareLo
    set p := swDownFloor 64 (m * m) (2 * e)
    have hp := swDownFloor_exp_le 64 (m * m) (2 * e)
    have hk := ih p.1 p.2
    have h2 : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    constructor
    · calc e * (2 : ℤ) ^ (k + 1) = (2 * e) * (2 : ℤ) ^ k := by ring
        _ ≤ p.2 * (2 : ℤ) ^ k := mul_le_mul_of_nonneg_right hp.1 h2.le
        _ ≤ (swSquareLo k p.1 p.2).2 := hk.1
    · calc (swSquareLo k p.1 p.2).2 ≤ (p.2 + 64) * (2 : ℤ) ^ k := hk.2
        _ ≤ (2 * e + 128) * (2 : ℤ) ^ k := mul_le_mul_of_nonneg_right (by lia) h2.le
        _ = (e + 64) * (2 : ℤ) ^ (k + 1) := by ring

private lemma swSquareHi_exp_bounds (k : ℕ) (m e : ℤ) :
    e * (2 : ℤ) ^ k ≤ (swSquareHi k m e).2 ∧
    (swSquareHi k m e).2 ≤ (e + 64) * (2 : ℤ) ^ k := by
  induction k generalizing m e with
  | zero => simp [swSquareHi]
  | succ k ih =>
    unfold swSquareHi
    set p := swDownCeil 64 (m * m) (2 * e)
    have hp := swDownCeil_exp_le 64 (m * m) (2 * e)
    have hk := ih p.1 p.2
    have h2 : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    constructor
    · calc e * (2 : ℤ) ^ (k + 1) = (2 * e) * (2 : ℤ) ^ k := by ring
        _ ≤ p.2 * (2 : ℤ) ^ k := mul_le_mul_of_nonneg_right hp.1 h2.le
        _ ≤ (swSquareHi k p.1 p.2).2 := hk.1
    · calc (swSquareHi k p.1 p.2).2 ≤ (p.2 + 64) * (2 : ℤ) ^ k := hk.2
        _ ≤ (2 * e + 128) * (2 : ℤ) ^ k := mul_le_mul_of_nonneg_right (by lia) h2.le
        _ = (e + 64) * (2 : ℤ) ^ (k + 1) := by ring

private lemma swExpHalvings_le (f : ℕ) :
    ∀ (num den2k k r : ℕ), r ≤ f → 16 * num ≤ den2k * 2 ^ r →
      swExpHalvings f num den2k k ≤ k + r := by
  induction f with
  | zero => intro _ _ _ _ _ _; simp [swExpHalvings]
  | succ f ih =>
    intro num den2k k r hr hle
    unfold swExpHalvings
    by_cases h0 : 16 * num ≤ den2k
    · have hb : Nat.ble (16 * num) den2k = true := Nat.ble_eq.mpr h0
      simp only [hb, ↓reduceIte]; lia
    · have hb : Nat.ble (16 * num) den2k = false := by
        cases h : Nat.ble (16 * num) den2k with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h) h0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hr1 : 1 ≤ r := by
        by_contra h
        have hr0 : r = 0 := by lia
        subst hr0; simp at hle; exact h0 hle
      have hstep : 16 * num ≤ (2 * den2k) * 2 ^ (r - 1) := by
        have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by lia, pow_succ']
        rw [hpow] at hle; linarith
      have hrec := ih num (2 * den2k) (k + 1) (r - 1) (by lia) hstep
      lia

private lemma swExpPosLo20_exp_bd {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30) :
    -(2 ^ 60 : ℤ) < (swExpPosLo20 num den).2 ∧ (swExpPosLo20 num den).2 < 2 ^ 60 := by
  unfold swExpPosLo20
  simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
  by_cases hnum : num = 0
  · subst hnum; simp
  · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
    set k := swExpHalvings 64 num den 0
    have hk : k ≤ 30 := by simpa using swExpHalvings_le 64 num den 0 30 (by decide) hsmall
    have h2k : (2 : ℤ) ^ k ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) hk
    have hsq := swSquareLo_exp_bounds k (swExpTaylorLo 16 1 num (den * 2 ^ k) SW_PREC SW_PREC : ℤ) (-22)
    constructor
    · have h1 : (-22 : ℤ) * 2 ^ 30 ≤ (-22) * (2 : ℤ) ^ k := by nlinarith
      have h2 : -(2 ^ 60 : ℤ) < (-22 : ℤ) * 2 ^ 30 := by decide
      lia
    · have h1 : (42 : ℤ) * (2 : ℤ) ^ k ≤ 42 * 2 ^ 30 := by nlinarith
      have h2 : (42 : ℤ) * 2 ^ 30 < 2 ^ 60 := by decide
      lia

theorem expPosLo18_tm_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30) :
    0 ≤ expPosLo18 num den ∧
    (expPosLo18 num den : ℝ) / (SW18 : ℝ) ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold expPosLo18
  have hexp := swExpPosLo20_sound num hden
  have he_bd := swExpPosLo20_exp_bd hden hsmall
  generalize swExpPosLo20 num den = r at hexp he_bd ⊢
  rcases r with ⟨m, e⟩
  dsimp only at hexp he_bd ⊢
  rcases hexp with ⟨hm_pos, hexp_le⟩
  have h10_ne : (10 : ℝ) ≠ 0 := by norm_num
  by_cases hs : 0 ≤ e + 18
  · simp only [bleInt_eq, decide_eq_true hs, ↓reduceIte]
    have hlt : (e + 18).toNat < 2 ^ 64 := by lia
    have hpow_pos := swPow10Int_pos hlt
    have hpow := swPow10Int_real hlt
    have hsh_eq : ((e + 18).toNat : ℤ) = e + 18 := Int.toNat_of_nonneg hs
    refine ⟨mul_nonneg hm_pos.le hpow_pos.le, ?_⟩
    refine le_trans (le_of_eq ?_) hexp_le
    push_cast; rw [hpow, SW18_real_eq_pow]
    have h10 : (10 : ℝ) ^ e = (10 : ℝ) ^ (e + 18).toNat / (10 : ℝ) ^ (18 : ℕ) := by
      rw [← zpow_natCast (10 : ℝ) (e + 18).toNat, hsh_eq, ← zpow_natCast (10 : ℝ) 18,
          ← zpow_sub₀ h10_ne]; congr 1; lia
    rw [h10]; ring
  · simp only [bleInt_eq, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
    have hlt : (-(e + 18)).toNat < 2 ^ 64 := by lia
    have hpow_pos := swPow10Int_pos hlt
    have hpow := swPow10Int_real hlt
    have hsh_eq : ((-(e + 18)).toNat : ℤ) = -(e + 18) := Int.toNat_of_nonneg (by lia)
    have hnn : 0 ≤ m / swPow10Int (-(e + 18)).toNat := Int.ediv_nonneg hm_pos.le hpow_pos.le
    refine ⟨hnn, ?_⟩
    have hdiv_le : ((m / swPow10Int (-(e + 18)).toNat : ℤ) : ℝ) ≤ (m : ℝ) / (swPow10Int (-(e + 18)).toNat : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hpow_pos)]
      have hmul : (m / swPow10Int (-(e + 18)).toNat) * swPow10Int (-(e + 18)).toNat ≤ m := by
        have hdm := Int.mul_ediv_add_emod m (swPow10Int (-(e + 18)).toNat)
        have hmod := Int.emod_nonneg m hpow_pos.ne'
        rw [mul_comm] at hdm; lia
      exact_mod_cast hmul
    have h10 : (10 : ℝ) ^ e = ((10 : ℝ) ^ (-(e + 18)).toNat)⁻¹ / (10 : ℝ) ^ (18 : ℕ) := by
      rw [← zpow_natCast (10 : ℝ) (-(e + 18)).toNat, ← zpow_neg, hsh_eq,
          ← zpow_natCast (10 : ℝ) 18, ← zpow_sub₀ h10_ne]; congr 1; lia
    calc ((m / swPow10Int (-(e + 18)).toNat : ℤ) : ℝ) / (SW18 : ℝ)
        ≤ ((m : ℝ) / (swPow10Int (-(e + 18)).toNat : ℝ)) / (SW18 : ℝ) :=
          div_le_div_of_nonneg_right hdiv_le SW18_real_pos.le
      _ = (m : ℝ) * (10 : ℝ) ^ e := by rw [SW18_real_eq_pow, hpow, h10]; ring
      _ ≤ Real.exp ((num : ℝ) / (den : ℝ)) := hexp_le

theorem expPosHi18_tm_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30) :
    0 ≤ expPosHi18 num den ∧
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ (expPosHi18 num den : ℝ) / (SW18 : ℝ) := by
  have h64 : 16 * num ≤ den * 2 ^ 64 := hsmall.trans (Nat.mul_le_mul_left den (by decide))
  have he_bd : (expPosHi20 num den).2 < 2 ^ 60 ∧ -(2 ^ 60 : ℤ) < (expPosHi20 num den).2 := by
    unfold expPosHi20
    simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
    by_cases hnum : num = 0
    · subst hnum; simp
    · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
      set k := swExpHalvings 64 num den 0
      have hk : k ≤ 30 := by simpa using swExpHalvings_le 64 num den 0 30 (by decide) hsmall
      have h2k : (2 : ℤ) ^ k ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) hk
      set p := swExpTaylorHi 16 1 num (den * 2 ^ k) SW_PREC SW_PREC
      set rem := swCeilDivN (p.1 * num * 18) (den * 2 ^ k * 17 * 17)
      have hsq := swSquareHi_exp_bounds k ((p.2 + rem : ℕ) : ℤ) (-22)
      constructor
      · have h1 : (42 : ℤ) * (2 : ℤ) ^ k ≤ 42 * 2 ^ 30 := by nlinarith
        have h2 : (42 : ℤ) * 2 ^ 30 < 2 ^ 60 := by decide
        lia
      · have h1 : (-22 : ℤ) * 2 ^ 30 ≤ (-22) * (2 : ℤ) ^ k := by nlinarith
        have h2 : -(2 ^ 60 : ℤ) < (-22 : ℤ) * 2 ^ 30 := by decide
        lia
  have hle := expPosHi18_sound hden h64 he_bd
  have hnn : 0 ≤ expPosHi18 num den := by
    have hpos : (0 : ℝ) < (expPosHi18 num den : ℝ) / (SW18 : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hle
    have hpos' : (0 : ℝ) < (expPosHi18 num den : ℝ) := by
      have := mul_pos hpos SW18_real_pos
      rwa [div_mul_cancel₀ _ SW18_real_pos.ne'] at this
    exact_mod_cast hpos'.le
  exact ⟨hnn, hle⟩

/-! ## 2. Fast Log Ratio (`fastLogRatioLo18`/`Hi18`) & `sumInv128GroupNat` -/

private lemma hasDerivAt_deg5_log {u : ℝ} (hu1 : u < 1) :
    HasDerivAt
      (fun x : ℝ => x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / (5 * (1 - x)) + Real.log (1 - x))
      (u ^ 5 / (5 * (1 - u) ^ 2)) u := by
  have h1u : 1 - u ≠ 0 := by linarith
  have h5 : 5 * (1 - u) ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id' u
  have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * u / 2) u := by
    simpa using (hasDerivAt_pow 2 u).div_const 2
  have hd3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (3 * u ^ 2 / 3) u := by
    simpa using (hasDerivAt_pow 3 u).div_const 3
  have hd4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (4 * u ^ 3 / 4) u := by
    simpa using (hasDerivAt_pow 4 u).div_const 4
  have h1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)
    rwa [zero_sub] at h
  have hden : HasDerivAt (fun x : ℝ => 5 * (1 - x)) (-5) u := by
    have h := h1m.const_mul 5
    rwa [show (5 : ℝ) * (-1) = -5 by ring] at h
  have hd5 : HasDerivAt (fun x : ℝ => x ^ 5 / (5 * (1 - x)))
      ((5 * u ^ 4 * (5 * (1 - u)) - u ^ 5 * (-5)) / (5 * (1 - u)) ^ 2) u := by
    have h := (hasDerivAt_pow 5 u).div hden h5
    rwa [show ((5 : ℕ) : ℝ) * u ^ (5 - 1) = 5 * u ^ 4 by norm_num] at h
  have hdl : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := h1m.log h1u
  have hsum := ((((hd1.add hd2).add hd3).add hd4).add hd5).add hdl
  have heq : 1 + 2 * u / 2 + 3 * u ^ 2 / 3 + 4 * u ^ 3 / 4 +
      (5 * u ^ 4 * (5 * (1 - u)) - u ^ 5 * (-5)) / (5 * (1 - u)) ^ 2 + -1 / (1 - u) =
      u ^ 5 / (5 * (1 - u) ^ 2) := by
    field_simp [h1u]; ring
  rw [← heq]
  exact hsum

private lemma neg_log_one_sub_le_deg5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -Real.log (1 - t) ≤ t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / (5 * (1 - t)) := by
  let h : ℝ → ℝ := fun u =>
    u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / (5 * (1 - u)) + Real.log (1 - u)
  have h0 : h 0 = 0 := by simp [h]
  have hmono : MonotoneOn h (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro u hu
      exact (hasDerivAt_deg5_log hu.2).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      exact (hasDerivAt_deg5_log hu.2).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hasDerivAt_deg5_log hu.2).deriv]
      have hu0 : 0 ≤ u := hu.1.le
      positivity
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  rw [h0] at hge
  dsimp [h] at hge
  linarith

theorem fastLogRatioLo18_sound {k : ℕ} (hk : 2 ≤ k) :
    (fastLogRatioLo18 k : ℝ) / (S18N : ℝ) ≤ Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  have hk_not : ¬ k ≤ 1 := by lia
  unfold fastLogRatioLo18
  simp only [hk_not, ↓reduceIte]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by lia)
  set t : ℝ := 1 / (k : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one hk_pos]; exact_mod_cast (show 1 < k by lia)
  have h1mt : 1 - t = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by lia)
    rw [hksub]; dsimp [t]; field_simp [hk_pos.ne']
  have hlog : Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) = -Real.log (1 - t) := by
    rw [h1mt, ← Real.log_inv, inv_div]
  rw [hlog]
  have hps := partial_sum_le_neg_log_one_sub 4 ht0 ht1
  have hIcc : ∑ j ∈ Finset.Icc (1 : ℕ) 4, t ^ j / (j : ℝ) = t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 := by
    rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num; ring
  rw [hIcc] at hps
  have hS := S18N_real_pos
  have hf1 : ((S18N / k : ℕ) : ℝ) / (S18N : ℝ) ≤ t := by
    have h := div_le_div_of_nonneg_right (floorDivN_le S18N (by lia : 0 < k)) hS.le
    refine h.trans_eq ?_; dsimp [t]; field_simp [hS.ne', hk_pos.ne']
  have hf2 : ((S18N / (2 * (k * k)) : ℕ) : ℝ) / (S18N : ℝ) ≤ t ^ 2 / 2 := by
    have h := div_le_div_of_nonneg_right (floorDivN_le S18N (by nlinarith : 0 < 2 * (k * k))) hS.le
    refine h.trans_eq ?_; dsimp [t]; push_cast; field_simp [hS.ne', hk_pos.ne']
  have hf3 : ((S18N / (3 * (k * k * k)) : ℕ) : ℝ) / (S18N : ℝ) ≤ t ^ 3 / 3 := by
    have h := div_le_div_of_nonneg_right (floorDivN_le S18N (by positivity : 0 < 3 * (k * k * k))) hS.le
    refine h.trans_eq ?_; dsimp [t]; push_cast; field_simp [hS.ne', hk_pos.ne']
  have hf4 : ((S18N / (4 * (k * k * (k * k))) : ℕ) : ℝ) / (S18N : ℝ) ≤ t ^ 4 / 4 := by
    have h := div_le_div_of_nonneg_right (floorDivN_le S18N (by positivity : 0 < 4 * (k * k * (k * k)))) hS.le
    refine h.trans_eq ?_; dsimp [t]; push_cast; field_simp [hS.ne', hk_pos.ne']
  push_cast
  simp only [add_div]
  linarith

theorem fastLogRatioHi18_sound {k : ℕ} (hk : 2 ≤ k) :
    Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (fastLogRatioHi18 k : ℝ) / (S18N : ℝ) := by
  have hk_not : ¬ k ≤ 1 := by lia
  unfold fastLogRatioHi18
  simp only [hk_not, ↓reduceIte]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by lia)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by lia)
  set t : ℝ := 1 / (k : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one hk_pos]; exact_mod_cast (show 1 < k by lia)
  have h1mt : 1 - t = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by lia)
    rw [hksub]; dsimp [t]; field_simp [hk_pos.ne']
  have hlog : Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) = -Real.log (1 - t) := by
    rw [h1mt, ← Real.log_inv, inv_div]
  rw [hlog]
  have hup := neg_log_one_sub_le_deg5 ht0 ht1
  have hS := S18N_real_pos
  have hc1 : t ≤ (ceilDivN S18N k : ℝ) / (S18N : ℝ) := by
    have h := div_le_div_of_nonneg_right (le_ceilDivN S18N (by lia : 0 < k)) hS.le
    refine (le_of_eq ?_).trans h; dsimp [t]; field_simp [hS.ne', hk_pos.ne']
  have hc2 : t ^ 2 / 2 ≤ (ceilDivN S18N (2 * (k * k)) : ℝ) / (S18N : ℝ) := by
    have h := div_le_div_of_nonneg_right (le_ceilDivN S18N (by positivity : 0 < 2 * (k * k))) hS.le
    refine (le_of_eq ?_).trans h; dsimp [t]; push_cast; field_simp [hS.ne', hk_pos.ne']
  have hc3 : t ^ 3 / 3 ≤ (ceilDivN S18N (3 * (k * k * k)) : ℝ) / (S18N : ℝ) := by
    have h := div_le_div_of_nonneg_right (le_ceilDivN S18N (by positivity : 0 < 3 * (k * k * k))) hS.le
    refine (le_of_eq ?_).trans h; dsimp [t]; push_cast; field_simp [hS.ne', hk_pos.ne']
  have hc4 : t ^ 4 / 4 ≤ (ceilDivN S18N (4 * (k * k * (k * k))) : ℝ) / (S18N : ℝ) := by
    have h := div_le_div_of_nonneg_right (le_ceilDivN S18N (by positivity : 0 < 4 * (k * k * (k * k)))) hS.le
    refine (le_of_eq ?_).trans h; dsimp [t]; push_cast; field_simp [hS.ne', hk_pos.ne']
  have hc5 : t ^ 5 / (5 * (1 - t)) ≤ (ceilDivN S18N (5 * (k * k * (k * k)) * (k - 1)) : ℝ) / (S18N : ℝ) := by
    have h := div_le_div_of_nonneg_right (le_ceilDivN S18N (by
      have : 0 < k - 1 := by lia
      positivity : 0 < 5 * (k * k * (k * k)) * (k - 1))) hS.le
    refine (le_of_eq ?_).trans h
    rw [h1mt]; dsimp [t]; push_cast; field_simp [hS.ne', hk_pos.ne', hk1_pos.ne']
  push_cast
  simp only [add_div]
  linarith

theorem inv128Val_nonneg {k : ℕ} (h1 : 513 ≤ k) (h2 : k ≤ 2432) : 0 ≤ inv128Val k := by
  have hv := inv128Val_valid h1 h2
  have hsum_nn : 0 ≤ ∑ p ∈ swBinPrimes 128 k, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => by positivity
  have hdiv_nn : (0 : ℝ) ≤ (inv128Val k : ℝ) / (SW18 : ℝ) := hsum_nn.trans hv
  have hR : (0 : ℝ) ≤ (inv128Val k : ℝ) := by
    have := mul_nonneg hdiv_nn SW18_real_pos.le
    rwa [div_mul_cancel₀ _ SW18_real_pos.ne'] at this
  exact_mod_cast hR

theorem sumInv128GroupNat_cast_eq :
    ∀ (n base acc : ℕ), 513 ≤ base → base + n ≤ 2433 →
      (sumInv128GroupNat inv128Val base n acc : ℤ) = sumInv128Group inv128Val base n (acc : ℤ)
  | 0, _, _, _, _ => rfl
  | n + 1, base, acc, h1, h2 => by
    unfold sumInv128GroupNat sumInv128Group
    have hnn := inv128Val_nonneg h1 (by lia)
    have hcast : ((acc + (inv128Val base).toNat : ℕ) : ℤ) = (acc : ℤ) + inv128Val base := by
      push_cast; rw [Int.toNat_of_nonneg hnn]
    rw [sumInv128GroupNat_cast_eq n (base + 1) (acc + (inv128Val base).toNat) (by lia) (by lia), hcast]

theorem sumInv128GroupNat_valid {fsi k : ℕ} (hfsi : 0 < fsi) (hdiv : fsi ∣ 128)
    (hlo : 4 * fsi < k) (hhi : k ≤ 19 * fsi) :
    let step := 128 / fsi
    ∑ p ∈ swBinPrimes fsi k, (1 : ℝ) / (p : ℝ) ≤
      (sumInv128GroupNat inv128Val ((k - 1) * step + 1) step 0 : ℝ) / (S18N : ℝ) := by
  intro step
  have hst : fsi * step = 128 := Nat.mul_div_cancel' hdiv
  have hbase1 : 513 ≤ (k - 1) * step + 1 := by
    have : 4 * fsi ≤ k - 1 := by lia
    have : 4 * fsi * step ≤ (k - 1) * step := Nat.mul_le_mul_right step this
    rw [Nat.mul_assoc, hst] at this; lia
  have hbase2 : (k - 1) * step + 1 + step ≤ 2433 := by
    have : (k - 1) * step + step = k * step := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by lia)]
    have : k * step ≤ 19 * fsi * step := Nat.mul_le_mul_right step hhi
    rw [Nat.mul_assoc, hst] at this; lia
  have hceq := sumInv128GroupNat_cast_eq step ((k - 1) * step + 1) 0 hbase1 hbase2
  have hval := sumInv128Group_valid hfsi hdiv hlo hhi
  rw [S18N_real_eq]
  have hR : (sumInv128GroupNat inv128Val ((k - 1) * step + 1) step 0 : ℝ) =
      (sumInv128Group inv128Val ((k - 1) * step + 1) step 0 : ℝ) := by
    exact_mod_cast hceq
  rw [hR]; exact hval

/-! ## 3. `abelDeltaHi18`, `abelDeltaFromPre18` & Discrete Abel Summation (`u ≥ 19`) -/

/-- Exact real uniform Abel error bound from `PrimeGridMidSound.abs_sum_vonMangoldt_div_sub_log_div_le_of_psi`. -/
noncomputable def abelDeltaReal (u v : ℝ) : ℝ :=
  (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) +
    6 / (u * Real.exp u)

private lemma hasDerivAt_t_add_6_exp (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s + 6) * Real.exp (-(s / 2)))
      ((1 - (t + 6) / 2) * Real.exp (-(t / 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => s + 6) 1 t := (hasDerivAt_id' t).add_const (6 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => -(s / 2)) (-(1 / 2)) t := ((hasDerivAt_id' t).div_const (2 : ℝ)).neg
  have h3 := h1.mul h2.exp
  have heq : 1 * Real.exp (-(t / 2)) + (t + 6) * (Real.exp (-(t / 2)) * -(1 / 2)) =
      (1 - (t + 6) / 2) * Real.exp (-(t / 2)) := by ring
  rwa [← heq]

private lemma hasDerivAt_3t_add_6_exp (t : ℝ) :
    HasDerivAt (fun s : ℝ => (3 * s + 6) * Real.exp (-(s / 2)))
      ((-(3 * t / 2)) * Real.exp (-(t / 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => 3 * s + 6) 3 t := by
    simpa using ((hasDerivAt_id' t).const_mul (3 : ℝ)).add_const (6 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => -(s / 2)) (-(1 / 2)) t := ((hasDerivAt_id' t).div_const (2 : ℝ)).neg
  have h3 := h1.mul h2.exp
  have heq : 3 * Real.exp (-(t / 2)) + (3 * t + 6) * (Real.exp (-(t / 2)) * -(1 / 2)) =
      (-(3 * t / 2)) * Real.exp (-(t / 2)) := by ring
  rwa [← heq]

theorem abelDeltaReal_mono_right {u v₁ v₂ : ℝ} (hv1 : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    abelDeltaReal u v₁ ≤ abelDeltaReal u v₂ := by
  unfold abelDeltaReal
  suffices h : (v₂ + 6) * Real.exp (-(v₂ / 2)) ≤ (v₁ + 6) * Real.exp (-(v₁ / 2)) by linarith
  have hanti : AntitoneOn (fun s : ℝ => (s + 6) * Real.exp (-(s / 2))) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro t _; exact (hasDerivAt_t_add_6_exp t).continuousAt.continuousWithinAt
    · intro t _; exact (hasDerivAt_t_add_6_exp t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_t_add_6_exp t).deriv]
      have ht0 : 0 < t := ht
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  exact hanti hv1 (hv1.trans hv) hv

theorem abelDeltaReal_antitone_left {u₁ u₂ v : ℝ} (hu1 : 1 ≤ u₁) (hu : u₁ ≤ u₂) :
    abelDeltaReal u₂ v ≤ abelDeltaReal u₁ v := by
  unfold abelDeltaReal
  have h1 : (3 * u₂ + 6) * Real.exp (-(u₂ / 2)) ≤ (3 * u₁ + 6) * Real.exp (-(u₁ / 2)) := by
    have hanti : AntitoneOn (fun s : ℝ => (3 * s + 6) * Real.exp (-(s / 2))) (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · intro t _; exact (hasDerivAt_3t_add_6_exp t).continuousAt.continuousWithinAt
      · intro t _; exact (hasDerivAt_3t_add_6_exp t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hasDerivAt_3t_add_6_exp t).deriv]
        have ht0 : 0 < t := ht
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    exact hanti (show (0 : ℝ) ≤ u₁ by linarith) (show (0 : ℝ) ≤ u₂ by linarith) hu
  have h2 : 6 / (u₂ * Real.exp u₂) ≤ 6 / (u₁ * Real.exp u₁) := by
    refine div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) (Real.exp_pos _)) ?_
    exact mul_le_mul hu (Real.exp_le_exp.mpr hu) (Real.exp_pos _).le (by linarith)
  linarith

theorem abelDeltaReal_nonneg {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    0 ≤ abelDeltaReal u v := by
  have h1 := abelDeltaReal_mono_right (u := u) hu.le huv
  have h0 : 0 ≤ abelDeltaReal u u := by
    unfold abelDeltaReal
    have he : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
    have h6 : 0 ≤ 6 / (u * Real.exp u) := by positivity
    have hdiff : (3 * u + 6) * Real.exp (-(u / 2)) - (u + 6) * Real.exp (-(u / 2)) =
        2 * u * Real.exp (-(u / 2)) := by ring
    rw [hdiff]; positivity
  exact h0.trans h1

theorem abelDeltaFromPre18_sound {u v : ℝ} {t1U tailU vLo18 eHalfVLo : ℕ}
    (ht1 : (3 * u + 6) * Real.exp (-(u / 2)) ≤ (t1U : ℝ) / (S18N : ℝ))
    (htail : 6 / (u * Real.exp u) ≤ (tailU : ℝ) / (S18N : ℝ))
    (hv : (vLo18 : ℝ) / (S18N : ℝ) ≤ v)
    (he : (eHalfVLo : ℝ) / (S18N : ℝ) ≤ Real.exp (-(v / 2))) :
    abelDeltaReal u v ≤ (abelDeltaFromPre18 t1U tailU vLo18 eHalfVLo : ℝ) / (S18N : ℝ) := by
  unfold abelDeltaFromPre18 abelDeltaReal
  have hS := S18N_real_pos
  have hv6 : ((vLo18 + 6 * S18N : ℕ) : ℝ) / (S18N : ℝ) ≤ v + 6 := by
    push_cast; rw [add_div, mul_div_cancel_right₀ _ hS.ne']; linarith
  have ht2 : (mulLoN (vLo18 + 6 * S18N) eHalfVLo : ℝ) / (S18N : ℝ) ≤
      (v + 6) * Real.exp (-(v / 2)) := mulLoN_sound hv6 he
  have hdiff : ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) ≤
      ((t1U - mulLoN (vLo18 + 6 * S18N) eHalfVLo : ℕ) : ℝ) / (S18N : ℝ) := by
    by_cases hle : mulLoN (vLo18 + 6 * S18N) eHalfVLo ≤ t1U
    · rw [Nat.cast_sub hle, sub_div]; linarith
    · have h0 : (t1U : ℝ) / (S18N : ℝ) ≤ (mulLoN (vLo18 + 6 * S18N) eHalfVLo : ℝ) / (S18N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show t1U ≤ mulLoN (vLo18 + 6 * S18N) eHalfVLo by lia)) hS.le
      have : (0 : ℝ) ≤ ((t1U - mulLoN (vLo18 + 6 * S18N) eHalfVLo : ℕ) : ℝ) / (S18N : ℝ) := by positivity
      linarith
  have hcd := div_le_div_of_nonneg_right (le_ceilDivN (199 * (t1U - mulLoN (vLo18 + 6 * S18N) eHalfVLo)) (by decide : 0 < 5000)) hS.le
  have hmain : (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) ≤
      (ceilDivN (199 * (t1U - mulLoN (vLo18 + 6 * S18N) eHalfVLo)) 5000 : ℝ) / (S18N : ℝ) := by
    calc (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2)))
        ≤ (199 / 5000 : ℝ) * (((t1U - mulLoN (vLo18 + 6 * S18N) eHalfVLo : ℕ) : ℝ) / (S18N : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (by norm_num)
      _ = ((199 * (t1U - mulLoN (vLo18 + 6 * S18N) eHalfVLo) : ℕ) : ℝ) / (5000 : ℝ) / (S18N : ℝ) := by
          push_cast; ring
      _ ≤ (ceilDivN (199 * (t1U - mulLoN (vLo18 + 6 * S18N) eHalfVLo)) 5000 : ℝ) / (S18N : ℝ) := hcd
  rw [Nat.cast_add, add_div]
  linarith

theorem abelDeltaHi18_sound {u v : RatQ} (hu : u.isPos = true) (hv : v.isPos = true)
    (hvSmall : 16 * v.num.toNat ≤ (2 * v.den) * 2 ^ 64) :
    abelDeltaReal u.val v.val ≤ (abelDeltaHi18 u v : ℝ) / (S18N : ℝ) := by
  unfold abelDeltaHi18
  simp only [hu, hv, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hu_wf := RatQ.wf_of_isPos hu
  have hv_wf := RatQ.wf_of_isPos hv
  have hu_pos := RatQ.isPos_val hu
  have hv_pos := RatQ.isPos_val hv
  have hunum := RatQ.num_pos_of_isPos hu
  have hvnum := RatQ.num_pos_of_isPos hv
  have hS_eq := S18N_real_eq
  set q3u6 := ((RatQ.ofNat 3).mul u).add (RatQ.ofNat 6)
  have hq3u6_val : q3u6.val = 3 * u.val + 6 := by
    dsimp [q3u6]
    rw [RatQ.add_val (RatQ.mul_wf _ _) (RatQ.ofNat_wf 6),
        RatQ.mul_val (RatQ.ofNat_wf 3) hu_wf, RatQ.ofNat_val, RatQ.ofNat_val]
    norm_num
  have hq3u6_hi : 3 * u.val + 6 ≤ (q3u6.to18Hi.toNat : ℝ) / (S18N : ℝ) := by
    have h1 := RatQ.le_to18Hi (RatQ.add_wf _ _ : q3u6.WF)
    rw [hq3u6_val] at h1
    have hnn : 0 ≤ q3u6.to18Hi := by
      have : (0 : ℝ) ≤ (q3u6.to18Hi : ℝ) / (SW18 : ℝ) := (by linarith : (0 : ℝ) ≤ 3 * u.val + 6).trans h1
      have : (0 : ℝ) ≤ (q3u6.to18Hi : ℝ) := by
        have := mul_nonneg this SW18_real_pos.le; rwa [div_mul_cancel₀ _ SW18_real_pos.ne'] at this
      exact_mod_cast this
    rw [hS_eq]; rwa [show ((q3u6.to18Hi.toNat : ℕ) : ℝ) = (q3u6.to18Hi : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hnn]
  have heU_hi : Real.exp (-(u.val / 2)) ≤ ((expNegHi18 u.num.toNat (2 * u.den)).toNat : ℝ) / (S18N : ℝ) := by
    have h1 := expNegHi18_sound u.num.toNat (den := 2 * u.den) (Nat.mul_pos two_pos hu_wf)
    have harg : -((u.num.toNat : ℝ) / ((2 * u.den : ℕ) : ℝ)) = -(u.val / 2) := by
      rw [← RatQ.toNat_num_div_den hunum.le]; push_cast; ring
    rw [harg] at h1
    have hnn : 0 ≤ expNegHi18 u.num.toNat (2 * u.den) := by
      have : (0 : ℝ) ≤ (expNegHi18 u.num.toNat (2 * u.den) : ℝ) / (SW18 : ℝ) := (Real.exp_pos _).le.trans h1
      have : (0 : ℝ) ≤ (expNegHi18 u.num.toNat (2 * u.den) : ℝ) := by
        have := mul_nonneg this SW18_real_pos.le; rwa [div_mul_cancel₀ _ SW18_real_pos.ne'] at this
      exact_mod_cast this
    rw [hS_eq]; rwa [show (((expNegHi18 u.num.toNat (2 * u.den)).toNat : ℕ) : ℝ) = (expNegHi18 u.num.toNat (2 * u.den) : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hnn]
  have ht1 : (3 * u.val + 6) * Real.exp (-(u.val / 2)) ≤
      (mulHiN q3u6.to18Hi.toNat (expNegHi18 u.num.toNat (2 * u.den)).toNat : ℝ) / (S18N : ℝ) :=
    mulHiN_sound (by linarith) (Real.exp_pos _).le hq3u6_hi heU_hi
  set qv6 := v.add (RatQ.ofNat 6)
  have hqv6_val : qv6.val = v.val + 6 := by
    dsimp [qv6]; rw [RatQ.add_val hv_wf (RatQ.ofNat_wf 6), RatQ.ofNat_val]; norm_num
  have hqv6_lo : (qv6.to18Lo.toNat : ℝ) / (S18N : ℝ) ≤ v.val + 6 := by
    have h1 := RatQ.to18Lo_le (RatQ.add_wf _ _ : qv6.WF)
    rw [hqv6_val] at h1
    by_cases hnn : 0 ≤ qv6.to18Lo
    · rw [hS_eq, show ((qv6.to18Lo.toNat : ℕ) : ℝ) = (qv6.to18Lo : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hnn]
      exact h1
    · have hz : qv6.to18Lo.toNat = 0 := Int.toNat_eq_zero.mpr (by lia)
      rw [hz]; simp; linarith
  have heV_lo : ((expNegLo18 v.num.toNat (2 * v.den)).toNat : ℝ) / (S18N : ℝ) ≤ Real.exp (-(v.val / 2)) := by
    obtain ⟨hnn, h1⟩ := expNegLo18_sound (Nat.mul_pos two_pos hv_wf) hvSmall
    have harg : -((v.num.toNat : ℝ) / ((2 * v.den : ℕ) : ℝ)) = -(v.val / 2) := by
      rw [← RatQ.toNat_num_div_den hvnum.le]; push_cast; ring
    rw [harg] at h1
    rw [hS_eq, show (((expNegLo18 v.num.toNat (2 * v.den)).toNat : ℕ) : ℝ) = (expNegLo18 v.num.toNat (2 * v.den) : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hnn]
    exact h1
  have ht2 : (mulLoN qv6.to18Lo.toNat (expNegLo18 v.num.toNat (2 * v.den)).toNat : ℝ) / (S18N : ℝ) ≤
      (v.val + 6) * Real.exp (-(v.val / 2)) := mulLoN_sound hqv6_lo heV_lo
  set q6u := (RatQ.ofNat 6).div u
  have hq6u_val : q6u.val = 6 / u.val := by
    dsimp [q6u]; rw [RatQ.div_val (RatQ.ofNat_wf 6) hu_wf (by lia), RatQ.ofNat_val]; norm_num
  have hq6u_hi : 6 / u.val ≤ (q6u.to18Hi.toNat : ℝ) / (S18N : ℝ) := by
    have h1 := RatQ.le_to18Hi (RatQ.div_wf _ _ : q6u.WF)
    rw [hq6u_val] at h1
    have hnn : 0 ≤ q6u.to18Hi := by
      have : (0 : ℝ) ≤ (q6u.to18Hi : ℝ) / (SW18 : ℝ) := (by positivity : (0 : ℝ) ≤ 6 / u.val).trans h1
      have : (0 : ℝ) ≤ (q6u.to18Hi : ℝ) := by
        have := mul_nonneg this SW18_real_pos.le; rwa [div_mul_cancel₀ _ SW18_real_pos.ne'] at this
      exact_mod_cast this
    rw [hS_eq]; rwa [show ((q6u.to18Hi.toNat : ℕ) : ℝ) = (q6u.to18Hi : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hnn]
  have heU1_hi : Real.exp (-u.val) ≤ ((expNegHi18 u.num.toNat u.den).toNat : ℝ) / (S18N : ℝ) := by
    have h1 := expNegHi18_sound u.num.toNat hu_wf
    have harg : -((u.num.toNat : ℝ) / (u.den : ℝ)) = -u.val := by
      rw [← RatQ.toNat_num_div_den hunum.le]
    rw [harg] at h1
    have hnn : 0 ≤ expNegHi18 u.num.toNat u.den := by
      have : (0 : ℝ) ≤ (expNegHi18 u.num.toNat u.den : ℝ) / (SW18 : ℝ) := (Real.exp_pos _).le.trans h1
      have : (0 : ℝ) ≤ (expNegHi18 u.num.toNat u.den : ℝ) := by
        have := mul_nonneg this SW18_real_pos.le; rwa [div_mul_cancel₀ _ SW18_real_pos.ne'] at this
      exact_mod_cast this
    rw [hS_eq]; rwa [show (((expNegHi18 u.num.toNat u.den).toNat : ℕ) : ℝ) = (expNegHi18 u.num.toNat u.den : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hnn]
  have htail : 6 / (u.val * Real.exp u.val) ≤
      (mulHiN q6u.to18Hi.toNat (expNegHi18 u.num.toNat u.den).toNat : ℝ) / (S18N : ℝ) := by
    have hrew : 6 / (u.val * Real.exp u.val) = (6 / u.val) * Real.exp (-u.val) := by
      rw [Real.exp_neg]; ring
    rw [hrew]
    exact mulHiN_sound (by positivity) (Real.exp_pos _).le hq6u_hi heU1_hi
  set t1N := mulHiN q3u6.to18Hi.toNat (expNegHi18 u.num.toNat (2 * u.den)).toNat
  set t2N := mulLoN qv6.to18Lo.toNat (expNegLo18 v.num.toNat (2 * v.den)).toNat
  have hS := S18N_real_pos
  have hdiff : ((3 * u.val + 6) * Real.exp (-(u.val / 2)) - (v.val + 6) * Real.exp (-(v.val / 2))) ≤
      ((t1N - t2N : ℕ) : ℝ) / (S18N : ℝ) := by
    by_cases hle : t2N ≤ t1N
    · rw [Nat.cast_sub hle, sub_div]; linarith
    · have h0 : (t1N : ℝ) / (S18N : ℝ) ≤ (t2N : ℝ) / (S18N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show t1N ≤ t2N by lia)) hS.le
      have : (0 : ℝ) ≤ ((t1N - t2N : ℕ) : ℝ) / (S18N : ℝ) := by positivity
      linarith
  have hcd := div_le_div_of_nonneg_right (le_ceilDivN (199 * (t1N - t2N)) (by decide : 0 < 5000)) hS.le
  have hmain : (199 / 5000 : ℝ) * ((3 * u.val + 6) * Real.exp (-(u.val / 2)) - (v.val + 6) * Real.exp (-(v.val / 2))) ≤
      (ceilDivN (199 * (t1N - t2N)) 5000 : ℝ) / (S18N : ℝ) := by
    calc (199 / 5000 : ℝ) * ((3 * u.val + 6) * Real.exp (-(u.val / 2)) - (v.val + 6) * Real.exp (-(v.val / 2)))
        ≤ (199 / 5000 : ℝ) * (((t1N - t2N : ℕ) : ℝ) / (S18N : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (by norm_num)
      _ = ((199 * (t1N - t2N) : ℕ) : ℝ) / (5000 : ℝ) / (S18N : ℝ) := by push_cast; ring
      _ ≤ (ceilDivN (199 * (t1N - t2N)) 5000 : ℝ) / (S18N : ℝ) := hcd
  unfold abelDeltaReal
  rw [Nat.cast_add, add_div]
  linarith

/-- Per-bin von Mangoldt mass `∑_{m ∈ (⌊e^{(k-1)/fsi}⌋, ⌊e^{k/fsi}⌋]} Λ(m) / (m log m)`. -/
noncomputable def binVonMangoldtMass (fsi k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ioc (Nat.floor (Real.exp (((k - 1 : ℕ) : ℝ) / (fsi : ℝ))))
                    (Nat.floor (Real.exp ((k : ℝ) / (fsi : ℝ)))),
    ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))

/-- Per-bin prime reciprocal mass `∑_{p ∈ swBinPrimes fsi k} 1 / p`. -/
noncomputable def binPrimeMass (fsi k : ℕ) : ℝ :=
  ∑ p ∈ swBinPrimes fsi k, (1 : ℝ) / (p : ℝ)

/-- Per-bin exact log-ratio mass `log(k / (k - 1))`. -/
noncomputable def binLogMass (k : ℕ) : ℝ :=
  Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ))

theorem binPrimeMass_le_binVonMangoldtMass {fsi k : ℕ} (hk : 2 ≤ k) :
    binPrimeMass fsi k ≤ binVonMangoldtMass fsi k := by
  unfold binPrimeMass binVonMangoldtMass
  have hsub : swBinPrimes fsi k ⊆
      Finset.Ioc (Nat.floor (Real.exp (((k - 1 : ℕ) : ℝ) / (fsi : ℝ))))
                 (Nat.floor (Real.exp ((k : ℝ) / (fsi : ℝ)))) := by
    intro p hp
    unfold swBinPrimes at hp
    have hk_not : ¬ k ≤ 1 := by lia
    simp only [hk_not, ↓reduceIte, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp
    refine Finset.mem_Ioc.mpr ⟨?_, hp.1⟩
    exact (Nat.floor_lt (Real.exp_pos _).le).mpr hp.2.2.2
  have hterm : ∀ p ∈ swBinPrimes fsi k,
      (1 : ℝ) / (p : ℝ) = ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ)) := by
    intro p hp
    unfold swBinPrimes at hp
    have hk_not : ¬ k ≤ 1 := by lia
    simp only [hk_not, ↓reduceIte, Finset.mem_filter] at hp
    have hpr : p.Prime := hp.2.1
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    field_simp [hlog, hp0]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
  have hm0 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  have hm_ge1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; lia
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm_ge1)
  positivity

private lemma sum_Ioc_telescope {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℕ) (hg : Monotone g) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (a + 1) b, ∑ m ∈ Finset.Ioc (g (k - 1)) (g k), f m =
      ∑ m ∈ Finset.Ioc (g a) (g b), f m := by
  induction b with
  | zero =>
    have ha : a = 0 := by lia
    subst ha; simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp
    · have hab' : a ≤ b := by lia
      have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      rw [hIcc, Finset.sum_insert (by simp), ih hab']
      have hdisj : Disjoint (Finset.Ioc (g a) (g b)) (Finset.Ioc (g b) (g (b + 1))) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have := (Finset.mem_Ioc.mp h1).2
          have := (Finset.mem_Ioc.mp h2).1
          lia
      have hunion : Finset.Ioc (g a) (g b) ∪ Finset.Ioc (g b) (g (b + 1)) = Finset.Ioc (g a) (g (b + 1)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioc]
        have hgb1 : g a ≤ g b := hg hab'
        have hgb2 : g b ≤ g (b + 1) := hg (Nat.le_succ b)
        lia
      rw [Nat.add_sub_cancel, add_comm, ← Finset.sum_union hdisj, hunion]

private lemma sum_binLogMass_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, binLogMass k = Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b with
  | zero => lia
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h
      have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      simp
    · have hab' : a ≤ b := by lia
      have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      rw [hIcc, Finset.sum_insert (by simp), ih hab']
      unfold binLogMass
      rw [Nat.add_sub_cancel]
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by lia)
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by lia)
      have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_mul (div_pos hb1_pos hb_pos).ne' (div_pos hb_pos ha_pos).ne']
      congr 1; field_simp [ha_pos.ne', hb_pos.ne']

/-- Uniform partial-sum error bound on `[a, b]` (`19 * fsi < a`, `a ≤ b`). -/
theorem abs_sum_binVonMangoldt_sub_binLog_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsi a b : ℕ} (hfsi : 0 < fsi) (ha19 : 19 * fsi < a) (hab : a ≤ b) :
    |∑ k ∈ Finset.Icc a b, (binVonMangoldtMass fsi k - binLogMass k)| ≤
      abelDeltaReal (((a - 1 : ℕ) : ℝ) / (fsi : ℝ)) ((b : ℝ) / (fsi : ℝ)) := by
  have hPsi : PsiSchoenfeldBound19 := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  have hfsiR : (0 : ℝ) < (fsi : ℝ) := Nat.cast_pos.mpr hfsi
  have hu19 : (19 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) / (fsi : ℝ) := by
    rw [le_div_iff₀ hfsiR]; exact_mod_cast (show 19 * fsi ≤ a - 1 by lia)
  have huv : ((a - 1 : ℕ) : ℝ) / (fsi : ℝ) ≤ (b : ℝ) / (fsi : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show a - 1 ≤ b by lia)) hfsiR.le
  have ha1 : 1 ≤ a - 1 := by lia
  have ha_eq : (a - 1) + 1 = a := by lia
  rw [Finset.sum_sub_distrib]
  have hsum1 : ∑ k ∈ Finset.Icc a b, binVonMangoldtMass fsi k =
      ∑ m ∈ Finset.Ioc (Nat.floor (Real.exp (((a - 1 : ℕ) : ℝ) / (fsi : ℝ))))
                        (Nat.floor (Real.exp ((b : ℝ) / (fsi : ℝ)))),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) := by
    rw [← ha_eq]
    exact sum_Ioc_telescope (by lia) (fun j => Nat.floor (Real.exp ((j : ℝ) / (fsi : ℝ))))
      (fun i j hij => Nat.floor_mono (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by exact_mod_cast hij) hfsiR.le)))
      (fun m => ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)))
  have hsum2 : ∑ k ∈ Finset.Icc a b, binLogMass k =
      Real.log (((b : ℝ) / (fsi : ℝ)) / (((a - 1 : ℕ) : ℝ) / (fsi : ℝ))) := by
    rw [div_div_div_cancel_right₀ hfsiR.ne', ← sum_binLogMass_eq ha1 (by lia), ha_eq]
  rw [hsum1, hsum2]
  exact abs_sum_vonMangoldt_div_sub_log_div_le_of_psi hPsi hu19 huv

/-- Pure algebraic discrete summation by parts (left prefix sums `S k = ∑_{i=a}^k d i`). -/
theorem abel_sbp_left (w d : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, w k * d k =
      w b * (∑ i ∈ Finset.Icc a b, d i) +
      ∑ k ∈ Finset.Ico a b, (w k - w (k + 1)) * (∑ i ∈ Finset.Icc a k, d i) := by
  induction b with
  | zero =>
    have ha : a = 0 := by lia
    subst ha; simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp
    · have hab' : a ≤ b := by lia
      have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          ih hab', hIco, Finset.sum_insert (by simp)]
      ring

private lemma sum_Icc_sub_prev (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1)) = w b - w a := by
  induction b with
  | zero =>
    have ha : a = 0 := by lia
    subst ha; simp
  | succ m ih =>
    by_cases h : a = m + 1
    · subst h; simp
    · have hI : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      rw [hI, Finset.sum_insert (by simp), ih (by lia), Nat.add_sub_cancel]; ring

/-- Pure algebraic discrete summation by parts (right suffix sums `T k = ∑_{i=k}^b d i`). -/
theorem abel_sbp_right (w d : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, w k * d k =
      w a * (∑ i ∈ Finset.Icc a b, d i) +
      ∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1)) * (∑ i ∈ Finset.Icc k b, d i) := by
  induction b with
  | zero =>
    have ha : a = 0 := by lia
    subst ha; simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp
    · have hab' : a ≤ b := by lia
      have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hIcc1 : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hsplit : ∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1)) * ∑ i ∈ Finset.Icc k (b + 1), d i =
          (∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1)) * d (b + 1)) +
          (∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1)) * ∑ i ∈ Finset.Icc k b, d i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkb : k ≤ b := (Finset.mem_Icc.mp hk).2
        have hI : Finset.Icc k (b + 1) = insert (b + 1) (Finset.Icc k b) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
        rw [hI, Finset.sum_insert (by simp), mul_add]
      have htel : ∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1)) * d (b + 1) =
          (w b - w a) * d (b + 1) := by
        rw [← Finset.sum_mul, sum_Icc_sub_prev w a b hab']
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          ih hab', hIcc1, Finset.sum_insert (by simp), hsplit, htel,
          Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel]
      ring

/-- General TV discrete Abel bound on `19 * fsi < a ≤ b`. -/
theorem abel_sum_tv_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsi a b : ℕ} (hfsi : 0 < fsi) (ha19 : 19 * fsi < a) (hab : a ≤ b) (w : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a b, w k * (binVonMangoldtMass fsi k - binLogMass k) ≤
      (|w b| + ∑ k ∈ Finset.Ico a b, |w k - w (k + 1)|) *
        abelDeltaReal (((a - 1 : ℕ) : ℝ) / (fsi : ℝ)) ((b : ℝ) / (fsi : ℝ)) := by
  rw [abel_sbp_left w (fun k => binVonMangoldtMass fsi k - binLogMass k) a b hab]
  set Δ := abelDeltaReal (((a - 1 : ℕ) : ℝ) / (fsi : ℝ)) ((b : ℝ) / (fsi : ℝ))
  have hfsiR : (0 : ℝ) < (fsi : ℝ) := Nat.cast_pos.mpr hfsi
  have hb_err : |∑ i ∈ Finset.Icc a b, (binVonMangoldtMass fsi i - binLogMass i)| ≤ Δ :=
    abs_sum_binVonMangoldt_sub_binLog_le hGRH hfsi ha19 hab
  have h1 : w b * (∑ i ∈ Finset.Icc a b, (binVonMangoldtMass fsi i - binLogMass i)) ≤ |w b| * Δ := by
    calc w b * (∑ i ∈ Finset.Icc a b, (binVonMangoldtMass fsi i - binLogMass i))
        ≤ |w b * (∑ i ∈ Finset.Icc a b, (binVonMangoldtMass fsi i - binLogMass i))| := le_abs_self _
      _ = |w b| * |∑ i ∈ Finset.Icc a b, (binVonMangoldtMass fsi i - binLogMass i)| := abs_mul _ _
      _ ≤ |w b| * Δ := mul_le_mul_of_nonneg_left hb_err (abs_nonneg _)
  have h2 : ∑ k ∈ Finset.Ico a b, (w k - w (k + 1)) * (∑ i ∈ Finset.Icc a k, (binVonMangoldtMass fsi i - binLogMass i)) ≤
      (∑ k ∈ Finset.Ico a b, |w k - w (k + 1)|) * Δ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hak : a ≤ k := (Finset.mem_Ico.mp hk).1
    have hkb : k ≤ b := (Finset.mem_Ico.mp hk).2.le
    have hk_err : |∑ i ∈ Finset.Icc a k, (binVonMangoldtMass fsi i - binLogMass i)| ≤ Δ :=
      (abs_sum_binVonMangoldt_sub_binLog_le hGRH hfsi ha19 hak).trans
        (abelDeltaReal_mono_right (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hkb) hfsiR.le))
    calc (w k - w (k + 1)) * (∑ i ∈ Finset.Icc a k, (binVonMangoldtMass fsi i - binLogMass i))
        ≤ |(w k - w (k + 1)) * (∑ i ∈ Finset.Icc a k, (binVonMangoldtMass fsi i - binLogMass i))| := le_abs_self _
      _ = |w k - w (k + 1)| * |∑ i ∈ Finset.Icc a k, (binVonMangoldtMass fsi i - binLogMass i)| := abs_mul _ _
      _ ≤ |w k - w (k + 1)| * Δ := mul_le_mul_of_nonneg_left hk_err (abs_nonneg _)
  linarith

private lemma sum_Ico_sub_eq (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (w k - w (k + 1)) = w a - w b := by
  induction b with
  | zero =>
    have ha : a = 0 := by lia
    subst ha; simp
  | succ m ih =>
    by_cases h : a = m + 1
    · subst h; simp
    · have hI : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
      rw [hI, Finset.sum_insert (by simp), ih (by lia)]; ring

/-- Monotone DECREASING nonnegative weight (`w a ≥ w (a+1) ≥ ... ≥ w b ≥ 0`): factor `1`! -/
theorem abel_sum_mono_dec_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsi a b : ℕ} (hfsi : 0 < fsi) (ha19 : 19 * fsi < a) (hab : a ≤ b)
    {w : ℕ → ℝ} (hw_nn : 0 ≤ w b) (hw_dec : ∀ k ∈ Finset.Ico a b, w (k + 1) ≤ w k) :
    ∑ k ∈ Finset.Icc a b, w k * (binVonMangoldtMass fsi k - binLogMass k) ≤
      w a * abelDeltaReal (((a - 1 : ℕ) : ℝ) / (fsi : ℝ)) ((b : ℝ) / (fsi : ℝ)) := by
  have htv := abel_sum_tv_le hGRH hfsi ha19 hab w
  have hsum : |w b| + ∑ k ∈ Finset.Ico a b, |w k - w (k + 1)| = w a := by
    rw [abs_of_nonneg hw_nn, Finset.sum_congr rfl fun k hk => abs_of_nonneg (sub_nonneg.mpr (hw_dec k hk)),
        sum_Ico_sub_eq w a b hab]
    ring
  rwa [hsum] at htv

/-- Monotone INCREASING nonnegative weight (`0 ≤ w a ≤ ... ≤ w b`) for `binLogMass - binVonMangoldtMass`:
    factor `1` via right-Abel summation and `abelDeltaReal_antitone_left`! -/
theorem abel_sum_mono_inc_sub_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsi a b : ℕ} (hfsi : 0 < fsi) (ha19 : 19 * fsi < a) (hab : a ≤ b)
    {w : ℕ → ℝ} (hw_nn : 0 ≤ w a) (hw_inc : ∀ k ∈ Finset.Icc (a + 1) b, w (k - 1) ≤ w k) :
    ∑ k ∈ Finset.Icc a b, w k * (binLogMass k - binVonMangoldtMass fsi k) ≤
      w b * abelDeltaReal (((a - 1 : ℕ) : ℝ) / (fsi : ℝ)) ((b : ℝ) / (fsi : ℝ)) := by
  rw [abel_sbp_right w (fun k => binLogMass k - binVonMangoldtMass fsi k) a b hab]
  set Δ := abelDeltaReal (((a - 1 : ℕ) : ℝ) / (fsi : ℝ)) ((b : ℝ) / (fsi : ℝ))
  have hfsiR : (0 : ℝ) < (fsi : ℝ) := Nat.cast_pos.mpr hfsi
  have hu1 : (1 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) / (fsi : ℝ) := by
    rw [le_div_iff₀ hfsiR]; exact_mod_cast (show 1 * fsi ≤ a - 1 by lia)
  have herr_k : ∀ k, a ≤ k → k ≤ b →
      ∑ i ∈ Finset.Icc k b, (binLogMass i - binVonMangoldtMass fsi i) ≤ Δ := fun k hak hkb => by
    have h1 := abs_sum_binVonMangoldt_sub_binLog_le hGRH hfsi (by lia : 19 * fsi < k) hkb
    have hneg : ∑ i ∈ Finset.Icc k b, (binLogMass i - binVonMangoldtMass fsi i) =
        -(∑ i ∈ Finset.Icc k b, (binVonMangoldtMass fsi i - binLogMass i)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hneg]
    have h2 : -(∑ i ∈ Finset.Icc k b, (binVonMangoldtMass fsi i - binLogMass i)) ≤
        abelDeltaReal (((k - 1 : ℕ) : ℝ) / (fsi : ℝ)) ((b : ℝ) / (fsi : ℝ)) :=
      (neg_le_abs _).trans h1
    exact h2.trans (abelDeltaReal_antitone_left hu1
      (div_le_div_of_nonneg_right (by exact_mod_cast (show a - 1 ≤ k - 1 by lia)) hfsiR.le))
  have h1 : w a * (∑ i ∈ Finset.Icc a b, (binLogMass i - binVonMangoldtMass fsi i)) ≤ w a * Δ :=
    mul_le_mul_of_nonneg_left (herr_k a le_rfl hab) hw_nn
  have h2 : ∑ k ∈ Finset.Icc (a + 1) b,
      (w k - w (k - 1)) * (∑ i ∈ Finset.Icc k b, (binLogMass i - binVonMangoldtMass fsi i)) ≤
      (∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1))) * Δ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    exact mul_le_mul_of_nonneg_left (herr_k k (by lia) hk2) (sub_nonneg.mpr (hw_inc k hk))
  have htel : w a + ∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1)) = w b := by
    rw [sum_Icc_sub_prev w a b hab]; ring
  calc w a * (∑ i ∈ Finset.Icc a b, (binLogMass i - binVonMangoldtMass fsi i)) +
        ∑ k ∈ Finset.Icc (a + 1) b,
          (w k - w (k - 1)) * (∑ i ∈ Finset.Icc k b, (binLogMass i - binVonMangoldtMass fsi i))
      ≤ w a * Δ + (∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1))) * Δ := add_le_add h1 h2
    _ = (w a + ∑ k ∈ Finset.Icc (a + 1) b, (w k - w (k - 1))) * Δ := by ring
    _ = w b * Δ := by rw [htel]

/-- Unimodal nonnegative weight (`w` increasing on `[a, m]` and decreasing on `[m, b]`, bounded by `V`):
    factor `2`! Covers monotone increasing (`m = b`) and general peak `m ∈ [a, b]`. -/
theorem abel_sum_unimodal_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {fsi a m b : ℕ} (hfsi : 0 < fsi) (ha19 : 19 * fsi < a) (ham : a ≤ m) (hmb : m ≤ b)
    {w : ℕ → ℝ} {V : ℝ}
    (hw_nn : ∀ k ∈ Finset.Icc a b, 0 ≤ w k)
    (hw_inc : ∀ k ∈ Finset.Ico a m, w k ≤ w (k + 1))
    (hw_dec : ∀ k ∈ Finset.Ico m b, w (k + 1) ≤ w k)
    (hw_peak : w m ≤ V) :
    ∑ k ∈ Finset.Icc a b, w k * (binVonMangoldtMass fsi k - binLogMass k) ≤
      (2 * V) * abelDeltaReal (((a - 1 : ℕ) : ℝ) / (fsi : ℝ)) ((b : ℝ) / (fsi : ℝ)) := by
  have hab : a ≤ b := ham.trans hmb
  have htv := abel_sum_tv_le hGRH hfsi ha19 hab w
  have hΔ_nn : 0 ≤ abelDeltaReal (((a - 1 : ℕ) : ℝ) / (fsi : ℝ)) ((b : ℝ) / (fsi : ℝ)) := by
    have hfsiR : (0 : ℝ) < (fsi : ℝ) := Nat.cast_pos.mpr hfsi
    exact abelDeltaReal_nonneg (div_pos (by exact_mod_cast (show 0 < a - 1 by lia)) hfsiR)
      (div_le_div_of_nonneg_right (by exact_mod_cast (show a - 1 ≤ b by lia)) hfsiR.le)
  have hsplit : Finset.Ico a b = Finset.Ico a m ∪ Finset.Ico m b := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; lia
  have hdisj : Disjoint (Finset.Ico a m) (Finset.Ico m b) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_Ico.mp h1).2
      have := (Finset.mem_Ico.mp h2).1
      lia
  have hsum1 : ∑ k ∈ Finset.Ico a m, |w k - w (k + 1)| = w m - w a := by
    rw [Finset.sum_congr rfl fun k hk => by rw [abs_of_nonpos (sub_nonpos.mpr (hw_inc k hk))]]
    rw [Finset.sum_congr rfl fun k _ => show -(w k - w (k + 1)) = -(1 : ℝ) * (w k - w (k + 1)) by ring,
        ← Finset.mul_sum, sum_Ico_sub_eq w a m ham]
    ring
  have hsum2 : ∑ k ∈ Finset.Ico m b, |w k - w (k + 1)| = w m - w b := by
    rw [Finset.sum_congr rfl fun k hk => abs_of_nonneg (sub_nonneg.mpr (hw_dec k hk)),
        sum_Ico_sub_eq w m b hmb]
  have htot : |w b| + ∑ k ∈ Finset.Ico a b, |w k - w (k + 1)| ≤ 2 * V := by
    rw [abs_of_nonneg (hw_nn b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)),
        hsplit, Finset.sum_union hdisj, hsum1, hsum2]
    have hwa := hw_nn a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    linarith
  exact htv.trans (mul_le_mul_of_nonneg_right htot hΔ_nn)

/-! ## 4. `checkMissConsec_tm_sound` & `checkCellTiling_sound` -/

private lemma isSmallPrime_go_of_prime (n : ℕ) (hp : n.Prime) :
    ∀ (f d : ℕ), 3 ≤ d → Odd d → 1 ≤ f → n < (d + 2 * (f - 1)) * (d + 2 * (f - 1)) →
      isSmallPrime.go n f d = true
  | 0, _, _, _, hf1, _ => by lia
  | f + 1, d, hd3, hodd, _, hbound => by
    unfold isSmallPrime.go
    by_cases hgt : n < d * d
    · simp only [hgt, ↓reduceIte]
    · simp only [hgt, ↓reduceIte]
      have hf1 : 1 ≤ f := by
        by_contra h0
        have hf0 : f = 0 := by lia
        subst hf0; simp at hbound; exact hgt hbound
      have hnd : n % d ≠ 0 := by
        intro h0
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · lia
        · have : d * d ≤ d := by lia
          nlinarith
      have hbeq : (n % d == 0) = false := beq_false_of_ne hnd
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hstep : d + 2 + 2 * (f - 1) = d + 2 * f := by lia
      exact isSmallPrime_go_of_prime n hp f (d + 2) (by lia) (by
        rcases hodd with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩) hf1 (by rw [hstep]; simpa using hbound)

private lemma isSmallPrime_of_prime_tm {n : ℕ} (hp : n.Prime) : isSmallPrime n = true := by
  unfold isSmallPrime
  have h2 : ¬ n < 2 := by have := hp.two_le; lia
  simp only [h2, ↓reduceIte]
  by_cases hn2 : n = 2
  · subst hn2; decide
  · have hb2 : (n == 2) = false := beq_false_of_ne hn2
    simp only [hb2, Bool.false_eq_true, ↓reduceIte]
    have hodd : n % 2 ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h
      · lia
      · exact hn2 h.symm
    have hbe : (n % 2 == 0) = false := beq_false_of_ne hodd
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    refine isSmallPrime_go_of_prime n hp (Nat.sqrt n + 1) 3 le_rfl ⟨1, rfl⟩ (by lia) ?_
    have hsq := Nat.lt_succ_sqrt n
    have hle : Nat.sqrt n + 1 ≤ 3 + 2 * Nat.sqrt n := by lia
    have hmul := Nat.mul_le_mul hle hle
    simpa [Nat.add_sub_cancel] using lt_of_lt_of_le hsq hmul

private lemma expFloorNatLo_le_floor_tm {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 30) :
    expFloorNatLo num den ≤ Nat.floor (Real.exp ((num : ℝ) / (den : ℝ))) := by
  unfold expFloorNatLo
  obtain ⟨hv_nn, hv_le⟩ := expPosLo18_tm_sound hden hsmall
  set v := expPosLo18 num den
  by_cases h0 : v ≤ 0
  · simp only [bleInt_eq, decide_eq_true h0, ↓reduceIte]; exact Nat.zero_le _
  · simp only [bleInt_eq, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    refine Nat.le_floor ?_
    have hd_nn : 0 ≤ v / SW18 := Int.ediv_nonneg hv_nn SW18_pos.le
    have hcast : (((v / SW18).toNat : ℕ) : ℝ) = ((v / SW18 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hd_nn
    rw [hcast]
    have hdiv_le : ((v / SW18 : ℤ) : ℝ) ≤ (v : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]
      have hdm := Int.mul_ediv_add_emod v SW18
      have hmod := Int.emod_nonneg v SW18_pos.ne'
      have hmul : (v / SW18) * SW18 ≤ v := by rw [mul_comm] at hdm; lia
      exact_mod_cast hmul
    exact hdiv_le.trans hv_le

private lemma checkNoPrimeInRange_go_tm (hi : ℕ) (allow : List ℕ) :
    ∀ (f n : ℕ), checkNoPrimeInRange.go hi allow f n = true →
      ∀ q : ℕ, n ≤ q → q < n + f → q < hi → q.Prime → q ∈ allow
  | 0, _, _, _, h1, h2, _, _ => by lia
  | f + 1, n, h, q, h1, h2, h3, hpr => by
    unfold checkNoPrimeInRange.go at h
    have hnh : ¬ hi ≤ n := by lia
    simp only [hnh, ↓reduceIte] at h
    by_cases hqn : q = n
    · subst hqn
      have hsp := isSmallPrime_of_prime_tm hpr
      simp only [hsp, Bool.true_and] at h
      cases hcon : allow.contains q with
      | true => exact List.mem_of_elem_eq_true hcon
      | false => simp only [hcon, Bool.not_false, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
    · cases hbad : (isSmallPrime n && !allow.contains n) with
      | true => simp only [hbad, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        exact checkNoPrimeInRange_go_tm hi allow f (n + 1) h q (by lia) (by lia) h3 hpr

/-- Missing-prime completeness on `(exp(zBin/stepInv), maxMiss]` from `checkMissConsec = true`. -/
theorem checkMissConsec_tm_sound {zBin stepInv : ℕ} {mp : List ℕ}
    (hsi : 0 < stepInv) (hz : 16 * zBin ≤ stepInv * 2 ^ 30)
    (hchk : checkMissConsec zBin stepInv mp = true) :
    mp ≠ [] →
    ∀ q : ℕ, q.Prime → Real.exp ((zBin : ℝ) / (stepInv : ℝ)) < (q : ℝ) →
      q < mp.getLast! → q ∈ mp.dropLast := by
  intro hne q hpr hq_gt hq_lt
  unfold checkMissConsec at hchk
  cases hrev : mp.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
  | cons last revInit =>
    simp only [hrev] at hchk
    have hmp_eq : mp = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev; simpa using this
    have hlast : mp.getLast! = last := by
      rw [hmp_eq, List.getLast!_eq_getLast?_getD, List.getLast?_append_of_ne_nil _ (by simp)]; simp
    have hdrop : mp.dropLast = revInit.reverse := by
      rw [hmp_eq, List.dropLast_append_of_ne_nil (by simp)]; simp
    rw [hlast] at hq_lt
    rw [hdrop]
    have hlo_le : expFloorNatLo zBin stepInv + 1 ≤ q := by
      have hf1 := expFloorNatLo_le_floor_tm hsi hz
      have hf2 : Nat.floor (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) < q :=
        (Nat.floor_lt (Real.exp_pos _).le).mpr hq_gt
      lia
    unfold checkNoPrimeInRange at hchk
    have hlt_lo : ¬ last ≤ expFloorNatLo zBin stepInv + 1 := by lia
    simp only [hlt_lo, ↓reduceIte] at hchk
    exact checkNoPrimeInRange_go_tm last revInit.reverse (last - (expFloorNatLo zBin stepInv + 1))
      (expFloorNatLo zBin stepInv + 1) hchk q hlo_le (by lia) hq_lt hpr

private lemma groupQSpan_go_wf (k : ℕ) (yQ : RatQ)
    (hqr_wf : ∀ idx sp mp, (qrTreeOfChunk k).get idx = some (sp, mp) → sp.qLo.WF ∧ sp.qHi.WF) :
    ∀ (l : List (FamilyWitness × FamilyWitness)) (hasOne : Bool) (lo hi : RatQ) (incZ ok : Bool),
      lo.WF → hi.WF →
      let r := groupQSpan.go k yQ l hasOne lo hi incZ ok
      r.2.2.2.2 = true → r.2.1.WF ∧ r.2.2.1.WF
  | [], _, _, _, _, _, hlo, hhi, _ => ⟨hlo, hhi⟩
  | (f0, _) :: rest, hasOne, lo, hi, incZ, ok, hlo, hhi, hok => by
    unfold groupQSpan.go at hok ⊢
    cases hget : (qrTreeOfChunk k).get (fwQrIdx f0) with
    | none => simp only [hget] at hok; exact absurd hok Bool.false_ne_true
    | some p =>
      rcases p with ⟨sp, mp⟩
      simp only [hget] at hok ⊢
      obtain ⟨hspLo, hspHi⟩ := hqr_wf (fwQrIdx f0) sp mp hget
      by_cases hz : ratEq sp.qLo yQ = true
      · simp only [hz, ↓reduceIte] at hok ⊢
        exact groupQSpan_go_wf k yQ hqr_wf rest hasOne lo hi true ok hlo hhi hok
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        cases hasOne with
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hok ⊢
          exact groupQSpan_go_wf k yQ hqr_wf rest true sp.qLo sp.qHi incZ ok hspLo hspHi hok
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          have hhi' : (if RatQ.le hi sp.qHi then sp.qHi else hi).WF := by
            split_ifs <;> assumption
          exact groupQSpan_go_wf k yQ hqr_wf rest true lo (if RatQ.le hi sp.qHi then sp.qHi else hi)
            incZ (ok && RatQ.le sp.qLo hi) hlo hhi' hok

private lemma checkCellTiling_go_false (k : ℕ) (yQ bQ maxQ : RatQ) :
    ∀ (l : List SwitchGroupCert) (p : RatQ) (hz : Bool),
      checkCellTiling.go k yQ bQ maxQ l p hz false = false
  | [], _, _ => by simp [checkCellTiling.go]
  | g' :: rs, p, hz => by
    unfold checkCellTiling.go
    rcases groupQSpan k yQ g' with ⟨h1, l1, r1, i1, s1⟩
    cases h1 <;> simp [checkCellTiling_go_false k yQ bQ maxQ rs]

private lemma checkCellTiling_go_sound (k : ℕ) (yQ maxQ bQ : RatQ)
    (hy_wf : yQ.WF) (hmax_wf : maxQ.WF) (hb_wf : bQ.WF)
    (hqr_wf : ∀ idx sp mp, (qrTreeOfChunk k).get idx = some (sp, mp) → sp.qLo.WF ∧ sp.qHi.WF) :
    ∀ (gs : List SwitchGroupCert) (prevQ : RatQ) (hasZero ok : Bool),
      prevQ.WF →
      checkCellTiling.go k yQ bQ maxQ gs prevQ hasZero ok = true →
      (∀ u : ℝ, prevQ.val < u → u ≤ maxQ.val →
        ∃ g ∈ gs,
          let r := groupQSpan k yQ g
          r.1 = true ∧ r.2.1.val < u ∧ u ≤ r.2.2.1.val) ∧
      (3 * yQ.val < bQ.val → hasZero = true ∨ ∃ g ∈ gs, (groupQSpan k yQ g).2.2.2.1 = true)
  | [], prevQ, hasZero, ok, hprev, hchk => by
    unfold checkCellTiling.go at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    have hle : maxQ.val ≤ prevQ.val := (RatQ.le_iff hmax_wf hprev).mp hchk.1.2
    refine ⟨fun u h1 h2 => by linarith, fun h3y => ?_⟩
    rcases hchk.2 with hz | hnot
    · exact Or.inl hz
    · exfalso
      have h3wf : ((RatQ.ofNat 3).mul yQ).WF := RatQ.mul_wf _ _
      have h3val : ((RatQ.ofNat 3).mul yQ).val = 3 * yQ.val := by
        rw [RatQ.mul_val (RatQ.ofNat_wf 3) hy_wf, RatQ.ofNat_val]; norm_num
      have hlt : RatQ.lt ((RatQ.ofNat 3).mul yQ) bQ = true :=
        (RatQ.lt_iff h3wf hb_wf).mpr (by rw [h3val]; exact h3y)
      rw [hlt] at hnot; exact Bool.noConfusion hnot
  | g :: rest, prevQ, hasZero, ok, hprev, hchk => by
    unfold checkCellTiling.go at hchk
    set r := groupQSpan k yQ g
    have hr_def : groupQSpan k yQ g = r := rfl
    rcases hr_eq : r with ⟨hasOne, qLo, qHi, incZ, spanOk⟩
    simp only [hr_eq] at hchk
    cases hasOne with
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at hchk
      obtain ⟨h1, h2⟩ := checkCellTiling_go_sound k yQ maxQ bQ hy_wf hmax_wf hb_wf hqr_wf
        rest prevQ (hasZero || incZ) (ok && spanOk) hprev hchk
      refine ⟨fun u hu1 hu2 => ?_, fun h3y => ?_⟩
      · obtain ⟨g', hg', hcov⟩ := h1 u hu1 hu2
        exact ⟨g', List.mem_cons_of_mem g hg', hcov⟩
      · rcases h2 h3y with hor | ⟨g', hg', hinc⟩
        · rcases Bool.or_eq_true_iff.mp hor with hz | hi
          · exact Or.inl hz
          · exact Or.inr ⟨g, List.mem_cons_self .., by rw [hr_def, hr_eq]; exact hi⟩
        · exact Or.inr ⟨g', List.mem_cons_of_mem g hg', hinc⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hok_true : (ok && spanOk && RatQ.le qLo prevQ) = true := by
        by_contra hne
        have hf : (ok && spanOk && RatQ.le qLo prevQ) = false := Bool.eq_false_iff.mpr hne
        rw [hf, checkCellTiling_go_false] at hchk
        exact Bool.noConfusion hchk
      simp only [Bool.and_eq_true] at hok_true
      have hwf_r := groupQSpan_go_wf k yQ hqr_wf (pairsOfFW g.families) false ⟨0, 1⟩ ⟨0, 1⟩ false true
        (by simp [RatQ.WF]) (by simp [RatQ.WF])
      change (groupQSpan k yQ g).2.2.2.2 = true → (groupQSpan k yQ g).2.1.WF ∧ (groupQSpan k yQ g).2.2.1.WF at hwf_r
      rw [hr_def, hr_eq] at hwf_r
      obtain ⟨hqLo_wf, hqHi_wf⟩ := hwf_r hok_true.1.2
      have hqLo_le : qLo.val ≤ prevQ.val := (RatQ.le_iff hqLo_wf hprev).mp hok_true.2
      set prevQ' := if RatQ.le prevQ qHi then qHi else prevQ
      have hprev'_wf : prevQ'.WF := by dsimp [prevQ']; split_ifs <;> assumption
      have hprev'_val : prevQ'.val = max prevQ.val qHi.val := by
        dsimp [prevQ']
        by_cases hle : prevQ.val ≤ qHi.val
        · have hb : RatQ.le prevQ qHi = true := (RatQ.le_iff hprev hqHi_wf).mpr hle
          simp [hb, max_eq_right hle]
        · have hb : RatQ.le prevQ qHi = false := by
            cases h : RatQ.le prevQ qHi with
            | false => rfl
            | true => exact absurd ((RatQ.le_iff hprev hqHi_wf).mp h) hle
          simp [hb, max_eq_left (le_of_not_ge hle)]
      obtain ⟨h1, h2⟩ := checkCellTiling_go_sound k yQ maxQ bQ hy_wf hmax_wf hb_wf hqr_wf
        rest prevQ' (hasZero || incZ) (ok && spanOk && RatQ.le qLo prevQ) hprev'_wf hchk
      refine ⟨fun u hu1 hu2 => ?_, fun h3y => ?_⟩
      · by_cases hu_hi : u ≤ qHi.val
        · exact ⟨g, List.mem_cons_self .., by rw [hr_def, hr_eq]; exact ⟨rfl, lt_of_le_of_lt hqLo_le hu1, hu_hi⟩⟩
        · have hu_gt' : prevQ'.val < u := by rw [hprev'_val]; exact max_lt hu1 (lt_of_not_ge hu_hi)
          obtain ⟨g', hg', hcov⟩ := h1 u hu_gt' hu2
          exact ⟨g', List.mem_cons_of_mem g hg', hcov⟩
      · rcases h2 h3y with hor | ⟨g', hg', hinc⟩
        · rcases Bool.or_eq_true_iff.mp hor with hz | hi
          · exact Or.inl hz
          · exact Or.inr ⟨g, List.mem_cons_self .., by rw [hr_def, hr_eq]; exact hi⟩
        · exact Or.inr ⟨g', List.mem_cons_of_mem g hg', hinc⟩

/-- **Tiling Soundness (`checkCellTiling_sound`)**:
    From `checkCellTiling k c = true` (plus `0 < c.stepInv`, `0 < c.bDen`, `c.zBin ≤ c.yBin`,
    and `log N ≤ b`), proves both `hCoverOne` and `hCoverZero`, hence
    `switchedTripleSum c.mode N Z Y ≤ ∑ g ∈ c.switchGroups, groupTripleSum ...`! -/
theorem checkCellTiling_sound {k N : ℕ} {c : FiniteCellCert}
    (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen) (hzy : c.zBin ≤ c.yBin)
    (hlogN_hi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hqr_wf : ∀ idx sp mp, (qrTreeOfChunk k).get idx = some (sp, mp) → sp.qLo.WF ∧ sp.qHi.WF)
    (htile : checkCellTiling k c = true) :
    let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
    let Z := Real.exp zQ.val
    let Y := Real.exp yQ.val
    let qLoFn : SwitchGroupCert → ℝ := fun g =>
      let r := groupQSpan k yQ g; if r.1 then Real.exp r.2.1.val else 0
    let qHiFn : SwitchGroupCert → ℝ := fun g =>
      let r := groupQSpan k yQ g; if r.1 then Real.exp r.2.2.1.val else 0
    let incZeroFn : SwitchGroupCert → Bool := fun g => (groupQSpan k yQ g).2.2.2.1
    (∀ t ∈ oneMedTriples N Z Y, ∃ g ∈ c.switchGroups, qLoFn g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHiFn g) ∧
    ((zeroMedTriples N Y).Nonempty → ∃ g ∈ c.switchGroups, incZeroFn g = true) ∧
    switchedTripleSum c.mode N Z Y ≤
      (c.switchGroups.map (fun g => groupTripleSum c.mode N Z Y (qLoFn g) (qHiFn g) (incZeroFn g))).sum := by
  intro zQ yQ Z Y qLoFn qHiFn incZeroFn
  set bQ : RatQ := ⟨c.bNum, c.bDen⟩
  set maxQ : RatQ := RatQ.min yQ (bQ.sub ((RatQ.ofNat 2).mul yQ))
  have hz_wf : zQ.WF := hsi
  have hy_wf : yQ.WF := hsi
  have hb_wf : bQ.WF := hbDen
  have hsub_wf : (bQ.sub ((RatQ.ofNat 2).mul yQ)).WF := RatQ.sub_wf bQ _
  have hmax_wf : maxQ.WF := RatQ.min_wf yQ _ hy_wf hsub_wf
  have hmax_val : maxQ.val = min yQ.val (bQ.val - 2 * yQ.val) := by
    dsimp [maxQ]
    rw [RatQ.min_val hy_wf hsub_wf,
        RatQ.sub_val hb_wf (RatQ.mul_wf _ _), RatQ.mul_val (RatQ.ofNat_wf 2) hy_wf, RatQ.ofNat_val]
    norm_num
  have hZY : Z ≤ Y := Real.exp_le_exp.mpr (by
    dsimp [zQ, yQ, RatQ.val]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hzy) (Nat.cast_pos.mpr hsi).le)
  obtain ⟨h1, h2⟩ := checkCellTiling_go_sound k yQ maxQ bQ hy_wf hmax_wf hb_wf hqr_wf
    c.switchGroups zQ false true hz_wf htile
  have hCoverOne : ∀ t ∈ oneMedTriples N Z Y,
      ∃ g ∈ c.switchGroups, qLoFn g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHiFn g := by
    intro t ht
    rcases mem_oneMedTriples_iff.mp ht with ⟨hq, hr, hs, _, _, _, hqZ, hqY, hrY, hrs, hprod, _, _⟩
    have hq_pos : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr hq.pos
    have hr_pos : (0 : ℝ) < (t.2.1 : ℝ) := Nat.cast_pos.mpr hr.pos
    have hs_pos : (0 : ℝ) < (t.2.2 : ℝ) := Nat.cast_pos.mpr hs.pos
    have hu_gt : zQ.val < Real.log (t.1 : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hqZ; rwa [Real.log_exp] at this
    have hu_leY : Real.log (t.1 : ℝ) ≤ yQ.val := by
      have := Real.log_le_log hq_pos hqY; rwa [Real.log_exp] at this
    have hu_leB : Real.log (t.1 : ℝ) ≤ bQ.val - 2 * yQ.val := by
      have hrY' : yQ.val < Real.log (t.2.1 : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hrY; rwa [Real.log_exp] at this
      have hsY' : yQ.val < Real.log (t.2.2 : ℝ) :=
        hrY'.trans (Real.log_lt_log hr_pos (by exact_mod_cast hrs))
      have hprodR : (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) < (N : ℝ) := by exact_mod_cast hprod
      have hlogp : Real.log (t.1 : ℝ) + Real.log (t.2.1 : ℝ) + Real.log (t.2.2 : ℝ) < Real.log (N : ℝ) := by
        have := Real.log_lt_log (by positivity) hprodR
        rwa [Real.log_mul (mul_pos hq_pos hr_pos).ne' hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne'] at this
      have hb_eq : bQ.val = (c.bNum : ℝ) / (c.bDen : ℝ) := by simp [bQ, RatQ.val]
      linarith
    have hu_leMax : Real.log (t.1 : ℝ) ≤ maxQ.val := by
      rw [hmax_val]; exact le_min hu_leY hu_leB
    obtain ⟨g, hg, hhas, hlo, hhi⟩ := h1 (Real.log (t.1 : ℝ)) hu_gt hu_leMax
    refine ⟨g, hg, ?_, ?_⟩
    · dsimp [qLoFn]; simp only [hhas, ↓reduceIte]
      have := Real.exp_lt_exp.mpr hlo; rwa [Real.exp_log hq_pos] at this
    · dsimp [qHiFn]; simp only [hhas, ↓reduceIte]
      have := Real.exp_le_exp.mpr hhi; rwa [Real.exp_log hq_pos] at this
  have hCoverZero : (zeroMedTriples N Y).Nonempty → ∃ g ∈ c.switchGroups, incZeroFn g = true := by
    rintro ⟨t, ht⟩
    rcases mem_zeroMedTriples_iff.mp ht with ⟨hq, hr, hs, _, _, _, hqY, hqr, hrs, hprod, _, _⟩
    have hq_pos : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr hq.pos
    have hr_pos : (0 : ℝ) < (t.2.1 : ℝ) := Nat.cast_pos.mpr hr.pos
    have hs_pos : (0 : ℝ) < (t.2.2 : ℝ) := Nat.cast_pos.mpr hs.pos
    have hqY' : yQ.val < Real.log (t.1 : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hqY; rwa [Real.log_exp] at this
    have hrY' : yQ.val < Real.log (t.2.1 : ℝ) := hqY'.trans (Real.log_lt_log hq_pos (by exact_mod_cast hqr))
    have hsY' : yQ.val < Real.log (t.2.2 : ℝ) := hrY'.trans (Real.log_lt_log hr_pos (by exact_mod_cast hrs))
    have hprodR : (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) < (N : ℝ) := by exact_mod_cast hprod
    have hlogp : Real.log (t.1 : ℝ) + Real.log (t.2.1 : ℝ) + Real.log (t.2.2 : ℝ) < Real.log (N : ℝ) := by
      have := Real.log_lt_log (by positivity) hprodR
      rwa [Real.log_mul (mul_pos hq_pos hr_pos).ne' hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne'] at this
    have hb_eq : bQ.val = (c.bNum : ℝ) / (c.bDen : ℝ) := by simp [bQ, RatQ.val]
    have h3y : 3 * yQ.val < bQ.val := by linarith
    rcases h2 h3y with hf | hex
    · exact absurd hf Bool.false_ne_true
    · exact hex
  exact ⟨hCoverOne, hCoverZero,
    switchedTripleSum_le_sum_groups c.mode N hZY c.switchGroups qLoFn qHiFn incZeroFn hCoverOne hCoverZero⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
