import Goldbach.DoubleSieve6Defs
import Goldbach.DoubleSieve5ProfilesAuxRamp

/-! The shared inward ramps and their common lattice overlap. -/

namespace Goldbach.DS6

open Finset

noncomputable section

def Slot.other : Slot → Slot
  | .left => .right
  | .right => .left

def Slot.ends (s : Slot) (X : ℕ) : ℝ × ℝ :=
  match s with
  | .left => (x X / 4, x X / 2)
  | .right => (x X / 2, x X)

def Slot.support (s : Slot) (X : ℕ) : Finset ℕ :=
  dsIv (match s with | .left => false | .right => true) X

theorem cutoff_eq_ramp (s : Slot) (X n : ℕ) :
    commonCutoff s X n = DS5Plan.ramp ((s.ends X).1 + x X / 1000)
      ((s.ends X).2 - x X / 1000) (x X / 1000) n := by
  cases s <;> simp only [commonCutoff, Slot.ends, trapezoid, DS5Plan.ramp] <;>
    congr 4 <;> ring

theorem cutoff_nonneg (s : Slot) (X n : ℕ) : 0 ≤ commonCutoff s X n := by
  rw [cutoff_eq_ramp]
  exact DS5Plan.ramp_nonneg ..

theorem cutoff_le_one (s : Slot) (X n : ℕ) : commonCutoff s X n ≤ 1 := by
  rw [cutoff_eq_ramp]
  exact DS5Plan.ramp_le_one ..

theorem cutoff_eq_one (s : Slot) {X n : ℕ} (hX : 0 < X)
    (hlo : (s.ends X).1 + x X / 1000 ≤ n)
    (hhi : (n : ℝ) ≤ (s.ends X).2 - x X / 1000) : commonCutoff s X n = 1 := by
  rw [cutoff_eq_ramp]
  exact DS5Plan.ramp_eq_one (div_pos (Nat.cast_pos.mpr hX) (by norm_num)) hlo hhi

theorem cutoff_bounds (s : Slot) {X n : ℕ} (hX : 0 < X)
    (h : commonCutoff s X n ≠ 0) :
    (s.ends X).1 < (n : ℝ) ∧ (n : ℝ) < (s.ends X).2 := by
  have hw : 0 < x X / 1000 := div_pos (Nat.cast_pos.mpr hX) (by norm_num)
  rw [cutoff_eq_ramp] at h
  constructor
  · by_contra! hn
    apply h (DS5Plan.ramp_eq_zero_of_le hw ?_)
    linarith
  · by_contra! hn
    apply h (DS5Plan.ramp_eq_zero_of_ge hw ?_)
    linarith

theorem cutoff_support (s : Slot) {X n : ℕ} (hX : 0 < X)
    (h : commonCutoff s X n ≠ 0) : n ∈ s.support X := by
  obtain ⟨hlo, hhi⟩ := cutoff_bounds s hX h
  cases s
  · change (X : ℝ) / 4 < n at hlo
    change (n : ℝ) < (X : ℝ) / 2 at hhi
    have h₁ : X < 4 * n := by exact_mod_cast (show (X : ℝ) < 4 * n by linarith)
    have h₂ : 2 * n < X := by exact_mod_cast (show 2 * (n : ℝ) < X by linarith)
    simp only [Slot.support, dsIv, dsLo, dsHi, Bool.false_eq_true, if_false, mem_Ioc]
    omega
  · change (X : ℝ) / 2 < n at hlo
    change (n : ℝ) < (X : ℝ) at hhi
    have h₁ : X < 2 * n := by exact_mod_cast (show (X : ℝ) < 2 * n by linarith)
    have h₂ : n < X := by exact_mod_cast hhi
    simp only [Slot.support, dsIv, dsLo, dsHi, if_true, mem_Ioc]
    omega

theorem cutoff_window_support (s : Slot) {X n : ℕ} (hX : 0 < X)
    (h : commonCutoff s X n ≠ 0) : X / 8 < n ∧ n ≤ X := by
  have hn := cutoff_support s hX h
  cases s <;>
    simp [Slot.support, dsIv, dsLo, dsHi] at hn <;> omega

theorem cutoff_succ_bound (s : Slot) {X : ℕ} (hX : 0 < X) (n : ℕ) :
    |commonCutoff s X (n + 1) - commonCutoff s X n| ≤ 1000 / x X := by
  rw [cutoff_eq_ramp, cutoff_eq_ramp]
  have hw : 0 < x X / 1000 := div_pos (Nat.cast_pos.mpr hX) (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one, one_div_div] using
    DS5Plan.ramp_abs_sub_le (lo := (s.ends X).1 + x X / 1000)
      (hi := (s.ends X).2 - x X / 1000) hw (↑(n + 1 : ℕ)) n

theorem cutoff_regular (s : Slot) : DS5Plan.ProfileRegular (commonCutoff s) := by
  refine ⟨2000, by norm_num, 3, le_rfl, fun X hX => ⟨?_, ?_⟩⟩
  · intro n _
    exact ⟨cutoff_nonneg s X n, (cutoff_le_one s X n).trans (by norm_num)⟩
  calc
    _ ≤ ∑ _n ∈ Icc 1 (Y X), 1000 / x X := sum_le_sum fun n _ => cutoff_succ_bound s (by omega) n
    _ = 2000 := by
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Y, x, Nat.cast_mul,
        Nat.cast_ofNat]
      have hx : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp <;> norm_num

/-- The common overlap used in every model term. -/
def cutoffOverlap (X N : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 (Y X), commonCutoff .left X j * commonCutoff .right X (N - j)

theorem cutoffOverlap_lower {X N : ℕ} (hX : 32 ≤ X) (hlo : X < N) (hhi : N ≤ X + X / 4) :
    x X / 5 ≤ cutoffOverlap X N := by
  let a := x X / 4 + x X / 1000
  let b := x X / 2 - x X / 1000
  let J := Ioc ⌊a⌋₊ ⌊b⌋₊
  have hx : (32 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hn₀ : x X < (N : ℝ) := by unfold x; exact_mod_cast hlo
  have hn₁ : (N : ℝ) ≤ x X + x X / 4 := by
    have hq : (X / 4 : ℕ) * 4 ≤ X := Nat.div_mul_le_self _ _
    have hqr : ((X / 4 : ℕ) : ℝ) * 4 ≤ x X := by unfold x; exact_mod_cast hq
    have hNr : (N : ℝ) ≤ x X + ((X / 4 : ℕ) : ℝ) := by unfold x; exact_mod_cast hhi
    linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hjBounds (j : ℕ) (hj : j ∈ J) : a ≤ j ∧ (j : ℝ) ≤ b := by
    obtain ⟨h₀, h₁⟩ := mem_Ioc.mp hj
    have hj₀ : a < (j : ℝ) := by
      by_contra! hj
      exact (not_le_of_gt h₀) (Nat.le_floor hj)
    exact ⟨hj₀.le, (Nat.le_floor_iff (ha.trans hab)).mp h₁⟩
  have hjY : J ⊆ Icc 1 (Y X) := by
    intro j hj
    obtain ⟨h₀, h₁⟩ := mem_Ioc.mp hj
    have hjX : j ≤ X := by
      have : (j : ℝ) ≤ (X : ℝ) := (hjBounds j hj).2.trans (by change b ≤ x X; dsimp [b]; linarith)
      exact_mod_cast this
    exact mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩
  have hplateau (j : ℕ) (hj : j ∈ J) :
      commonCutoff .left X j * commonCutoff .right X (N - j) = 1 := by
    obtain ⟨h₀, h₁⟩ := hjBounds j hj
    have hjN : j ≤ N := by
      have : (j : ℝ) ≤ (N : ℝ) := h₁.trans (by dsimp [b]; linarith)
      exact_mod_cast this
    have hr₀ : (Slot.ends .right X).1 + x X / 1000 ≤ ((N - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjN]
      dsimp [Slot.ends, b] at h₁ ⊢
      linarith
    have hr₁ : ((N - j : ℕ) : ℝ) ≤ (Slot.ends .right X).2 - x X / 1000 := by
      rw [Nat.cast_sub hjN]
      dsimp [Slot.ends, a] at h₀ ⊢
      linarith
    simp [cutoff_eq_one .left (by omega) h₀ h₁, cutoff_eq_one .right (by omega) hr₀ hr₁]
  have hcount : (J.card : ℝ) = (⌊b⌋₊ : ℝ) - (⌊a⌋₊ : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hab)]
  calc
    x X / 5 ≤ (J.card : ℝ) := by
      rw [hcount]
      have hfa := Nat.floor_le ha
      have hfb := Nat.lt_floor_add_one b
      dsimp [a, b] at hfa hfb
      linarith
    _ = ∑ j ∈ J, commonCutoff .left X j * commonCutoff .right X (N - j) := by
      rw [sum_congr rfl hplateau, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ cutoffOverlap X N :=
      sum_le_sum_of_subset_of_nonneg hjY fun j _ _ =>
        mul_nonneg (cutoff_nonneg .left X j) (cutoff_nonneg .right X (N - j))

end

end Goldbach.DS6
