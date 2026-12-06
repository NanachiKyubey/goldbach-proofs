import Goldbach.DoubleSieveSignsR
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-! The discrete mass of the original trapezoid, with the two shoulders charged at their area. -/

namespace Goldbach.Ds4Am

open MeasureTheory Set

noncomputable section

private lemma taper_left {X : ℕ} (hx : 0 < x X) {t : ℝ} (ht : t ≤ x X / 2) :
    dsRw X t = max 0 (min 1 ((t - (x X / 4 - x X / 1024)) / (x X / 1024))) := by
  have h : 1 ≤ (x X / 2 + x X / 1024 - t) / (x X / 1024) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [dsRw, min_left_comm, min_eq_left h, min_comm]

private lemma taper_right {X : ℕ} (hx : 0 < x X) {t : ℝ} (ht : x X / 4 ≤ t) :
    dsRw X t = max 0 (min 1 ((x X / 2 + x X / 1024 - t) / (x X / 1024))) := by
  have h : 1 ≤ (t - (x X / 4 - x X / 1024)) / (x X / 1024) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [dsRw, ← min_assoc, min_eq_left h]

private lemma taper_continuous (X : ℕ) : Continuous (dsRw X) := by
  unfold dsRw
  fun_prop

private lemma taper_integral {X : ℕ} (hx100 : 100 ≤ x X) :
    (∫ t in (1 : ℝ)..(Y X : ℝ), dsRw X t) = x X / 4 + x X / 1024 := by
  let d : ℝ := x X / 1024
  let a : ℝ := x X / 4
  let b : ℝ := x X / 2
  let l : ℝ := a - d
  let r : ℝ := b + d
  have hx : 0 < x X := by linarith
  have hX : 0 < X := by unfold x at hx; exact_mod_cast hx
  have hd : 0 < d := by dsimp [d]; positivity
  have hla : l ≤ a := by dsimp [l]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hbr : b ≤ r := by dsimp [r]; linarith
  have h1l : 1 ≤ l := by dsimp [l, a, d]; linarith
  have hrY : r ≤ (Y X : ℝ) := by
    unfold Y
    push_cast
    dsimp [r, b, d, x]
    linarith [show (0 : ℝ) ≤ X by positivity]
  have hc := (taper_continuous X).intervalIntegrable (μ := volume)
  have hzero {t : ℝ} (ht : t ≤ l ∨ r ≤ t) : dsRw X t = 0 := by
    by_contra h
    have hs := DsM1.dsRw_support hX h
    rcases ht with ht | ht
    · exact (not_lt_of_ge ht) hs.1
    · exact (not_lt_of_ge ht) hs.2
  have hbefore : (∫ t in (1 : ℝ)..l, dsRw X t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht
      rw [uIcc_of_le h1l] at ht
      exact hzero (Or.inl ht.2)
  have hafter : (∫ t in r..(Y X : ℝ), dsRw X t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht
      rw [uIcc_of_le hrY] at ht
      exact hzero (Or.inr ht.1)
  have hleft : (∫ t in l..a, dsRw X t) = d / 2 := by
    have heq : EqOn (dsRw X) (fun t => (t - l) / d) (uIcc l a) := by
      intro t ht
      rw [uIcc_of_le hla] at ht
      rw [taper_left hx (ht.2.trans hab)]
      change max 0 (min 1 ((t - l) / d)) = _
      have h1 : (t - l) / d ≤ 1 := by rw [div_le_iff₀ hd]; dsimp [l]; linarith [ht.2]
      rw [min_eq_right h1, max_eq_right (div_nonneg (sub_nonneg.mpr ht.1) hd.le)]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun t : ℝ => t)
        (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [l]
    field_simp
    ring
  have hmid : (∫ t in a..b, dsRw X t) = b - a := by
    rw [intervalIntegral.integral_congr (g := fun _ => 1)]
    · exact integral_one
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact DsM1.dsRw_eq_one hX ht.1 ht.2
  have hright : (∫ t in b..r, dsRw X t) = d / 2 := by
    have heq : EqOn (dsRw X) (fun t => (r - t) / d) (uIcc b r) := by
      intro t ht
      rw [uIcc_of_le hbr] at ht
      rw [taper_right hx (hab.trans ht.1)]
      change max 0 (min 1 ((r - t) / d)) = _
      have h1 : (r - t) / d ≤ 1 := by rw [div_le_iff₀ hd]; dsimp [r]; linarith [ht.1]
      rw [min_eq_right h1, max_eq_right (div_nonneg (sub_nonneg.mpr ht.2) hd.le)]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (g := fun t : ℝ => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    dsimp [r]
    field_simp
    ring
  have hsplit (s t u : ℝ) :=
    intervalIntegral.integral_add_adjacent_intervals (hc s t) (hc t u)
  rw [← hsplit 1 r (Y X), ← hsplit 1 b r, ← hsplit 1 a b, ← hsplit 1 l a,
    hbefore, hleft, hmid, hright, hafter]
  dsimp [a, b, d]
  ring

/-- Split the sum at a plateau integer and charge each side to adjacent unit intervals. -/
theorem taper_sum_le {X : ℕ} (hx100 : 100 ≤ x X) :
    ∑ n ∈ Finset.Icc 1 (Y X), dsRw X n ≤ 257 / 256 * (x X / 4) + 2 := by
  have hx : 0 < x X := by linarith
  have hd : 0 < x X / 1024 := by positivity
  let m : ℕ := ⌊x X / 2⌋₊
  have hmb : (m : ℝ) ≤ x X / 2 := Nat.floor_le (by positivity)
  have hma : x X / 4 ≤ (m : ℝ) := by
    have hm := Nat.sub_one_lt_floor (x X / 2)
    change x X / 2 - 1 < (m : ℝ) at hm
    linarith
  have hm1 : 1 ≤ m := by
    have h : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast h
  have hmY : m ≤ Y X := by
    have h : (m : ℝ) ≤ (Y X : ℝ) := by unfold Y; push_cast; unfold x at hmb hx; linarith
    exact_mod_cast h
  have hmono : MonotoneOn (dsRw X) (Set.Icc ((1 : ℕ) : ℝ) (m : ℝ)) := by
    intro s hs t ht hst
    rw [taper_left hx (hs.2.trans hmb), taper_left hx (ht.2.trans hmb)]
    gcongr
  have hanti : AntitoneOn (dsRw X) (Set.Icc (m : ℝ) (Y X : ℝ)) := by
    intro s hs t ht hst
    rw [taper_right hx (hma.trans hs.1), taper_right hx (hma.trans ht.1)]
    gcongr
  have hleft := hmono.sum_le_integral_Ico hm1
  simp only [Nat.cast_one] at hleft
  have hright := hanti.sum_le_integral_Ico hmY
  have hshift : (∑ n ∈ Finset.Ico m (Y X), dsRw X ((n + 1 : ℕ) : ℝ)) =
      ∑ n ∈ Finset.Ico (m + 1) (Y X + 1), dsRw X n :=
    Finset.sum_Ico_add' (fun n : ℕ => dsRw X n) m (Y X) 1
  rw [hshift] at hright
  have hsum : (∑ n ∈ Finset.Icc 1 (Y X), dsRw X n) =
      (∑ n ∈ Finset.Ico 1 m, dsRw X n) + dsRw X m +
        ∑ n ∈ Finset.Ico (m + 1) (Y X + 1), dsRw X n := by
    have hb1 : 1 ≤ m + 1 := by omega
    have hbY : m + 1 ≤ Y X + 1 := by omega
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_consecutive _ hb1 hbY,
      Finset.sum_Ico_succ_top hm1]
  have hc := (taper_continuous X).intervalIntegrable (μ := volume)
  have hInt := intervalIntegral.integral_add_adjacent_intervals (hc 1 m) (hc m (Y X))
  rw [taper_integral hx100] at hInt
  rw [hsum]
  linarith [DsM1.dsRw_le_one X m]

end

end Goldbach.Ds4Am
