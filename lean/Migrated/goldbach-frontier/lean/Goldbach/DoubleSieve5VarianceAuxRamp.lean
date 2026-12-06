import Goldbach.DoubleSieve5Profiles
import Goldbach.DoubleSieve5VarianceAuxBox
import Goldbach.DoubleSieve3VarianceWindowGen

/-! The two fixed ramps preserve the additive character-window bound. -/

namespace Goldbach.DS5Variance

open Finset DS5Plan DsV
open scoped Classical

noncomputable section

/-- PLAN §2.6, Step 6, second half, for an arbitrary weight that is bounded by `1`, `c`-Lipschitz
and supported in `(X/8, 2X]`: all clipped windows of `w · α` against the windows of `α` with left
end in `[X/8, 3X]`. -/
private theorem window_weighted_extended (w : ℕ → ℝ) (α : ℕ → ℂ) {X h : ℕ} (hX : 16 ≤ X) (hhX : h ≤ X)
    {c : ℝ} (hw1 : ∀ n, |w n| ≤ 1) (hlip : ∀ n, |w (n + 1) - w n| ≤ c)
    (hsupp : ∀ n, w n ≠ 0 → X / 8 < n ∧ n ≤ 2 * X) :
    ∑ s ∈ range (h + 3 * X), ‖∑ n ∈ cWin (3 * X) h s, ((w n : ℝ) : ℂ) * α n‖ ^ 2 ≤
      2 * (∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + h), α n‖ ^ 2) +
        2 * (h : ℝ) * (c ^ 2 * ∑ m ∈ Ico 1 h, ∑ u ∈ Icc (X / 8) (3 * X),
          ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2) := by
  set U := Icc (X / 8) (3 * X) with hU
  set G : ℕ → ℕ → ℝ := fun m u => ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2 with hG
  have hG0 : ∀ m u, 0 ≤ G m u := fun m u => sq_nonneg _
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hlip 0)
  have hpt : ∀ s ∈ range (h + 3 * X),
      ‖∑ n ∈ cWin (3 * X) h s, ((w n : ℝ) : ℂ) * α n‖ ^ 2 ≤
        2 * (if h ≤ s ∧ s - h ∈ U then G h (s - h) else 0) +
          2 * (h : ℝ) * ∑ m ∈ Ico 1 h, c ^ 2 * (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0) := by
    intro s _
    obtain ⟨a, ha⟩ : ∃ a, a = min (3 * X) (s - h) := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = min (3 * X) s - a := ⟨_, rfl⟩
    have hjh : j ≤ h := by omega
    have hwin : cWin (3 * X) h s = Ioc a (a + j) := by
      unfold cWin
      rw [← ha]
      congr 1
      omega
    rw [hwin]
    refine (window_sq_le w α a j h hjh).trans ?_
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases hw0 : w (a + 1) = 0
      · rw [hw0]
        have : (0 : ℝ) ^ 2 * ‖∑ n ∈ Ioc a (a + j), α n‖ ^ 2 = 0 := by ring
        rw [this]
        split_ifs
        · exact hG0 _ _
        · exact le_rfl
      · obtain ⟨h1, h2⟩ := hsupp _ hw0
        have hfacts : h ≤ s ∧ s - h = a ∧ j = h ∧ X / 8 ≤ a ∧ a ≤ 3 * X := by omega
        obtain ⟨f1, f2, f3, f4, f5⟩ := hfacts
        rw [if_pos ⟨f1, by rw [f2, hU]; exact mem_Icc.mpr ⟨f4, f5⟩⟩, f2, hG, f3]
        have hw2 : w (a + 1) ^ 2 ≤ 1 := by
          have := hw1 (a + 1)
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) this
        exact mul_le_of_le_one_left (sq_nonneg _) hw2
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hterm : ∀ m ∈ Ico 1 j, (w (a + j - m + 1) - w (a + j - m)) ^ 2 *
          ‖∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 ≤
          c ^ 2 * (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0) := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := mem_Ico.mp hm
        by_cases hΔ : w (a + j - m + 1) - w (a + j - m) = 0
        · rw [hΔ]
          have : (0 : ℝ) ^ 2 * ‖∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 = 0 := by ring
          rw [this]
          apply mul_nonneg (sq_nonneg _)
          split_ifs
          · exact hG0 _ _
          · exact le_rfl
        · have hu : X / 8 ≤ a + j - m ∧ a + j - m ≤ 2 * X := by
            by_cases h1 : w (a + j - m + 1) = 0
            · have h2 : w (a + j - m) ≠ 0 := by
                intro h2
                apply hΔ
                rw [h1, h2, sub_zero]
              have := hsupp _ h2
              omega
            · have := hsupp _ h1
              omega
          have hfacts : m ≤ s ∧ s - m = a + j - m ∧ a + j - m + m = a + j ∧ a + j - m ≤ 3 * X := by
            omega
          obtain ⟨f1, f2, f3, f4⟩ := hfacts
          rw [if_pos ⟨f1, by rw [f2, hU]; exact mem_Icc.mpr ⟨hu.1, f4⟩⟩, f2, hG]
          simp only
          rw [f3]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have := hlip (a + j - m)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      calc ∑ m ∈ Ico 1 j, (w (a + j - m + 1) - w (a + j - m)) ^ 2 *
            ‖∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2
          ≤ ∑ m ∈ Ico 1 j, c ^ 2 * (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ m ∈ Ico 1 h, c ^ 2 * (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hjh)
            intro m _ _
            apply mul_nonneg (sq_nonneg _)
            split_ifs
            · exact hG0 _ _
            · exact le_rfl
  calc ∑ s ∈ range (h + 3 * X), ‖∑ n ∈ cWin (3 * X) h s, ((w n : ℝ) : ℂ) * α n‖ ^ 2
      ≤ ∑ s ∈ range (h + 3 * X), (2 * (if h ≤ s ∧ s - h ∈ U then G h (s - h) else 0) +
          2 * (h : ℝ) * ∑ m ∈ Ico 1 h, c ^ 2 *
            (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0)) := Finset.sum_le_sum hpt
    _ = 2 * (∑ s ∈ range (h + 3 * X), (if h ≤ s ∧ s - h ∈ U then G h (s - h) else 0)) +
          2 * (h : ℝ) * (c ^ 2 * ∑ m ∈ Ico 1 h, ∑ s ∈ range (h + 3 * X),
            (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        congr 2
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
    _ ≤ 2 * (∑ u ∈ U, G h u) + 2 * (h : ℝ) * (c ^ 2 * ∑ m ∈ Ico 1 h, ∑ u ∈ U, G m u) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (shift_sum _ h U (G h) (hG0 h)) (by norm_num)
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact Finset.sum_le_sum fun m _ => shift_sum _ m U (G m) (hG0 m)

private theorem enlarge_clipped_sum (w : ℕ → ℝ) (α : ℕ → ℂ) {X h : ℕ}
    (hs : ∀ n, w n ≠ 0 → n ≤ Y X) (s : ℕ) :
    ∑ n ∈ cWin (Y X) h s, ((w n : ℝ) : ℂ) * α n =
      ∑ n ∈ cWin (3 * X) h s, ((w n : ℝ) : ℂ) * α n := by
  apply sum_subset
  · intro n hn
    simp only [cWin, mem_Ioc, Y] at *
    omega
  · intro n hn hnot
    have hz : w n = 0 := by
      by_contra hw
      have hnY := hs n hw
      simp only [cWin, mem_Ioc, Y] at *
      omega
    simp [hz]

/-- Window Abel summation for the exact DS5 Lipschitz constant and either support. -/
theorem ramp_character_window {X h : ℕ} (hX : 16 ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X)
    (w : ℕ → ℝ) (α : ℕ → ℂ) (hw : ∀ n, |w n| ≤ 1)
    (hlip : ∀ n, |w (n + 1) - w n| ≤ 524288 / x X)
    (hs : ∀ n, w n ≠ 0 → X / 8 < n ∧ n ≤ Y X)
    {C ν : ℝ} {K : ℕ} (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hwin : ∀ m, 1 ≤ m → m ≤ h →
      ∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2 ≤
        C * L X ^ K * (x X * m + ν * (m : ℝ) ^ 2)) :
    ∑ s ∈ range (h + Y X), ‖∑ n ∈ cWin (Y X) h s,
        ((Real.log (x X) * w n : ℝ) : ℂ) * α n‖ ^ 2 ≤
      (2 + 2 * 524288 ^ 2) * C * L X ^ (K + 2) * (x X * h + ν * (h : ℝ) ^ 2) := by
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L X := DSBox.one_le_L X (by omega)
  have hl : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg _
  have hl₂ : Real.log (x X) ^ 2 ≤ L X ^ 2 :=
    pow_le_pow_left₀ hl (SieveRangeGap.log_X_le_L (by omega)) _
  let B := C * L X ^ K * (x X * h + ν * (h : ℝ) ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hV (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ h) :
      (∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2) ≤ B := by
    refine (hwin m hm hm').trans ?_
    dsimp [B]
    gcongr
  have hVsum : (∑ m ∈ Ico 1 h, ∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2) ≤
      (h : ℝ) * B := by
    calc _ ≤ ∑ _m ∈ Ico 1 h, B := sum_le_sum fun m hm => hV m (mem_Ico.mp hm).1 (mem_Ico.mp hm).2.le
      _ = ((h - 1 : ℕ) : ℝ) * B := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) hB
  have hratio : (h : ℝ) / x X ≤ 1 := (div_le_one hx).mpr (Nat.cast_le.mpr hhX)
  have hsq := pow_le_one₀ (by positivity : 0 ≤ (h : ℝ) / x X) hratio (n := 2)
  have hA : (h : ℝ) * ((524288 / x X) ^ 2 * ((h : ℝ) * B)) ≤ 524288 ^ 2 * B := by
    calc _ = 524288 ^ 2 * ((h : ℝ) / x X) ^ 2 * B := by ring
      _ ≤ (524288 : ℝ) ^ 2 * 1 * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hB
      _ = _ := by ring
  have hlong := window_weighted_extended w α hX hhX hw hlip (fun n hn => hs n hn)
  have hshort : (∑ s ∈ range (h + Y X), ‖∑ n ∈ cWin (Y X) h s, ((w n : ℝ) : ℂ) * α n‖ ^ 2) ≤
      (2 + 2 * 524288 ^ 2) * B := by
    simp_rw [enlarge_clipped_sum w α (fun n hn => (hs n hn).2)]
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (by unfold Y; omega : h + Y X ≤ h + 3 * X))
      (fun _ _ _ => sq_nonneg _)).trans (hlong.trans ?_)
    have hterm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVsum (sq_nonneg (524288 / x X)))
      (Nat.cast_nonneg h)
    have ht := (hV h hh1 le_rfl)
    linarith [hterm.trans hA]
  have hterm (s : ℕ) : ‖∑ n ∈ cWin (Y X) h s, ((Real.log (x X) * w n : ℝ) : ℂ) * α n‖ ^ 2 =
      Real.log (x X) ^ 2 * ‖∑ n ∈ cWin (Y X) h s, ((w n : ℝ) : ℂ) * α n‖ ^ 2 := by
    simp only [Complex.ofReal_mul, mul_assoc, ← mul_sum, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← mul_sum]
  calc _ ≤ L X ^ 2 * ((2 + 2 * 524288 ^ 2) * B) := mul_le_mul hl₂ hshort
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by dsimp [B]; ring

/-- The unaltered left and right ramps both obey the same character-window transfer. -/
theorem fixed_ramp_character_window (right : Bool) {X h : ℕ} (hX : 16 ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X)
    (α : ℕ → ℂ) {C ν : ℝ} {K : ℕ} (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hwin : ∀ m, 1 ≤ m → m ≤ h →
      ∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2 ≤
        C * L X ^ K * (x X * m + ν * (m : ℝ) ^ 2)) :
    let w := if right then rampRight else rampLeft
    ∑ s ∈ range (h + Y X), ‖∑ n ∈ cWin (Y X) h s,
        ((Real.log (x X) * w X n : ℝ) : ℂ) * α n‖ ^ 2 ≤
      (2 + 2 * 524288 ^ 2) * C * L X ^ (K + 2) * (x X * h + ν * (h : ℝ) ^ 2) := by
  have hw := epsShoulder_pos (X := X) (by omega)
  have hstep (lo hi : ℝ) (n : ℕ) :
      |ramp lo hi (epsShoulder X) (↑(n + 1 : ℕ)) - ramp lo hi (epsShoulder X) n| ≤ 524288 / x X := by
    have he := ramp_abs_sub_le (lo := lo) (hi := hi) hw (↑(n + 1 : ℕ)) n
    simpa [epsShoulder, Nat.cast_add, add_sub_cancel_left, one_div_div] using he
  cases right
  · exact ramp_character_window hX hh1 hhX (rampLeft X) α
      (fun _ => (abs_of_nonneg (ramp_nonneg ..)).trans_le (ramp_le_one ..))
      (fun n => hstep _ _ n) (fun _ hn => rampLeft_support (by omega) hn) hC hν hwin
  · exact ramp_character_window hX hh1 hhX (rampRight X) α
      (fun _ => (abs_of_nonneg (ramp_nonneg ..)).trans_le (ramp_le_one ..))
      (fun n => hstep _ _ n) (fun _ hn => rampRight_support (by omega) hn) hC hν hwin

end

end Goldbach.DS5Variance

