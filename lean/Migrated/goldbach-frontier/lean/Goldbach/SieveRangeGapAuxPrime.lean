import Goldbach.SieveRangeDefs
import Goldbach.MajorArcSqrtAuxCharacter
import Goldbach.PowerSavingGapAuxPrime

/-! Nonprincipal prime prefixes with the square root at the prefix endpoint. -/

namespace Goldbach

open Finset
open scoped Classical

namespace SieveRangeGap

private lemma prefix_summation (a : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (w i : ℂ) * a i) =
      (w n : ℂ) * (∑ i ∈ range n, a i) +
        ∑ i ∈ range n, ((w i - w (i + 1) : ℝ) : ℂ) * (∑ j ∈ range (i + 1), a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (f := fun i => (w i : ℂ) * a i), ih,
      sum_range_succ (f := fun i =>
        ((w i - w (i + 1) : ℝ) : ℂ) * (∑ j ∈ range (i + 1), a j)),
      sum_range_succ (f := a), Complex.ofReal_sub]
    ring

private lemma norm_weighted_prefix (a : ℕ → ℂ) (w : ℕ → ℝ) (hw : Antitone w) (n : ℕ)
    (hn : 0 ≤ w n) (B : ℝ) (hB : ∀ k ≤ n, ‖∑ i ∈ range k, a i‖ ≤ B) :
    ‖∑ i ∈ range n, (w i : ℂ) * a i‖ ≤ B * w 0 := by
  have htel (k : ℕ) : (∑ i ∈ range k, (w i - w (i + 1))) = w 0 - w k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  rw [prefix_summation]
  calc
    _ ≤ ‖(w n : ℂ) * (∑ i ∈ range n, a i)‖ +
        ∑ i ∈ range n, ‖((w i - w (i + 1) : ℝ) : ℂ) * (∑ j ∈ range (i + 1), a j)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ w n * B + ∑ i ∈ range n, (w i - w (i + 1)) * B := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left (hB n le_rfl) hn
      · refine sum_le_sum fun i hi => ?_
        have hdiff := sub_nonneg.mpr (hw (Nat.le_succ i))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (hB (i + 1) (mem_range.mp hi)) hdiff
    _ = _ := by rw [← sum_mul, htel n]; ring

private lemma prime_prefix_as_range (f : ℕ → ℂ) (y : ℕ) :
    (∑ q ∈ (Icc 1 y).filter Nat.Prime, f q) =
      ∑ i ∈ range (y - 1), if (2 + i).Prime then f (2 + i) else 0 := by
  have hset : (Icc 1 y).filter Nat.Prime = (Ico 2 (y + 1)).filter Nat.Prime := by
    ext q
    simp only [mem_filter, mem_Icc, mem_Ico]
    exact ⟨fun h => ⟨⟨h.2.two_le, by omega⟩, h.2⟩, fun h => ⟨⟨by omega, by omega⟩, h.2⟩⟩
  rw [hset, sum_filter, Finset.sum_Ico_eq_sum_range, show y + 1 - 2 = y - 1 by omega]

lemma log_X_le_L {X : ℕ} (hX : 1 ≤ X) : Real.log (x X) ≤ L X := by
  have hx : (1 : ℝ) ≤ x X := Nat.one_le_cast.mpr hX
  have h := Real.log_le_log (show 0 < x X by positivity) (show x X ≤ 2 * x X by linarith)
  unfold L
  linarith only [h]

end SieveRangeGap

open SieveRangeGap PowerSavingGap

/-- Remove proper prime powers and apply finite partial summation to the GRH prefix. -/
theorem sr_prime_character_of : sr_prime_character := by
  intro H
  obtain ⟨K, hK, hGRH⟩ := majorArc_character_bound H
  refine ⟨2 * (4 * K + 2), by positivity, ?_⟩
  intro X _hX d _ hd χ hχ y _hy hyY
  let onPrime (q : ℕ) : ℂ := (Real.log (q : ℝ) : ℂ) * χ (q : ZMod d)
  have hweighted (j : ℕ) (hj : 2 ≤ j) (hjY : j ≤ Y X) :
      ‖∑ q ∈ (Icc 1 j).filter Nat.Prime, onPrime q‖ ≤
        (4 * K + 2) * Real.sqrt j * L X ^ 2 := by
    have hlog : Real.log (2 * (d : ℝ) * j) ≤ 2 * L X := by
      have hm := majorArc_log_mono (q := (d : ℝ)) (Q := x X) (X := (j : ℝ)) (Y := 2 * x X)
        (Nat.one_le_cast.mpr (NeZero.pos d)) (Nat.cast_le.mpr hd) (Nat.ofNat_le_cast.mpr hj)
        (by rw [← cast_Y]; exact Nat.cast_le.mpr hjY)
      rw [show 2 * x X * (2 * x X) = (2 * x X) ^ 2 by ring, Real.log_pow] at hm
      norm_num at hm
      unfold L
      linarith only [hm]
    have hlog₀ : 0 ≤ Real.log (2 * (d : ℝ) * j) :=
      zero_le_one.trans (majorArc_log_one_le (Nat.one_le_cast.mpr (NeZero.pos d))
        (Nat.ofNat_le_cast.mpr hj))
    have hVM := hGRH d χ j 0 hj (by norm_num)
    simp only [hχ, if_false, sub_zero, expSum, mul_zero, e, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one, abs_zero, add_zero, Real.sqrt_one] at hVM
    have hsplit : (∑ q ∈ Icc 1 j, vM q * χ (q : ZMod d)) =
        (∑ q ∈ (Icc 1 j).filter Nat.Prime, onPrime q) +
          ∑ q ∈ Icc 1 j, (Exc.npL q : ℂ) * χ (q : ZMod d) := by
      rw [sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by
        by_cases hq : q.Prime
        · simp [vM, onPrime, Exc.npL, hq, ArithmeticFunction.vonMangoldt_apply_prime]
        · simp [vM, Exc.npL, hq]
    have hnp : ‖∑ q ∈ Icc 1 j, (Exc.npL q : ℂ) * χ (q : ZMod d)‖ ≤
        2 * Real.sqrt j * Real.log (j : ℝ) := by
      have hi : Icc 1 j = Ioc 0 j := by
        ext q
        simp only [mem_Icc, mem_Ioc]
        omega
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := Exc.npL) fun q _ => ?_).trans ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Exc.npL_nonneg q)]
        exact mul_le_of_le_one_right (Exc.npL_nonneg q) (χ.norm_le_one _)
      · rw [hi]
        exact Exc.sum_npL_le (by omega)
    have hjlog : Real.log (j : ℝ) ≤ L X ^ 2 := by
      have h := Real.log_le_log (Nat.cast_pos.mpr (show 0 < j by omega)) (Nat.cast_le.mpr hjY)
      rw [cast_Y] at h
      have hL : 1 ≤ L X := one_le_L X
      unfold L at hL ⊢
      nlinarith only [h, hL, sq_nonneg (Real.log (2 * x X))]
    rw [eq_sub_of_add_eq hsplit.symm]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ K * Real.sqrt j * (2 * L X) ^ 2 + 2 * Real.sqrt j * (L X ^ 2) :=
        add_le_add (hVM.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlog₀ hlog 2) (by positivity)))
          (hnp.trans (mul_le_mul_of_nonneg_left hjlog (by positivity)))
      _ = _ := by ring
  let a (i : ℕ) : ℂ := if (2 + i).Prime then onPrime (2 + i) else 0
  let w (i : ℕ) : ℝ := (Real.log ((2 + i : ℕ) : ℝ))⁻¹
  have hlogpos (i : ℕ) : 0 < Real.log ((2 + i : ℕ) : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hw : Antitone w := by
    intro i j hij
    exact inv_anti₀ (hlogpos i) (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.add_le_add_left hij 2)))
  have hw₀ : w 0 ≤ 2 := by
    change (Real.log (2 : ℝ))⁻¹ ≤ 2
    rw [inv_le_iff_one_le_mul₀ (by linarith only [Real.log_two_gt_d9])]
    linarith only [Real.log_two_gt_d9]
  let B := (4 * K + 2) * Real.sqrt y * L X ^ 2
  have hB : ∀ k ≤ y - 1, ‖∑ i ∈ range k, a i‖ ≤ B := by
    intro k hk
    by_cases hk₀ : k = 0
    · simp [hk₀, B, show 0 ≤ (4 * K + 2) * Real.sqrt (y : ℝ) * L X ^ 2 by positivity]
    · have hky : k + 1 ≤ y := by omega
      have h := hweighted (k + 1) (by omega) (hky.trans hyY)
      rw [prime_prefix_as_range onPrime (k + 1),
        Nat.add_sub_cancel] at h
      exact h.trans (by dsimp only [B]; gcongr)
  have hsum : (∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)) =
      ∑ i ∈ range (y - 1), (w i : ℂ) * a i := by
    rw [prime_prefix_as_range _ y]
    refine sum_congr rfl fun i _ => ?_
    by_cases hp : (2 + i).Prime
    · simp only [a, w, onPrime, if_pos hp, Complex.ofReal_inv]
      rw [← mul_assoc, inv_mul_cancel₀, one_mul]
      exact Complex.ofReal_ne_zero.mpr (hlogpos i).ne'
    · simp [a, hp]
  rw [hsum]
  calc
    _ ≤ B * w 0 := norm_weighted_prefix a w hw (y - 1)
      (inv_nonneg.mpr (hlogpos _).le) B hB
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left hw₀ (by dsimp [B]; positivity)
    _ ≤ _ := by
      have hL := pow_le_pow_right₀ (one_le_L X) (show 2 ≤ (3 : ℕ) by norm_num)
      dsimp only [B]
      rw [show (4 * K + 2) * Real.sqrt (y : ℝ) * L X ^ 2 * 2 =
        (2 * (4 * K + 2)) * Real.sqrt y * L X ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hL (by positivity)

end Goldbach
