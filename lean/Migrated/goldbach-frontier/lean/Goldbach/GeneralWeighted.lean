import Goldbach.GeneralModel
import Goldbach.PowerSavingGap
import Goldbach.PowerSavingShellAuxArc

/-! Transfer from the centered coefficients to the von Mangoldt-weighted count. -/

namespace Goldbach.GeneralTargets

open Finset
open scoped Classical

private lemma addCount_swap {N n : ℕ} (hn : n ≤ N) (a b : ℕ → ℂ) :
    addCount a b N n = addCount b a N n := by
  simp only [addCount, addCount_filter_eq_Icc hn]
  refine sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj k hk heq
    rw [mem_Icc] at hj hk
    omega
  · intro j hj
    refine ⟨n - j, ?_, ?_⟩
    · rw [mem_Icc] at hj ⊢
      omega
    · rw [mem_Icc] at hj
      omega
  · intro j hj
    have hj' := (mem_Icc.mp hj).2
    have hsub : n - (n - j) = j := by omega
    rw [hsub, mul_comm]

private lemma weighted_count_eq {N n : ℕ} (hn : n ≤ N) :
    (addCount vM vM N n).re = goldbachR n := by
  rw [addCount, addCount_filter_eq_Icc hn, goldbachR]
  exact Exc.re_sum_vM_mul _ (fun j => n - j)

private lemma centered_count_re (X n : ℕ) (hn : n ≤ Y X) :
    (addCount (f X) (f X) (Y X) n).re =
      goldbachR n - (addCount (g X) (g X) (Y X) n).re -
        2 * (addCount (f X) (g X) (Y X) n).re := by
  have hsplit : addCount vM vM (Y X) n =
      addCount (f X) (f X) (Y X) n + addCount (g X) (g X) (Y X) n +
        addCount (f X) (g X) (Y X) n + addCount (g X) (f X) (Y X) n := by
    simp only [addCount, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    ring
  rw [addCount_swap hn (g X) (f X)] at hsplit
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re, weighted_count_eq hn] at hre
  linarith only [hre]

private lemma weightTotal_le {X : ℕ} (hX : 1 ≤ X) : W₁ X ≤ 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2 := by
  have hR := PowerSavingShell.cutoff_pos hX
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  calc
    _ ≤ (Q₀ X : ℝ) * W X := (ps_model_weights_of _ hR).2
    _ ≤ x X ^ (1 / 3 : ℝ) * (3 * L X ^ 2) :=
      mul_le_mul (PowerSavingShell.cutoff_le X) (PowerSavingShell.weight_le hX)
        (by unfold W weightBound; positivity) (Real.rpow_nonneg hx.le _)
    _ = _ := by ring

/-- The mixed coefficient and the model count contribute at most an `X^(5/6) L^4` error. -/
theorem weighted_error (H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ X n : ℕ, 3 ≤ X → 1 ≤ n → n ≤ Y X →
      |goldbachR n - (n : ℝ) * singularTrunc (Q₀ X) n - (addCount (f X) (f X) (Y X) n).re| ≤
        K * x X ^ (5 / 6 : ℝ) * L X ^ 4 := by
  obtain ⟨C, hC, hCbound⟩ := ps_mixed_coefficient_of H
  refine ⟨36 + 6 * C, by positivity, ?_⟩
  intro X n hX hn0 hn
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  have hw := weightTotal_le (show 1 ≤ X by omega)
  have hw0 : 0 ≤ W₁ X := by unfold W₁ weightTotal; positivity
  have hpow : x X ^ (2 / 3 : ℝ) ≤ x X ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hsq : W₁ X ^ 2 ≤ 9 * x X ^ (5 / 6 : ℝ) * L X ^ 4 := calc
    _ ≤ (3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) ^ 2 := pow_le_pow_left₀ hw0 hw 2
    _ = 9 * (x X ^ (1 / 3 : ℝ)) ^ 2 * L X ^ 4 := by ring
    _ = 9 * x X ^ (2 / 3 : ℝ) * L X ^ 4 := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
    _ ≤ _ := by gcongr
  have hroot : x X ^ (1 / 3 : ℝ) * Real.sqrt (x X) = x X ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have hmix : W₁ X * (C * Real.sqrt (x X) * L X ^ 2) ≤ (3 * C) * x X ^ (5 / 6 : ℝ) * L X ^ 4 := calc
    _ ≤ (3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) * (C * Real.sqrt (x X) * L X ^ 2) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = (3 * C) * (x X ^ (1 / 3 : ℝ) * Real.sqrt (x X)) * L X ^ 4 := by ring
    _ = _ := by rw [hroot]
  have hmodel : |(addCount (g X) (g X) (Y X) n).re - (n : ℝ) * singularTrunc (Q₀ X) n| ≤
      2 * W₁ X ^ 2 := model_count_approx (R := Q₀ X) hn0 hn
  have hmixed := (Complex.abs_re_le_norm (addCount (f X) (g X) (Y X) n)).trans (hCbound X n hX hn0 hn)
  calc
    _ = |((addCount (g X) (g X) (Y X) n).re - (n : ℝ) * singularTrunc (Q₀ X) n) +
        2 * (addCount (f X) (g X) (Y X) n).re| := by
      congr 1
      rw [centered_count_re X n hn]
      ring
    _ ≤ |(addCount (g X) (g X) (Y X) n).re - (n : ℝ) * singularTrunc (Q₀ X) n| +
        2 * |(addCount (f X) (g X) (Y X) n).re| := by
      simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using abs_add_le
        ((addCount (g X) (g X) (Y X) n).re - (n : ℝ) * singularTrunc (Q₀ X) n)
        (2 * (addCount (f X) (g X) (Y X) n).re)
    _ ≤ 2 * W₁ X ^ 2 + 2 * (W₁ X * (C * Real.sqrt (x X) * L X ^ 2 + W₁ X)) :=
      add_le_add hmodel (mul_le_mul_of_nonneg_left hmixed (by norm_num))
    _ = 4 * W₁ X ^ 2 + 2 * (W₁ X * (C * Real.sqrt (x X) * L X ^ 2)) := by ring
    _ ≤ 4 * (9 * x X ^ (5 / 6 : ℝ) * L X ^ 4) + 2 * ((3 * C) * x X ^ (5 / 6 : ℝ) * L X ^ 4) := by
      gcongr
    _ = _ := by ring

end Goldbach.GeneralTargets
