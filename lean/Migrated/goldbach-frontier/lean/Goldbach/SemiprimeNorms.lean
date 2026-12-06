import Goldbach.SemiprimeMass
import Goldbach.SemiprimeArcs
import Goldbach.SieveRangeShellAuxFourier
import Goldbach.ModelCount

/-! Full-grid square norms for the centered prime and the semiprime transforms. -/

namespace Goldbach.Semiprime

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

private lemma log_x_le_L {X : ℕ} (hx : 0 < x X) : Real.log (x X) ≤ L X := by
  have h := Real.log_le_log hx (show x X ≤ 2 * x X by linarith only [hx])
  unfold L
  linarith only [h]

lemma eventually_L_ge (C : ℝ) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → C ≤ L X := by
  obtain ⟨X₀, hLog⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.eventually_ge_atTop C).natCast_atTop)
  refine ⟨max 3 X₀, le_max_left _ _, fun X hX => ?_⟩
  exact (hLog X (by omega)).trans (log_x_le_L (Nat.cast_pos.mpr (by omega)))

theorem centered_norms (p : SemiprimeParams) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁,
      gridMean (P X) (grid (P X)) (spF₀ X p) ≤ K * (x X * L X) := by
  obtain ⟨C, hC, hSelberg⟩ := selbergGLog
  let K := 4 * (Real.log 4 + 4) + 4 * C + 1
  obtain ⟨Xe, hXe, hBudget⟩ := ps_log_budget_of 36 (1 / 2) 4 (by norm_num)
  have hK : 0 < K := by dsimp [K]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity
  refine ⟨K, hK, Xe, hXe, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL := one_le_L hX1
  have hL0 : 0 ≤ L X := zero_le_one.trans hL
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  let R := spCutoff X p
  have hR : 1 ≤ R := Semiprime.cutoff_pos hX1 p
  have hR2 : (R : ℝ) ^ 2 ≤ Real.sqrt (x X) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg R) (cutoff_le_quarter hX1 p) 2).trans_eq (by
      rw [← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow]
      norm_num)
  have hW2 : weightBound R ^ 2 ≤ 9 * L X ^ 4 :=
    (pow_le_pow_left₀ (by unfold weightBound; positivity) (cutoff_weight_le hX1 p) 2).trans_eq
      (by ring)
  have hbudget : 36 * L X ^ 4 ≤ Real.sqrt (x X) := by
    rw [Real.sqrt_eq_rpow]
    simpa using hBudget X (by omega)
  have hError : 4 * ((R : ℝ) * weightBound R) ^ 2 ≤ x X := calc
    _ = 4 * ((R : ℝ) ^ 2 * weightBound R ^ 2) := by rw [mul_pow]
    _ ≤ 4 * (Real.sqrt (x X) * (9 * L X ^ 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hR2 hW2 (sq_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    _ = (36 * L X ^ 4) * Real.sqrt (x X) := by ring
    _ ≤ Real.sqrt (x X) * Real.sqrt (x X) := mul_le_mul_of_nonneg_right hbudget (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hx.le
  have hPrime : ∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2 ≤ (Real.log 4 + 4) * (Y X : ℝ) * L X := by
    have hlog : Real.log (Y X : ℝ) ≤ L X := by rw [hY]; unfold L; linarith
    exact (Exc.sum_vM_sq_le _).trans (mul_le_mul_of_nonneg_left hlog
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); positivity))
  have hModel : ∑ n ∈ Icc 1 (Y X), ‖model R n‖ ^ 2 ≤
      (Y X : ℝ) * (C * L X) + 2 * ((R : ℝ) * weightBound R) ^ 2 := by
    have hG := (hSelberg R hR).trans (mul_le_mul_of_nonneg_left (cutoff_log_le hX1 p) hC.le)
    exact (modelL2Bound R (Y X) (weightBound R) hR (ps_model_weights_of R hR).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) le_rfl)
  have hErr' : x X ≤ x X * L X := le_mul_of_one_le_right hx.le hL
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ‖spf₀ X p n‖ ^ 2 := full_grid_parseval X _
    _ ≤ ∑ n ∈ Icc 1 (Y X), 2 * (‖vM n‖ ^ 2 + ‖model R n‖ ^ 2) := by
      refine sum_le_sum fun n hn => ?_
      simpa only [spf₀, hn, if_true, sub_eq_add_neg, norm_neg] using
        Fourier.norm_add_sq_le_two (vM n) (-model R n)
    _ = 2 * ((∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2) + ∑ n ∈ Icc 1 (Y X), ‖model R n‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ K * (x X * L X) := by
      rw [hY] at hPrime hModel
      dsimp only [K]
      nlinarith only [hPrime, hModel, hError, hErr']

theorem global_norms (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁,
      gridMean (P X) (grid (P X)) (spF₀ X p) ≤ 4 * x X * L X ^ 2 ∧
      gridMean (P X) (grid (P X)) (spWhat X p.γ) ≤ 4 * x X * L X ^ 2 := by
  obtain ⟨K, hK, Xn, hXn, hnorm⟩ := centered_norms p
  obtain ⟨Xz, _, hZ⟩ := eventually_z_square p
  obtain ⟨Xm, _, hmass⟩ := mass_bounds H p
  obtain ⟨Xl, _, hlarge⟩ := eventually_L_ge K
  refine ⟨max Xn (max Xz (max Xm Xl)), hXn.trans (le_max_left _ _), fun X hX => ?_⟩
  have hX3 : 3 ≤ X := by omega
  have hL := SieveRangePieces.one_le_L hX3
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  constructor
  · calc
      _ ≤ K * (x X * L X) := hnorm X (by omega)
      _ ≤ L X * (x X * L X) := mul_le_mul_of_nonneg_right (hlarge X (by omega)) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hx.le (sq_nonneg (L X))]
  · have hI : srI X ⊆ Icc 1 (Y X) := fun _ hk => mem_Icc.mpr (SieveRangePieces.mem_I_bounds hk)
    calc
      _ = ∑ n ∈ Icc 1 (Y X), ‖spWeightC X p.γ n‖ ^ 2 := full_grid_parseval X _
      _ = ∑ n ∈ srI X, spWeight X p.γ n ^ 2 := by
        rw [← sum_subset hI (f := fun n => ‖spWeightC X p.γ n‖ ^ 2) (fun n _ hn => by
          simp [spWeightC, spWeight, hn])]
        exact sum_congr rfl fun n _ => by
          rw [spWeightC, Complex.norm_of_nonneg (weight_nonneg X p.γ n)]
      _ ≤ L X ^ 2 * spMass X p.γ := square_mass hX3 (hZ X (by omega))
      _ ≤ L X ^ 2 * (x X / 5) := mul_le_mul_of_nonneg_left (hmass X (by omega)).2 (sq_nonneg _)
      _ ≤ _ := by nlinarith only [mul_nonneg hx.le (sq_nonneg (L X))]

end

end Goldbach.Semiprime
