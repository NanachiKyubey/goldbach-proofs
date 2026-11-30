import Mathlib

/-!
Prime power part `ψ - θ` below `25e-9 * x / log x` for `log x ≥ 3000`.

The analytic input is Mathlib's `Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log`:
`|ψ x - θ x| ≤ 2 √x log x` for `1 ≤ x`.  Everything else is elementary real
analysis: with `L = log x ≥ 3000` we have `√x = exp (L/2)`, and the Taylor lower
bound `exp u ≥ u^6 / 6!` (Mathlib's `Real.sum_le_exp_of_nonneg`) gives
`exp (L/2) ≥ L^6 / 46080`, so that `2 L^2 ≤ 25e-9 * exp (L/2)`.  Multiplying by
`√x` and dividing by `log x > 0` yields the required bound.
-/

namespace Conjectures.Cuts.Task82329b277cdc667a471bad24_aux

theorem exp_pow_six {u : ℝ} (hu : 0 ≤ u) : u ^ 6 / 720 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 7
  have hmem : (6 : ℕ) ∈ Finset.range 7 := by decide
  have hsingle : u ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range 7, u ^ i / ((Nat.factorial i : ℕ) : ℝ) := by
    refine Finset.single_le_sum (s := Finset.range 7)
      (f := fun i : ℕ => u ^ i / ((Nat.factorial i : ℕ) : ℝ)) (fun i _ => ?_) hmem
    exact div_nonneg (pow_nonneg hu _) (Nat.cast_nonneg _)
  have h6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num
  rw [h6] at hsingle
  exact hsingle.trans h

theorem numeric (L : ℝ) (hL : 3000 ≤ L) : 2 * L ^ 2 ≤ 25e-9 * Real.exp (L / 2) := by
  have hpos : 0 < L := by linarith
  have hL4 : (3000 : ℝ) ^ 4 ≤ L ^ 4 := by
    have h0 : (0 : ℝ) ≤ 3000 := by norm_num
    exact pow_le_pow_left₀ h0 hL 4
  have hkey : (92160 : ℝ) ≤ 25e-9 * L ^ 4 := by
    have h : (92160 : ℝ) ≤ 25e-9 * (3000 : ℝ) ^ 4 := by norm_num
    have hstep : 25e-9 * (3000 : ℝ) ^ 4 ≤ 25e-9 * L ^ 4 :=
      mul_le_mul_of_nonneg_left hL4 (by norm_num)
    linarith
  have hexp : L ^ 6 / 46080 ≤ Real.exp (L / 2) := by
    have h := exp_pow_six (show 0 ≤ L / 2 by linarith)
    have heq : L ^ 6 / 46080 = (L / 2) ^ 6 / 720 := by ring
    rw [heq]
    exact h
  have h2 : 2 * L ^ 2 ≤ 25e-9 * (L ^ 6 / 46080) := by
    have heq : 25e-9 * (L ^ 6 / 46080) = (25e-9 * L ^ 4) * L ^ 2 / 46080 := by ring
    rw [heq]
    have hm := mul_le_mul_of_nonneg_right hkey (sq_nonneg L)
    nlinarith
  linarith

end Conjectures.Cuts.Task82329b277cdc667a471bad24_aux

theorem Conjectures.Cuts.Task82329b277cdc667a471bad24 :
    ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 →
      Chebyshev.psi x1 - Chebyshev.theta x1 ≤ 25e-9 * x1 / Real.log x1 := by
  intro x1 hx hL
  have hx1 : (1 : ℝ) ≤ x1 := by linarith
  have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  have hLpos : 0 < Real.log x1 := by linarith
  have hstep : Chebyshev.psi x1 - Chebyshev.theta x1 ≤
      2 * Real.sqrt x1 * Real.log x1 := (le_abs_self _).trans habs
  have hsq : Real.sqrt x1 * Real.sqrt x1 = x1 := Real.mul_self_sqrt (by linarith)
  have hsqrt : Real.sqrt x1 = Real.exp (Real.log x1 / 2) := by
    have hex : Real.exp (Real.log x1) = x1 := Real.exp_log (by linarith)
    conv_lhs => rw [← hex]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hkey : 2 * Real.log x1 ^ 2 ≤ 25e-9 * Real.sqrt x1 := by
    rw [hsqrt]
    exact Conjectures.Cuts.Task82329b277cdc667a471bad24_aux.numeric (Real.log x1) hL
  have hmul : 2 * Real.sqrt x1 * (Real.log x1 * Real.log x1) ≤ 25e-9 * x1 := by
    calc 2 * Real.sqrt x1 * (Real.log x1 * Real.log x1)
        = (2 * Real.log x1 ^ 2) * Real.sqrt x1 := by ring
      _ ≤ 25e-9 * Real.sqrt x1 * Real.sqrt x1 :=
          mul_le_mul_of_nonneg_right hkey (Real.sqrt_nonneg x1)
      _ = 25e-9 * x1 := by rw [mul_assoc, hsq]
  have hfinal : 2 * Real.sqrt x1 * Real.log x1 ≤ 25e-9 * x1 / Real.log x1 := by
    rw [le_div_iff₀ hLpos]
    have heq : 2 * Real.sqrt x1 * Real.log x1 * Real.log x1 =
        2 * Real.sqrt x1 * (Real.log x1 * Real.log x1) := by ring
    linarith
  exact hstep.trans hfinal
