import Goldbach.LinnikMassAuxRow
import Goldbach.LinnikMassAuxWindow
import Goldbach.SieveRangeLevelsAuxFourier

namespace Goldbach

open Finset Filter Linnik LinnikMass MeasureTheory
open scoped Classical

noncomputable section

/-- Integrate each off-diagonal row term on the shell before spending its coefficient. -/
theorem lk_integrated_row_of (hBad : lk_bad_measure) : lk_integrated_row := by
  intro hGRH
  obtain ⟨C, hC, hstep⟩ := lk_step_variance_of hGRH
  obtain ⟨Xd, _, hdiv⟩ := sr_divisor_budget_of (loss/2) (by norm_num [loss, slack])
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop Xd, lk_shell_of hBad hGRH,
    eventually_log_le (1024*C) (loss/2) 5 (by norm_num [loss, slack])] with
    X hX hXd hshell hlog M Z ρ _ hZ hZX hs hReal
  have hx := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hL : 0 ≤ L X := zero_le_one.trans (TypeI.one_le_L X)
  let weight (α : ℝ) := ‖F X α‖ ^ 2
  let v (D : ℤ) (n' : ℕ) (α : ℝ) := ‖dirBlock Z (((D.natAbs / n' : ℕ) : ℝ)*α)‖
  let A := ρ.support.erase 0
  have hweight : Continuous weight := (continuous_F X).norm.pow 2
  have hv (D : ℤ) (n' : ℕ) : Continuous (v D n') := by unfold v; fun_prop
  have hrow := continuous_row M Z ρ hReal
  have hlog₀ : (1024*C)*L X^5 ≤ x X ^ (loss/2) := by
    simpa only [abs_of_pos (show 0 < 1024*C by positivity)] using hlog
  have hdir (D : ℤ) (hD : D ∈ A) (n' : ℕ) (hn' : n' ∈ rowDivisors Z D) :
      (∫ α in shell X, weight α * v D n' α ∂haar) ≤ 1024*C*x X*L X^5 := by
    obtain ⟨hD₀, hDρ⟩ := mem_erase.mp hD
    obtain ⟨hn'Z, hdiv'⟩ := mem_filter.mp hn'
    have hn'₀ : 0 < n' := hZ.trans (mem_Ico.mp hn'Z).1
    have hD₁ : 0 < D.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hD₀)
    let d := D.natAbs / n'
    have hd : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hD₁ hdiv') hn'₀
    have hprod : Z*d ≤ X := calc
      _ ≤ n'*d := Nat.mul_le_mul_right d (mem_Ico.mp hn'Z).1
      _ = D.natAbs := by rw [mul_comm, Nat.div_mul_cancel hdiv']
      _ ≤ X := hs D hDρ
    have hdX : d ≤ X := (Nat.le_mul_of_pos_left _ hZ).trans hprod
    exact shell_dirBlock_bound hX hZ hZX hd hprod hC (hstep X d · hX hd)
      fun α hα => hshell.2.2 α hα d hd hdX
  have hsum (D : ℤ) (hD : D ∈ A) :
      (∑ n' ∈ rowDivisors Z D, ∫ α in shell X, weight α * v D n' α ∂haar) ≤
        x X ^ (1+loss) := by
    obtain ⟨hD₀, hDρ⟩ := mem_erase.mp hD
    have hD₁ : 0 < D.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hD₀)
    have hD₄ : D.natAbs ≤ 4*X := by have := hs D hDρ; omega
    have hsub : rowDivisors Z D ⊆ D.natAbs.divisors := fun n' hn' =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp hn').2, hD₁.ne'⟩
    have hcard : ((rowDivisors Z D).card : ℝ) ≤ x X ^ (loss/2) :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (hdiv X hXd D.natAbs hD₁ hD₄)
    calc
      _ ≤ ∑ _n' ∈ rowDivisors Z D, 1024*C*x X*L X^5 :=
        sum_le_sum fun n' hn' => hdir D hD n' hn'
      _ = ((rowDivisors Z D).card : ℝ) * (1024*C*x X*L X^5) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ x X ^ (loss/2) * (x X * x X ^ (loss/2)) := by
        refine mul_le_mul hcard ?_ (by positivity) (by positivity)
        calc
          1024*C*x X*L X^5 = x X * ((1024*C)*L X^5) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog₀ hx.le
      _ = x X ^ (loss/2) * (x X ^ (1 : ℝ) * x X ^ (loss/2)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  calc
    _ ≤ ∫ α in shell X, ∑ D ∈ A, ‖ρ D‖ *
          ∑ n' ∈ rowDivisors Z D, weight α * v D n' α ∂haar := by
      apply integral_mono (integrable_haar_restrict (by fun_prop) _)
        (integrable_haar_restrict (by fun_prop) _)
      intro α
      have he :
          weight α * (∑ D ∈ A, ‖ρ D‖ * ∑ n' ∈ rowDivisors Z D, v D n' α) =
            ∑ D ∈ A, ‖ρ D‖ * ∑ n' ∈ rowDivisors Z D, weight α * v D n' α := by
        simp only [mul_sum]
        refine sum_congr rfl fun D _ => sum_congr rfl fun n' _ => ?_
        ring
      exact (mul_le_mul_of_nonneg_left (row_majorized_by_divisors M Z ρ hZ hReal α)
        (sq_nonneg _)).trans_eq he
    _ = ∑ D ∈ A, ‖ρ D‖ *
          ∑ n' ∈ rowDivisors Z D, ∫ α in shell X, weight α * v D n' α ∂haar := by
      rw [integral_finsetSum _ (fun _ _ => integrable_haar_restrict (by fun_prop) _)]
      refine sum_congr rfl fun D _ => ?_
      rw [integral_const_mul, integral_finsetSum _ (fun _ _ => integrable_haar_restrict (by fun_prop) _)]
    _ ≤ ∑ D ∈ A, ‖ρ D‖ * x X ^ (1+loss) :=
      sum_le_sum fun D hD => mul_le_mul_of_nonneg_left (hsum D hD) (norm_nonneg _)
    _ ≤ x X ^ (1+loss) * wiener ρ := by
      rw [← sum_mul, wiener, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun D _ _ => norm_nonneg (ρ D)) (by positivity)

end
end Goldbach
