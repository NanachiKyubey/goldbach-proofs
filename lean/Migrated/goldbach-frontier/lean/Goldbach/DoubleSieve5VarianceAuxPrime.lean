import Goldbach.DoubleSieve5Defs
import Goldbach.SieveRange4GapAuxLevels
import Goldbach.SieveRange4Closing

/-! The prime side supplies the same whole-factor interface as the two ramp factors. -/

namespace Goldbach

open Finset DS5Plan
open PowerSavingShell (one_le_x one_le_L)
open scoped Classical

noncomputable section

private theorem ds5_primeSideEps (p : Params) : srEps p.primeSide = p.r / 1000 := by
  change ((4 / 15 + 4 * p.r - 4 / 15) / 4 / 10 / 100 : ℝ) = p.r / 1000
  ring

private theorem ds5_primeSideNu (p : Params) : srNu p.primeSide = 1 / 30 := by
  change (4 / 15 : ℝ) / 8 = 1 / 30
  norm_num

/-- The prime transform satisfies the frozen norm, low-arc, step-envelope and
window inputs at the same DS5 parameters as both compensation factors. -/
theorem ds5_prime_whole_of : DS5Plan.primeWhole := by
  intro H
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨4, by norm_num, fun p => ?_⟩
    obtain ⟨X₀, hX₀, h⟩ := sr_global_norms_of sr_signs_of p.primeSide
    exact ⟨X₀, hX₀, fun X hX => (h X hX).1⟩
  · intro p
    obtain ⟨Xl, hXl, hLow⟩ := sr_low_arc_of H p.primeSide
    obtain ⟨Xb, _, hB⟩ := ps_log_budget_of 1 (1 / 200) 10 (by norm_num)
    refine ⟨max Xl Xb, hXl.trans (le_max_left ..), fun X hX A hA => ?_⟩
    have hXl' := (le_max_left Xl Xb).trans hX
    have hXb' := (le_max_right Xl Xb).trans hX
    have hX₃ := hXl.trans hXl'
    have hx : 0 < x X := zero_lt_one.trans_le (one_le_x (by omega))
    have hCard : x X ^ p.a ≤ m A := by rw [m, hA.2]; exact Nat.le_ceil _
    have hNonempty : A.Nonempty := card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx _).trans_le hCard))
    have hSupp : A ⊆ Icc X (Y X) := by
      intro n hn
      exact mem_Icc.mpr (Exc.mem_sumFailures.mp (mem_filter.mp (hA.1 hn)).1).1
    have hCount := sr_spectrum_size_of X A hX₃ hNonempty hSupp
    have hExponent : 2 * srEps p.primeSide + srNu p.primeSide / 2 + 1 / 100 ≤ p.a := by
      rw [ds5_primeSideEps, ds5_primeSideNu]
      have hθ : (29 / 225 : ℝ) < p.a := p.gap
      linarith [p.r_le]
    have h := SieveRange4Gap.low_arc_mean_le hX₃ hExponent hCard hCount (hLow X hXl')
    refine h.trans ?_
    have hbud : L X ^ 10 ≤ x X ^ (1 / 200 : ℝ) := by simpa using hB X hXb'
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
    calc x X * L X ^ 10 ≤ x X * x X ^ (1 / 200 : ℝ) := mul_le_mul_of_nonneg_left hbud hx.le
      _ = x X ^ ((1 - 1 / 200 : ℝ) + 1 / 100) := by
        rw [show ((1 - 1 / 200 : ℝ) + 1 / 100) = 1 + 1 / 200 by norm_num,
          Real.rpow_add hx, Real.rpow_one]
      _ = x X ^ (1 - 1 / 200 : ℝ) * x X ^ (1 / 100 : ℝ) := Real.rpow_add hx _ _
  · refine ⟨fun p => srEps p.primeSide, fun p => ⟨le_rfl, ?_, ?_⟩⟩
    · change srEps p.primeSide ≤ 2 * srEps p.primeSide
      rw [ds5_primeSideEps]
      linarith [p.r_pos]
    · obtain ⟨X₀, hX₀, h⟩ := sr_step_envelope_of sr_divisor_budget_of sr_second_arc_of p.primeSide
      exact ⟨X₀, hX₀, fun X hX k hk hB d hd hdX => h X hX k hk hB d hd hdX⟩
  · obtain ⟨C, hC, h⟩ := sr_window_mass_of H
    refine ⟨C, 4, hC, fun X d hX hd hdX w G Z hw hw2 hG hZ => ?_⟩
    have hx : 0 < x X := zero_lt_one.trans_le (one_le_x (by omega))
    have hL : 0 < L X := zero_lt_one.trans_le (one_le_L (by omega))
    refine (h X d hX hd hdX w G Z hw hw2 hG hZ).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
      (mul_nonneg (mul_nonneg hC.le hx.le) (pow_nonneg hL.le 4))

end

end Goldbach
