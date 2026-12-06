import Goldbach.DoubleSieve4Defs
import Goldbach.SieveRange4GapAuxLevels
import Goldbach.SieveRange4Closing

/-! # Double sieve 4 · A2w: the prime side as a whole factor

`ds4_prime_whole`: the four generic properties (`ds4WholeNorm`, `ds4WholeLow`, `ds4WholeEnv`,
`dsWholeWindow`) hold for the prime side by the stage-1 theorems `sr_global_norms_of`, `sr_low_arc_of` with
`low_arc_mean_le`, `sr_step_envelope_of`, `sr_window_mass_of`. This is `DoubleSieveProfilePrime` with
`DSParams → DS4Params`, `dsTheta → ds4Theta`: the prime-side parameters are `ν = 1/30`,
`r = min(a - 83/641, 1/15)/4`, `ε = r/1000`, and the only numerical input is
`2ε + ν/2 + 1/100 ≤ a` (`a > 83/641`, `ε ≤ 1/60000`). -/

namespace Goldbach

open Finset
open PowerSavingShell (one_le_x one_le_L)
open scoped Classical

noncomputable section

namespace DoubleSieve4Whole

lemma primeSide_nu (p : DS4Params) : srNu p.primeSide = 1 / 30 := by
  show (4 / 15 : ℝ) / 8 = 1 / 30
  norm_num

lemma primeSide_eps_le (p : DS4Params) : srEps p.primeSide ≤ 1 / 60000 := by
  have h : p.primeSide.a - p.primeSide.t ≤ 1 / 15 := by
    show (4 / 15 : ℝ) + min (p.layoutProxy.a - p.layoutProxy.t) (1 / 15) - 4 / 15 ≤ 1 / 15
    have := min_le_right (p.layoutProxy.a - p.layoutProxy.t) (1 / 15 : ℝ)
    linarith
  unfold srEps srLambda srR
  linarith

lemma primeSide_eps_pos (p : DS4Params) : 0 < srEps p.primeSide := by
  have h := p.primeSide.t_lt_a
  unfold srEps srLambda srR
  linarith

end DoubleSieve4Whole

open DoubleSieve4Whole

/-- The prime side as a whole factor (`ds4_prime_whole`). -/
theorem ds4_prime_whole_of : ds4_prime_whole := by
  intro H
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- global norm
    refine ⟨4, by norm_num, fun p => ?_⟩
    obtain ⟨X₁, hX₁, h⟩ := sr_global_norms_of sr_signs_of p.primeSide
    exact ⟨X₁, hX₁, fun X hX => (h X hX).1⟩
  · -- low arcs of the spectrum
    intro p
    obtain ⟨Xl, hXl, hLow⟩ := sr_low_arc_of H p.primeSide
    obtain ⟨Xb, -, hB⟩ := ps_log_budget_of 1 (1 / 200) 10 (by norm_num)
    refine ⟨max Xl Xb, hXl.trans (le_max_left _ _), fun X hX A hA => ?_⟩
    have hXl' : Xl ≤ X := (le_max_left _ _).trans hX
    have hXb' : Xb ≤ X := (le_max_right _ _).trans hX
    have hX3 : 3 ≤ X := hXl.trans hXl'
    have hX1 : 1 ≤ X := by omega
    have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
    have hCard : x X ^ p.a ≤ m A := by rw [m, hA.2]; exact Nat.le_ceil _
    have hm : 0 < m A := (Real.rpow_pos_of_pos hx _).trans_le hCard
    have hNonempty : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hm)
    have hSupp : A ⊆ Icc X (Y X) := by
      intro n hn
      have h2 := (mem_filter.mp (hA.1 hn)).1
      exact mem_Icc.mpr (Exc.mem_sumFailures.mp h2).1
    have hCount := sr_spectrum_size_of X A hX3 hNonempty hSupp
    have hexp : 2 * srEps p.primeSide + srNu p.primeSide / 2 + 1 / 100 ≤ p.a := by
      have h1 := primeSide_eps_le p
      have h2 := p.gap
      have h3 : ds4Theta = 83 / 641 := rfl
      rw [primeSide_nu p]
      linarith
    have h := SieveRange4Gap.low_arc_mean_le hX3 hexp hCard hCount (hLow X hXl')
    refine h.trans ?_
    have hbud : L X ^ 10 ≤ x X ^ (1 / 200 : ℝ) := by simpa using hB X hXb'
    have hx100 : 0 < x X ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hx _
    rw [div_le_iff₀ hx100]
    calc x X * L X ^ 10 ≤ x X * x X ^ (1 / 200 : ℝ) := mul_le_mul_of_nonneg_left hbud hx.le
      _ = x X ^ ((1 - 1 / 200 : ℝ) + 1 / 100) := by
          rw [show ((1 - 1 / 200 : ℝ) + 1 / 100) = 1 + 1 / 200 by norm_num,
            Real.rpow_add hx, Real.rpow_one]
      _ = x X ^ (1 - 1 / 200 : ℝ) * x X ^ (1 / 100 : ℝ) := Real.rpow_add hx _ _
  · -- one envelope for every step
    intro p
    obtain ⟨X₁, hX₁, h⟩ :=
      sr_step_envelope_of sr_divisor_budget_of sr_second_arc_of p.primeSide
    exact ⟨X₁, hX₁, fun X hX k hk hB d hd hdX => h X hX k hk hB d hd hdX⟩
  · -- step-window mass
    obtain ⟨C, hC, h⟩ := sr_window_mass_of H
    refine ⟨C, 4, hC, fun X d hX hd hdX w G Z hw hw2 hG hZ => ?_⟩
    have hX1 : 1 ≤ X := by omega
    have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
    have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX1)
    refine (h X d hX hd hdX w G Z hw hw2 hG hZ).trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
      (mul_nonneg (mul_nonneg hC.le hx.le) (pow_nonneg hL.le 4))

end

end Goldbach
