import GRHCompact
import Goldbach.Digits
import Goldbach.ShortIntervals
import Goldbach.DualFamily
import Goldbach.DualFamilyComplement
import Goldbach.Challenge
import Goldbach.EnergyThird
import Goldbach.EnergyThirdChecks
import Goldbach.Main2Corollaries
import Goldbach.Main2Pointwise
import Goldbach.Main5
import Goldbach.Main7
import Goldbach.Main9
import Goldbach.PowerSavingRange
import Goldbach.Linnik4
import Goldbach.WindowDensityStmt
import Goldbach.ThirdSummand

/-!
# Unconditional companion theorems (direct import of GRH `Main`)

Consolidates the unconditional companion results (digits, short intervals, dual family,
energy corollaries, sum/difference exceptional sets, stretched-exponential bounds,
progressions, representation theorems, Linnik four powers of two, character sums,
major arcs, window density, and sparse third summands) by direct application to
`LFunction_eq_zero_re : DirichletLZerosOnLine` from `Main`. No stand-in axiom is declared.
-/

namespace Goldbach.Unconditional

open Goldbach Finset Filter
open Goldbach.Digits Goldbach.DualFamily
open GoldbachBridge.GRHTransfer

/-! ## Digit restriction -/

theorem goldbach_unconditional_digit_restricted :
    ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p a : ℕ, p.Prime ∧ b ∉ Nat.digits g a ∧ p + a = N :=
  Goldbach.goldbach_digit_restricted LFunction_eq_zero_re

/-- The von Mangoldt weighted count with its singular factor and normalized error. -/
theorem goldbach_unconditional_digit_restricted_count :
    ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        |digitLam g b N - singA g b N * ((g : ℝ) - 1) ^ kdig g N| ≤
          ε * ((g : ℝ) - 1) ^ kdig g N :=
  Goldbach.goldbach_digit_restricted_count LFunction_eq_zero_re

/-! ## Log-square short intervals and window density -/

theorem goldbach_unconditional_short_interval_log_square :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
      ∃ n : ℕ, x < n ∧ (n : ℝ) ≤ x + C * Real.log x ^ 2 ∧ Even n ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n :=
  Goldbach.goldbach_short_interval_log_square LFunction_eq_zero_re

theorem goldbach_unconditional_short_interval_count :
    ∃ (A c : ℝ) (x₀ : ℕ), 1 ≤ A ∧ 0 < c ∧ ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ,
      A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (h : ℝ) → h ≤ x →
      c * (x : ℝ) * h / Real.log (x : ℝ) ^ 2 ≤
        ∑ n ∈ Ioc x (x + h), ((mellinCentralGoldbachPairs x n).card : ℝ) :=
  Goldbach.goldbach_short_interval_count LFunction_eq_zero_re

/-- A positive proportion of a qualifying interval consists of even sums of two primes. -/
theorem goldbach_unconditional_short_interval_positive_proportion :
    ∃ (A κ : ℝ) (x₀ : ℕ), 1 ≤ A ∧ 0 < κ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ,
      A * (1 + Real.log (4 * (x : ℝ))) ^ 2 ≤ (h : ℝ) → h ≤ x →
      ∃ S : Finset ℕ, κ * h ≤ (S.card : ℝ) ∧
        ∀ n ∈ S, x < n ∧ n ≤ x + h ∧ Even n ∧
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  classical
  obtain ⟨A, κ, x₀, hA, hκ, hcard⟩ :=
    Goldbach.goldbach_short_interval_positive_proportion LFunction_eq_zero_re
  refine ⟨A, κ, x₀, hA, hκ, fun x hx h hmin hmax => ?_⟩
  refine ⟨(Ioc x (x + h)).filter (fun n =>
    Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n), hcard x hx h hmin hmax, ?_⟩
  intro n hn
  simpa only [Finset.mem_filter, Finset.mem_Ioc, and_assoc] using hn

/-- Every interval `(x, x + C log² x]` contains at least `c log² x` even sums of two primes. -/
theorem goldbach_unconditional_window_density :
    ∃ (C c : ℝ) (x₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ x : ℝ, (x₀ : ℝ) ≤ x →
      c * Real.log x ^ 2 ≤ ((goldbachNumbersIn ⌊x⌋₊ ⌊x + C * Real.log x ^ 2⌋₊).card : ℝ) :=
  Goldbach.goldbach_window_density LFunction_eq_zero_re

/-! ## Prime ratios in the unit group -/

theorem goldbach_unconditional_iff_neg_one_mem_or_double (N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) ↔
      ((-1 : (ZMod N)ˣ) ∈ ratioSet N ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p) :=
  Goldbach.DualFamily.goldbach_iff_neg_one_mem_or_double N hN

/-- There is `C > 0` such that for every `N ≥ 3` all but `C (log N)^5` units mod `N` are ratios
of two primes:
`∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
  (((Finset.univ : Finset (ZMod N)ˣ) \ ratioSet N).card : ℝ) ≤ C * Real.log N ^ 5`.

The statement is given by its name in `Goldbach.Challenge` and not written out here, because this
file imports the proof of the Riemann hypothesis for Dirichlet `L`-functions, which declares a
classical decidability instance globally; written out here, `Finset.univ : Finset (ZMod N)ˣ` would
carry a different `Fintype` instance than in `Goldbach.Challenge`. See
`Goldbach.DualFamilyComplement`. -/
theorem dual_family_exceptional_unconditional :
    Goldbach.Challenge.dual_family_exceptional_unconditional_stmt :=
  Goldbach.DualFamily.dual_family_exceptional_sdiff LFunction_eq_zero_re

/-! ## Exponent `1/3` energy corollaries -/

theorem goldbach_unconditional_energy_two_third (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(1 / 3 + ε)) :=
  Goldbach.goldbach_energy_two_third LFunction_eq_zero_re ε hε

theorem goldbach_unconditional_exceptional_third_of_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ (1 / 3 + ε) :=
  Goldbach.goldbach_exceptional_third_of_energy LFunction_eq_zero_re ε hε

/-! ## Exceptional sets for sums, differences, and power saving -/

theorem goldbach_unconditional_exceptional_half :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B :=
  Goldbach.goldbach_exceptional_half LFunction_eq_zero_re

theorem goldbach_unconditional_diffAt_exceptional_half :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B :=
  Goldbach.goldbach_diffAt_exceptional_half LFunction_eq_zero_re

theorem goldbach_unconditional_diff_exceptional_half_range :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B :=
  Goldbach.goldbach_diff_exceptional_half_range LFunction_eq_zero_re

theorem goldbach_unconditional_diff_exceptional_half :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (1 / 2 : ℝ) * (Real.log Y) ^ B :=
  Goldbach.goldbach_diff_exceptional_half LFunction_eq_zero_re

theorem goldbach_unconditional_signed_exceptional_half :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log X) ^ B :=
  Goldbach.goldbach_signed_exceptional_half LFunction_eq_zero_re

theorem goldbach_unconditional_sum_exceptional :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (2 / 3 : ℝ) * (Real.log X) ^ 5 :=
  Goldbach.goldbach_sum_exceptional LFunction_eq_zero_re

theorem goldbach_unconditional_diff_exceptional :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (2 / 3 : ℝ) * (Real.log Y) ^ 5 :=
  Goldbach.goldbach_diff_exceptional LFunction_eq_zero_re

theorem goldbach_unconditional_signed_exceptional :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (2 / 3 : ℝ) * (Real.log X) ^ 5 :=
  Goldbach.goldbach_signed_exceptional LFunction_eq_zero_re

theorem goldbach_unconditional_sum_exceptional_three_quarters :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log X) ^ 4 :=
  Goldbach.goldbach_sum_exceptional_three_quarters LFunction_eq_zero_re

theorem goldbach_unconditional_diff_exceptional_three_quarters :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((diffFailures X Y).card : ℝ) ≤ C * (Y : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ 4 :=
  Goldbach.goldbach_diff_exceptional_three_quarters LFunction_eq_zero_re

theorem goldbach_unconditional_signed_exceptional_three_quarters :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((signedFailures X (8 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log X) ^ 4 :=
  Goldbach.goldbach_signed_exceptional_three_quarters LFunction_eq_zero_re

theorem goldbach_unconditional_power_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ ((49 : ℝ) / 100) :=
  Goldbach.goldbach_power_saving LFunction_eq_zero_re

theorem goldbach_unconditional_power_saving_range (c : ℝ) (hc : 0 < c) (hc' : c < 1 / 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c) :=
  Goldbach.goldbach_power_saving_range LFunction_eq_zero_re c hc hc'

theorem goldbach_unconditional_power_saving_third (c : ℝ) (hc : 0 < c) (hc' : c < 1 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c) :=
  Goldbach.goldbach_power_saving_third LFunction_eq_zero_re c hc hc'

/-! ## Stretched-exponential savings -/

theorem goldbach_unconditional_subroot :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  Goldbach.goldbach_subroot_grh LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_diff :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  Goldbach.goldbach_subroot_diff_grh LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_both :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
        C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  Goldbach.goldbach_subroot_both_grh LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_sixth :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  Goldbach.goldbach_subroot_sixth LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_diff_sixth :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  Goldbach.goldbach_subroot_diff_sixth LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_both_sixth :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
        C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  Goldbach.goldbach_subroot_both_sixth LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_fifth :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ))) :=
  Goldbach.goldbach_subroot_fifth LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_diff_fifth :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ))) :=
  Goldbach.goldbach_subroot_diff_fifth LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_both_fifth :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X ∪ diffFailuresAt X).card : ℝ) ≤
        C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ))) :=
  Goldbach.goldbach_subroot_both_fifth LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_quarter :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) :=
  Goldbach.goldbach_subroot_quarter LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_diff_quarter :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) :=
  Goldbach.goldbach_subroot_diff_quarter LFunction_eq_zero_re

theorem goldbach_unconditional_subroot_both_quarter :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X ∪ diffFailuresAt X).card : ℝ) ≤
        C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) :=
  Goldbach.goldbach_subroot_both_quarter LFunction_eq_zero_re

/-! ## Progressions and local additive energy -/

theorem goldbach_unconditional_sum_energy :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ), 3 ≤ X → A ⊆ sumFailures X →
      ((A.card : ℝ)) ^ 4 ≤
        C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ) :=
  Goldbach.goldbach_sum_energy LFunction_eq_zero_re

theorem goldbach_unconditional_diff_energy :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ), 3 ≤ X → A ⊆ diffFailuresAt X →
      ((A.card : ℝ)) ^ 4 ≤
        C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ) :=
  Goldbach.goldbach_diff_energy LFunction_eq_zero_re

theorem goldbach_unconditional_small_energy_sets :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ) (κ : ℝ), 3 ≤ X → A ⊆ sumFailures X →
      0 ≤ κ → (Finset.addEnergy A A : ℝ) ≤ κ * (A.card : ℝ) ^ 2 →
      ((A.card : ℝ)) ^ 2 ≤ C * κ * Real.sqrt X * (Real.log (2 * X)) ^ B :=
  Goldbach.goldbach_small_energy_sets LFunction_eq_zero_re

theorem goldbach_unconditional_progression_sum :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      (((range H).filter (fun j => n₀ + d * j ∈ sumFailures X)).card : ℝ) ≤
        C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B :=
  Goldbach.goldbach_progression_sum LFunction_eq_zero_re

theorem goldbach_unconditional_progression_diff :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      (((range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X)).card : ℝ) ≤
        C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B :=
  Goldbach.goldbach_progression_diff LFunction_eq_zero_re

theorem goldbach_unconditional_progression_sum_sqrt :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      (((range H).filter (fun j => n₀ + d * j ∈ sumFailures X)).card : ℝ) ≤
        C * Real.sqrt H * (Real.log (2 * X)) ^ B :=
  Goldbach.goldbach_progression_sum_sqrt LFunction_eq_zero_re

theorem goldbach_unconditional_progression_diff_sqrt :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      (((range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X)).card : ℝ) ≤
        C * Real.sqrt H * (Real.log (2 * X)) ^ B :=
  Goldbach.goldbach_progression_diff_sqrt LFunction_eq_zero_re

theorem goldbach_unconditional_row_sum_energy :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
      A ⊆ (range H).filter (fun j => n₀ + d * j ∈ sumFailures X) →
      (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ) :=
  Goldbach.goldbach_row_sum_energy LFunction_eq_zero_re

theorem goldbach_unconditional_row_diff_energy :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
      A ⊆ (range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X) →
      (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ) :=
  Goldbach.goldbach_row_diff_energy LFunction_eq_zero_re

theorem goldbach_unconditional_progression_contains_sum :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (∀ j, j < L → Even (n₀ + d * j) ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X) →
      C * (Real.log (2 * X)) ^ B < (L : ℝ) →
      ∃ j, j < L ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n₀ + d * j :=
  Goldbach.goldbach_progression_contains_sum LFunction_eq_zero_re

theorem goldbach_unconditional_progression_contains_diff :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (∀ j, j < L → Even (n₀ + d * j) ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X) →
      C * (Real.log (2 * X)) ^ B < (L : ℝ) →
      ∃ j, j < L ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + (n₀ + d * j) = q :=
  Goldbach.goldbach_progression_contains_diff LFunction_eq_zero_re

theorem goldbach_unconditional_nearby_both :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n d J : ℕ), Even n → 0 < d →
      C * (Real.log (2 * n)) ^ B < (J : ℝ) → 4 * d * J ≤ n →
      ∃ j, 1 ≤ j ∧ j ≤ J ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * d * j) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * d * j) = q) :=
  Goldbach.goldbach_nearby_both LFunction_eq_zero_re

/-! ## Representation theorems and Linnik four powers of two -/

theorem goldbach_unconditional_three_primes :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Odd n →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n :=
  Goldbach.goldbach_three_primes LFunction_eq_zero_re

theorem goldbach_unconditional_four_primes :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p + q + r + s = n :=
  Goldbach.goldbach_four_primes LFunction_eq_zero_re

theorem goldbach_unconditional_plus_two_squares :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2 :=
  Goldbach.goldbach_plus_two_squares LFunction_eq_zero_re

theorem goldbach_unconditional_plus_two_squares_diff :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q :=
  Goldbach.goldbach_plus_two_squares_diff LFunction_eq_zero_re

theorem goldbach_unconditional_plus_two_squares_both :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q) :=
  Goldbach.goldbach_plus_two_squares_both LFunction_eq_zero_re

/-- Every sufficiently large even `N` is a sum of two primes and four powers of two. -/
theorem linnik_four_powers_grh_unconditional :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ,
        Nat.Prime p ∧ Nat.Prime q ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
        p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ = N :=
  Goldbach.linnik_four_powers_grh LFunction_eq_zero_re

theorem linnik_four_powers_grh_weighted_unconditional :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (Goldbach.Linnik4.margin4 (Goldbach.Linnik4.cls N) - ε) * Goldbach.Linnik.scale N ≤
        Goldbach.Linnik4.TW N) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (5 / 1000 : ℝ) * Goldbach.Linnik.scale N ≤
        Goldbach.Linnik.primeCount N 4 :=
  Goldbach.linnik_four_powers_grh_weighted LFunction_eq_zero_re

/-- An arbitrary sparse third summand: any set `B` of more than `C·N^θ` (`θ > 11/84`) admissible
`b` contains one with `N = p + q + b`. -/
theorem goldbach_unconditional_third_summand :
    ∀ θ : ℝ, (11 / 84 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (B : Finset ℕ),
        (∀ b ∈ B, 2 * b ≤ N ∧ Even (N - b) ∧ 6 ≤ N - b) → C * (N : ℝ) ^ θ < (B.card : ℝ) →
          ∃ b ∈ B, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q + b = N :=
  Goldbach.goldbach_third_summand LFunction_eq_zero_re

/-- Every sufficiently large odd number is a sum of three primes (from the third-summand route). -/
theorem three_primes_unconditional :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N :=
  Goldbach.three_primes_of_large_odd LFunction_eq_zero_re

/-- Every sufficiently large number is a sum of two primes and a `k`-th power, for each `1 ≤ k ≤ 7`. -/
theorem two_primes_and_kth_power_unconditional :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ m ∧ p + q + m ^ k = N :=
  Goldbach.two_primes_and_kth_power LFunction_eq_zero_re

/-! ## Character sums and major arcs -/

theorem goldbach_unconditional_moving_window : MovingWindowBound :=
  Goldbach.goldbach_moving_window LFunction_eq_zero_re

theorem charSumBound_unconditional : ∃ K : ℝ, 0 < K ∧ CharSumBound K :=
  Goldbach.charSumBound_of_GRH LFunction_eq_zero_re

theorem majorArcBound_unconditional :
    ∃ K : ℝ, 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * (Real.log (2 * q * N)) ^ 2 :=
  Goldbach.majorArcBound LFunction_eq_zero_re

theorem majorArcSqrtBound_log_sq_unconditional :
    ∃ K : ℝ, 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N → |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 :=
  Goldbach.majorArcSqrtBound_log_sq LFunction_eq_zero_re

end Goldbach.Unconditional
