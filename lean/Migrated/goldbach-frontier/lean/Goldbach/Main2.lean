import Goldbach.Main
import Goldbach.Energy
import Goldbach.MovingWindow
import Goldbach.Progression
import Goldbach.Subroot

/-!
# Goldbach.Main2: below the square root

Under the Riemann hypothesis for Dirichlet L-functions (hypothesis `DirichletLZerosOnLine`):

* `goldbach_sum_energy`: every set `A` of even numbers in `[X, 2X]` that are not sums of two
  primes has additive energy `≥ |A|⁴ / (C √X (log 2X)^B)`;
* `goldbach_progression_sum`: every arithmetic progression of `H` integers, with any step,
  contains at most `C H^{2/3} (log 2X)^B` such numbers;
* `goldbach_subroot`: together with the additive-combinatorial statement
  `DenseProgressionFromEnergy` (taken as a hypothesis in this file; proved in `Goldbach.Main5`), the
  number
  of such numbers is `≤ C √X exp(-(log X)^η)` for some `η > 0`;
* `Goldbach.Main3`–`Goldbach.Main6` remove that hypothesis and make the exponent explicit
  (every `η < 1/6`).

The same holds for differences `q − p` with `q ≤ 4X`, and for the set of even `n ∈ [X, 2X]`
lacking either representation.

-/

namespace Goldbach

open Finset

/-! ## Unconditional on everything except GRH -/

/-- Sets of Goldbach exceptions have large additive energy. -/
theorem goldbach_sum_energy (H : DirichletLZerosOnLine) : SumEnergyBound :=
  sumEnergyBound_of (sumPackage H)

/-- The same for differences. -/
theorem goldbach_diff_energy (H : DirichletLZerosOnLine) : DiffEnergyBound :=
  diffEnergyBound_of (diffPackage H)

/-- Moving-window variance of prime character sums. -/
theorem goldbach_moving_window (H : DirichletLZerosOnLine) : MovingWindowBound :=
  movingWindowBound H

/-- Few Goldbach exceptions on every arithmetic progression, uniformly in the step. -/
theorem goldbach_progression_sum (H : DirichletLZerosOnLine) : ProgressionSumBound :=
  progressionSumBound_of (movingWindowBound H)

/-- The same for differences. -/
theorem goldbach_progression_diff (H : DirichletLZerosOnLine) : ProgressionDiffBound :=
  progressionDiffBound_of (movingWindowBound H)

/-- A set of exceptions whose additive energy is at most `κ |A|²` (for instance a Sidon set,
`κ = 2`) has at most `(C κ √X (log 2X)^B)^{1/2}` elements. -/
theorem goldbach_small_energy_sets (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X : ℕ) (A : Finset ℕ) (κ : ℝ), 3 ≤ X → A ⊆ sumFailures X →
      0 ≤ κ → (Finset.addEnergy A A : ℝ) ≤ κ * (A.card : ℝ) ^ 2 →
      ((A.card : ℝ)) ^ 2 ≤ C * κ * Real.sqrt X * (Real.log (2 * X)) ^ B := by
  obtain ⟨C, B, hC, h⟩ := goldbach_sum_energy H
  refine ⟨C, B, hC, fun X A κ hX hA hκ0 hκ => ?_⟩
  have h4 := h X A hX hA
  have hX1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by
    have : (3 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have hL : 0 ≤ (Real.log (2 * X)) ^ B := pow_nonneg (Real.log_nonneg hX1) B
  have hfac : 0 ≤ C * Real.sqrt X * (Real.log (2 * X)) ^ B :=
    mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _)) hL
  have hrw : C * κ * Real.sqrt X * (Real.log (2 * X)) ^ B =
      κ * (C * Real.sqrt X * (Real.log (2 * X)) ^ B) := by ring
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0, hrw]
    have : ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
    rw [this]
    exact mul_nonneg hκ0 hfac
  · have hcard : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    have h2 : 0 < ((A.card : ℝ)) ^ 2 := by positivity
    have h5 : ((A.card : ℝ)) ^ 4 ≤
        C * Real.sqrt X * (Real.log (2 * X)) ^ B * (κ * (A.card : ℝ) ^ 2) :=
      h4.trans (mul_le_mul_of_nonneg_left hκ hfac)
    have h' : ((A.card : ℝ)) ^ 2 * ((A.card : ℝ)) ^ 2 ≤
        (C * κ * Real.sqrt X * (Real.log (2 * X)) ^ B) * (A.card : ℝ) ^ 2 := by
      calc ((A.card : ℝ)) ^ 2 * ((A.card : ℝ)) ^ 2 = ((A.card : ℝ)) ^ 4 := by ring
        _ ≤ C * Real.sqrt X * (Real.log (2 * X)) ^ B * (κ * (A.card : ℝ) ^ 2) := h5
        _ = (C * κ * Real.sqrt X * (Real.log (2 * X)) ^ B) * (A.card : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_right h' h2

/-! ## With the additive-combinatorial input -/

/-- **Below the square root.**  Under GRH and the additive-combinatorial statement
`DenseProgressionFromEnergy`, the number of even `n ∈ [X, 2X]` that are not a sum of two primes
is at most `C √X exp(-(log X)^η)`. -/
theorem goldbach_subroot (H : DirichletLZerosOnLine) (hAC : DenseProgressionFromEnergy) :
    SumSubrootBound :=
  sumSubrootBound_of (goldbach_sum_energy H) (goldbach_progression_sum H) hAC

/-- The same for differences `q − p` with `q ≤ 4X`. -/
theorem goldbach_subroot_diff (H : DirichletLZerosOnLine) (hAC : DenseProgressionFromEnergy) :
    DiffSubrootBound :=
  diffSubrootBound_of (goldbach_diff_energy H) (goldbach_progression_diff H) hAC

/-- All but `C √X exp(-(log X)^η)` even `n ∈ [X, 2X]` have **both** a representation as a sum of
two primes and a representation as a difference of two primes with the larger one `≤ 4X`. -/
theorem goldbach_subroot_both (H : DirichletLZerosOnLine) (hAC : DenseProgressionFromEnergy) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
        C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  obtain ⟨C₁, η₁, hC₁, hη₁, h₁⟩ := goldbach_subroot H hAC
  obtain ⟨C₂, η₂, hC₂, hη₂, h₂⟩ := goldbach_subroot_diff H hAC
  refine ⟨C₁ + C₂, min η₁ η₂, by positivity, lt_min hη₁ hη₂, fun X hX => ?_⟩
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog1 : (1 : ℝ) ≤ Real.log X := by
    have he : Real.exp 1 ≤ (X : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) he
  have hmono : ∀ η' : ℝ, min η₁ η₂ ≤ η' →
      Real.exp (-(Real.log X) ^ η') ≤ Real.exp (-(Real.log X) ^ (min η₁ η₂)) := by
    intro η' hη'
    apply Real.exp_le_exp.mpr
    have := Real.rpow_le_rpow_of_exponent_le hlog1 hη'
    linarith
  have hs : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have e₁ : ((sumFailures X).card : ℝ) ≤
      C₁ * Real.sqrt X * Real.exp (-(Real.log X) ^ (min η₁ η₂)) :=
    (h₁ X hX).trans
      (mul_le_mul_of_nonneg_left (hmono η₁ (min_le_left _ _)) (mul_nonneg hC₁.le hs))
  have e₂ : ((diffFailuresAt X).card : ℝ) ≤
      C₂ * Real.sqrt X * Real.exp (-(Real.log X) ^ (min η₁ η₂)) :=
    (h₂ X hX).trans
      (mul_le_mul_of_nonneg_left (hmono η₂ (min_le_right _ _)) (mul_nonneg hC₂.le hs))
  have hcard : (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
      ((sumFailures X).card : ℝ) + ((diffFailuresAt X).card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  calc (((sumFailures X ∪ diffFailuresAt X).card : ℝ))
      ≤ ((sumFailures X).card : ℝ) + ((diffFailuresAt X).card : ℝ) := hcard
    _ ≤ C₁ * Real.sqrt X * Real.exp (-(Real.log X) ^ (min η₁ η₂)) +
        C₂ * Real.sqrt X * Real.exp (-(Real.log X) ^ (min η₁ η₂)) := add_le_add e₁ e₂
    _ = (C₁ + C₂) * Real.sqrt X * Real.exp (-(Real.log X) ^ (min η₁ η₂)) := by ring

end Goldbach
