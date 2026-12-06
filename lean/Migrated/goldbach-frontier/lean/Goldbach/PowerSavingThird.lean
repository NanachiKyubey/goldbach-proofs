import Goldbach.PowerSavingRankRange

/-!
# Goldbach.PowerSavingThird: every exponent above `1/3`

The rank-one closing gives, under GRH, `#sumFailures X ≤ C_c · X^(1/2 − c)` for every `0 < c < 1/6`:
the even numbers in `[X, 2X]` that are not a sum of two primes number `O_θ(X^θ)` for every `θ > 1/3`.
-/

namespace Goldbach

/-- **Power saving, every `0 < c < 1/6`.**  Under GRH for Dirichlet L-functions there is `C` such
that for every `X ≥ 3` at most `C · X^(1/2 − c)` even numbers in `[X, 2X]` are not a sum of two
primes. -/
theorem goldbach_power_saving_third (H : DirichletLZerosOnLine) (c : ℝ) (hc : 0 < c)
    (hc' : c < 1 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c) :=
  ps_rank_range_of c hc hc' H

/-- **Every exponent above `1/3`.**  Under GRH, for every `θ > 1/3` there is `C` such that for every
`X ≥ 3` at most `C · X^θ` even numbers in `[X, 2X]` are not a sum of two primes. -/
theorem goldbach_exceptional_third (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : 1 / 3 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  by_cases h : θ < 1 / 2
  · obtain ⟨C, hC, hb⟩ := goldbach_power_saving_third H (1 / 2 - θ) (by linarith) (by linarith)
    refine ⟨C, hC, fun X hX => ?_⟩
    have hX' := hb X hX
    have he : (1 / 2 - (1 / 2 - θ) : ℝ) = θ := by ring
    rwa [he] at hX'
  · obtain ⟨C, hC, hb⟩ := goldbach_power_saving_third H (1 / 12) (by norm_num) (by norm_num)
    refine ⟨C, hC, fun X hX => ?_⟩
    have h1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hmono : (X : ℝ) ^ (1 / 2 - 1 / 12 : ℝ) ≤ (X : ℝ) ^ θ :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith [not_lt.mp h])
    exact (hb X hX).trans (mul_le_mul_of_nonneg_left hmono hC.le)

end Goldbach
