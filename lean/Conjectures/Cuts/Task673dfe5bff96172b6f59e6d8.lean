import Mathlib

/-!
# Reflection of the numerator preserves the norm of a real-weight exponential sum

For the exponential sum with real weights
`S N t = ∑ n ∈ Finset.range N, Λ n * exp (2 π n t * I)`,
reflecting `t = a / p` to `t' = (p - a) / p = 1 - a / p` (valid because `a < p`, so the
natural-number subtraction does not truncate) conjugates every single term: the weight `Λ n`
is real, and `exp (2 π n (1 - t) * I) = exp (2 π n * I) * exp (-(2 π n t * I)) = conj (exp (2 π n t * I))`.
Hence `S N t' = conj (S N t)` and the two norms agree.  Elementary; Mathlib only.
-/

open scoped BigOperators

namespace Conjectures.Cuts.Task673dfe5bff96172b6f59e6d8_aux

/-- Conjugating an exponential with a real frequency negates the frequency. -/
lemma conj_exp_ofReal_mul_I (r : ℝ) :
    star (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp (-((r : ℂ) * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `exp (2 π n (1 - r) * I) = exp (-(2 π n r * I))` for `n : ℕ`, since `exp (2 π n * I) = 1`. -/
lemma exp_two_pi_mul_I_one_sub (n : ℕ) (r : ℝ) :
    Complex.exp (((2 : ℝ) * Real.pi * (n : ℝ) * (1 - r) : ℝ) * Complex.I) =
      Complex.exp (-(((2 : ℝ) * Real.pi * (n : ℝ) * r : ℝ) * Complex.I)) := by
  have h : (((2 : ℝ) * Real.pi * (n : ℝ) * (1 - r) : ℝ) : ℂ) * Complex.I =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) -
        (((2 : ℝ) * Real.pi * (n : ℝ) * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, one_div, ← Complex.exp_neg]

end Conjectures.Cuts.Task673dfe5bff96172b6f59e6d8_aux

theorem Conjectures.Cuts.Task673dfe5bff96172b6f59e6d8 : ∀ (x1 : ℕ → ℝ → ℂ), (∀ (x2 : ℕ) (x3 : ℝ), x1 x2 x3 = ∑ x4 ∈ Finset.range x2, ↑(ArithmeticFunction.vonMangoldt x4) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x4 * x3) * Complex.I)) → ∀ (x3 x4 x5 : ℕ), (0 : ℕ) < x4 → x5 < x4 → ‖x1 x3 (↑x5 / ↑x4)‖ = ‖x1 x3 (↑(x4 - x5) / ↑x4)‖ := by
  intro x1 hx1 x3 x4 x5 hx4 hx5
  have hp : (0 : ℝ) < (x4 : ℝ) := by exact_mod_cast hx4
  have hcast : ((x4 - x5 : ℕ) : ℝ) = (x4 : ℝ) - (x5 : ℝ) := Nat.cast_sub hx5.le
  have ht : ((x4 - x5 : ℕ) : ℝ) / (x4 : ℝ) = 1 - (x5 : ℝ) / (x4 : ℝ) := by
    rw [hcast]
    field_simp [hp.ne']
  have hmain : x1 x3 (((x4 - x5 : ℕ) : ℝ) / (x4 : ℝ)) =
      star (x1 x3 ((x5 : ℝ) / (x4 : ℝ))) := by
    rw [hx1, hx1, ht, star_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hw : star ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [star_mul, hw,
      Conjectures.Cuts.Task673dfe5bff96172b6f59e6d8_aux.conj_exp_ofReal_mul_I,
      ← Conjectures.Cuts.Task673dfe5bff96172b6f59e6d8_aux.exp_two_pi_mul_I_one_sub n
        ((x5 : ℝ) / (x4 : ℝ))]
    ring
  rw [hmain, norm_star]
