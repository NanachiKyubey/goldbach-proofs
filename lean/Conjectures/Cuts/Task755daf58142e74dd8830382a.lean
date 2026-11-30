import Mathlib

open scoped BigOperators

/-!
# Premise 1/2 of the cut of L-goldbach-cut-16730f29cba6e328633c2c77

The bound is uniform and elementary: for a prime `p` and any `N ≤ p ^ 2`, the von Mangoldt
exponential sum at any frequency has norm at most `N * log (p ^ 2) ≤ p ^ 3`, and
`p ^ 3 = (p ^ 4) ^ (3 / 4) ≤ (p ^ 4) ^ (3 / 4 + x2)` for `x2 > 0`.  Hence the existential
cutoff is `x4 = 0`; the coprimality of the numerator is not needed.
-/

namespace Conjectures.Cuts.Task755daf58142e74dd8830382a_aux

lemma norm_mangoldt_exp_sum_range_le (N : ℕ) (M : ℝ) (hM : 1 ≤ M) (hN : (N : ℝ) ≤ M) (θ : ℝ) :
    ‖∑ n ∈ Finset.range N, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
      Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)‖ ≤ (N : ℝ) * Real.log M := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.range N,
      ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
        Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)‖ ≤ Real.log M := by
    intro n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnM : (n : ℝ) ≤ M := le_trans (by exact_mod_cast (Finset.mem_range.mp hn).le) hN
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have h0 : ArithmeticFunction.vonMangoldt 0 = 0 :=
        le_antisymm (by simpa using ArithmeticFunction.vonMangoldt_le_log)
          ArithmeticFunction.vonMangoldt_nonneg
      rw [h0]
      exact Real.log_nonneg hM
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by positivity) hnM)
  calc ∑ n ∈ Finset.range N,
        ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)‖
      ≤ ∑ _n ∈ Finset.range N, Real.log M := Finset.sum_le_sum hterm
    _ = (N : ℝ) * Real.log M := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

lemma log_sq_le (p : ℝ) (hp : 1 ≤ p) : Real.log (p ^ 2) ≤ p := by
  have hp0 : 0 < p := by linarith
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have h1 : Real.log (Real.sqrt p) ≤ Real.sqrt p - 1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log p = 2 * Real.log (Real.sqrt p) := by
    rw [Real.log_sqrt hp0.le]; ring
  have h3 : 2 * Real.sqrt p - 2 ≤ p / 2 := by
    have h4 : 0 ≤ (Real.sqrt p - 2) ^ 2 := sq_nonneg _
    have h5 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
    nlinarith
  have h6 : Real.log p ≤ p / 2 := by linarith
  calc Real.log (p ^ 2) = 2 * Real.log p := by rw [Real.log_pow]; ring
    _ ≤ 2 * (p / 2) := by linarith
    _ = p := by ring

lemma rpow_four_three_quarters (p : ℝ) (hp : 0 ≤ p) :
    (p ^ (4 : ℕ)) ^ ((3 / 4 : ℝ)) = p ^ (3 : ℕ) := by
  have h1 : (p ^ (4 : ℕ)) = p ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast p 4).symm
  rw [h1, ← Real.rpow_mul hp, show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

end Conjectures.Cuts.Task755daf58142e74dd8830382a_aux

open Conjectures.Cuts.Task755daf58142e74dd8830382a_aux

theorem Conjectures.Cuts.Task755daf58142e74dd8830382a :
    have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         Nat.Prime x5 →           have x7 : ℕ := x5 ^ (2 : ℕ);           x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 → ∀ x11 ≤ x7, ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2) := by
  intro x1 x2 hx2
  refine ⟨0, ?_⟩
  intro x5 hp
  intro x7
  intro _ x9 _ x11 hx11
  have hp2 : 2 ≤ x5 := hp.two_le
  have hp1 : 1 ≤ x5 := by omega
  have hp1r : (1 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hp1
  have hp0r : (0 : ℝ) ≤ (x5 : ℝ) := by positivity
  have hx7 : x7 = x5 ^ 2 := rfl
  have hx7r : (x7 : ℝ) = (x5 : ℝ) ^ 2 := by rw [hx7]; push_cast; ring
  have hM : 1 ≤ (x7 : ℝ) := by
    rw [hx7r]; nlinarith
  have hN : (x11 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast hx11
  have hbound := norm_mangoldt_exp_sum_range_le x11 (x7 : ℝ) hM hN ((x9 : ℝ) / (x7 : ℝ))
  have hfour : (↑(x7 ^ (2 : ℕ)) : ℝ) = (x5 : ℝ) ^ 4 := by rw [hx7]; push_cast; ring
  have hp4 : (1 : ℝ) ≤ (x5 : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hp1r 4
    simpa using this
  calc ‖x1 x11 (↑x9 / ↑x7)‖ ≤ (x11 : ℝ) * Real.log (x7 : ℝ) := hbound
    _ ≤ (x7 : ℝ) * Real.log (x7 : ℝ) := by
        have hlog : 0 ≤ Real.log (x7 : ℝ) := Real.log_nonneg hM
        exact mul_le_mul hN (le_refl _) hlog (by positivity)
    _ ≤ (x7 : ℝ) * (x5 : ℝ) := by
        rw [hx7r]
        exact mul_le_mul_of_nonneg_left (log_sq_le (x5 : ℝ) hp1r) (by positivity)
    _ = (x5 : ℝ) ^ 3 := by rw [hx7r]; ring
    _ = ((x5 : ℝ) ^ 4) ^ ((3 / 4 : ℝ)) :=
        (rpow_four_three_quarters (x5 : ℝ) hp0r).symm
    _ ≤ ((x5 : ℝ) ^ 4) ^ ((3 / 4 : ℝ) + x2) :=
        Real.rpow_le_rpow_of_exponent_le hp4 (by linarith)
    _ = (↑(x7 ^ (2 : ℕ)) : ℝ) ^ ((3 / 4 : ℝ) + x2) := by rw [hfour]
