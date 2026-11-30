import Mathlib
import Conjectures.Goldbach.ContinuousParseval

/-!
# `Conjectures.Cuts.Task72a4b2158744eb246df08717`

The full-circle `L²` energy of the low-prime cutoff exponential sum

  `S(α) = Σ_{k ≤ n, k³ ≤ n, k prime} (log k) e(k α)`

is eventually at most `n / 5933952`.

Method (elementary, no analytic number theory beyond Chebyshev's bound):

* Parseval on `[0,1]` from the accepted module `Conjectures.Goldbach.ContinuousParseval`:
  `∫₀¹ ‖Σ_{k ≤ n} w_k e(kα)‖² dα = Σ_{k ≤ n} w_k²`.
* For a prime `k` with `k³ ≤ n` we have `0 ≤ log k` and `3 log k = log (k³) ≤ log n`,
  so `(log k)² ≤ (log n / 3) · log k`.
* Hence `Σ w_k² ≤ (log n / 3) · Σ_{p ≤ y} log p = (log n / 3) θ(y)` with `y = n^{1/3}`,
  and Chebyshev's bound `θ(y) ≤ (log 4) y` (Mathlib) gives `Σ w_k² ≤ (2/3) (log n) y`.
* `log n ≤ 3 n^{1/3}` (`Real.log_le_rpow_div`), so `Σ w_k² ≤ 2 y²`, and for `n ≥ 2⁸⁰` we
  have `y ≥ 2²⁶ > 2 · 5933952`, whence `2 y² ≤ y³ / 5933952 = n / 5933952`.

The parity hypothesis `Even x2` is not needed and is left unused.
-/

open scoped BigOperators

namespace Conjectures.Cuts.Task72a4b2158744eb246df08717_aux

/-- The weight of the low-prime exponential sum at frequency `k`. -/
noncomputable def weight (N k : ℕ) : ℝ :=
  if k ^ (3 : ℕ) ≤ N then if Nat.Prime k then Real.log (k : ℝ) else 0 else 0

/-- Parseval for the weighted exponential sum, in the shape used below. -/
theorem integral_norm_sq (N : ℕ) :
    (∫ x5 in (0 : ℝ)..(1 : ℝ),
      ‖∑ x6 ∈ Finset.range (N + 1),
        ((weight N x6 : ℝ) : ℂ) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ((x6 : ℝ) * x5)) * Complex.I)‖ ^ (2 : ℕ)) =
      ∑ k ∈ Finset.range (N + 1), (weight N k) ^ 2 :=
  Conjectures.Goldbach.ContinuousParseval N (weight N)

/-- Chebyshev's bound turns the squared coefficients into `(log n / 3) · (log 4) · n^{1/3}`. -/
theorem sum_weight_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), (weight N k) ^ 2 ≤
      (Real.log (N : ℝ) / 3) * (Real.log 4 * ((N : ℝ) ^ (1 / 3 : ℝ))) := by
  set y : ℝ := (N : ℝ) ^ (1 / 3 : ℝ)
  have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  -- pointwise bound of the squared weight
  have hA : ∑ k ∈ Finset.range (N + 1), (weight N k) ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1),
        (if Nat.Prime k ∧ k ^ (3 : ℕ) ≤ N then (Real.log (N : ℝ) / 3) * Real.log (k : ℝ)
          else 0) := by
    refine Finset.sum_le_sum ?_
    intro k _
    by_cases hp : Nat.Prime k
    · by_cases hc : k ^ (3 : ℕ) ≤ N
      · simp only [weight, hp, hc, and_self, ↓reduceIte, sq]
        have hk2 : 2 ≤ k := hp.two_le
        have hlogk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        have hcube : ((k : ℝ) ^ (3 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hc
        have hlog3 : Real.log ((k : ℝ) ^ (3 : ℕ)) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by positivity) hcube
        have hlogk : Real.log (k : ℝ) ≤ Real.log (N : ℝ) / 3 := by
          have hp3 : Real.log ((k : ℝ) ^ (3 : ℕ)) = 3 * Real.log (k : ℝ) := Real.log_pow (k : ℝ) 3
          linarith
        calc Real.log (k : ℝ) * Real.log (k : ℝ)
            ≤ Real.log (k : ℝ) * (Real.log (N : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hlogk hlogk0
          _ = (Real.log (N : ℝ) / 3) * Real.log (k : ℝ) := mul_comm _ _
      · simp [weight, hp, hc]
    · by_cases hc : k ^ (3 : ℕ) ≤ N <;> simp [weight, hp, hc]
  -- the sum over the filtered set
  have hB : (∑ k ∈ Finset.range (N + 1),
        (if Nat.Prime k ∧ k ^ (3 : ℕ) ≤ N then (Real.log (N : ℝ) / 3) * Real.log (k : ℝ)
          else 0)) =
      (Real.log (N : ℝ) / 3) *
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k => Nat.Prime k ∧ k ^ (3 : ℕ) ≤ N),
          Real.log (k : ℝ) := by
    rw [← Finset.sum_filter]
    rw [← Finset.mul_sum]
  -- the filtered set sits inside the primes up to `y`
  have hsub : (Finset.range (N + 1)).filter (fun k => Nat.Prime k ∧ k ^ (3 : ℕ) ≤ N) ⊆
      Nat.primesLE ⌊y⌋₊ := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hp : Nat.Prime k := hk'.2.1
    have hc : k ^ (3 : ℕ) ≤ N := hk'.2.2
    have hcube : ((k : ℝ) ^ (3 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hc
    have hy3 : y ^ (3 : ℕ) = (N : ℝ) := by
      have h1 : y ^ (3 : ℕ) = y ^ (3 : ℝ) := (Real.rpow_natCast y 3).symm
      have h2 : y ^ (3 : ℝ) = (N : ℝ) ^ ((1 / 3 : ℝ) * 3) := by
        rw [Real.rpow_mul (Nat.cast_nonneg N)]
      rw [h1, h2]
      norm_num [Real.rpow_one]
    have hky : (k : ℝ) ≤ y := by
      by_contra hlt
      have hlt' : y < (k : ℝ) := lt_of_not_ge hlt
      have h1 : y ^ (3 : ℕ) < ((k : ℝ) ^ (3 : ℕ)) :=
        pow_lt_pow_left₀ hlt' hy0 (by norm_num)
      linarith
    rw [Nat.mem_primesLE]
    exact ⟨Nat.le_floor hky, hp⟩
  have hC : (∑ k ∈ (Finset.range (N + 1)).filter (fun k => Nat.Prime k ∧ k ^ (3 : ℕ) ≤ N),
        Real.log (k : ℝ)) ≤ Chebyshev.theta y := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p _ _
    exact Real.log_natCast_nonneg p
  have hD : Chebyshev.theta y ≤ Real.log 4 * y := Chebyshev.theta_le_log4_mul_x hy0
  calc ∑ k ∈ Finset.range (N + 1), (weight N k) ^ 2
      ≤ ∑ k ∈ Finset.range (N + 1),
          (if Nat.Prime k ∧ k ^ (3 : ℕ) ≤ N then (Real.log (N : ℝ) / 3) * Real.log (k : ℝ)
            else 0) := hA
    _ = (Real.log (N : ℝ) / 3) *
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k => Nat.Prime k ∧ k ^ (3 : ℕ) ≤ N),
          Real.log (k : ℝ) := hB
    _ ≤ (Real.log (N : ℝ) / 3) * Chebyshev.theta y :=
        mul_le_mul_of_nonneg_left hC (by linarith)
    _ ≤ (Real.log (N : ℝ) / 3) * (Real.log 4 * y) :=
        mul_le_mul_of_nonneg_left hD (by linarith)

end Conjectures.Cuts.Task72a4b2158744eb246df08717_aux

open Conjectures.Cuts.Task72a4b2158744eb246df08717_aux

set_option maxRecDepth 400000 in
theorem Conjectures.Cuts.Task72a4b2158744eb246df08717 :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → ∫ (x5 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x6 ∈ Finset.range (x2 + (1 : ℕ)), ↑(if x6 ^ (3 : ℕ) ≤ x2 then if Nat.Prime x6 then Real.log ↑x6 else (0 : ℝ) else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x6 * x5)) * Complex.I)‖ ^ (2 : ℕ) ≤ ↑x2 / (5933952 : ℝ) := by
  refine ⟨(2 : ℕ) ^ (80 : ℕ), ?_⟩
  intro x2 hx2 _
  have hN1 : 1 ≤ x2 := by
    have : (1 : ℕ) ≤ (2 : ℕ) ^ (80 : ℕ) := by norm_num
    omega
  set y : ℝ := (x2 : ℝ) ^ (1 / 3 : ℝ)
  have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg x2) _
  have hy3 : y ^ (3 : ℕ) = (x2 : ℝ) := by
    have h1 : y ^ (3 : ℕ) = y ^ (3 : ℝ) := (Real.rpow_natCast y 3).symm
    have h2 : y ^ (3 : ℝ) = (x2 : ℝ) ^ ((1 / 3 : ℝ) * 3) := by
      rw [Real.rpow_mul (Nat.cast_nonneg x2)]
    rw [h1, h2]
    norm_num [Real.rpow_one]
  -- rewrite the frozen integral
  have hrew : (∫ x5 in (0 : ℝ)..(1 : ℝ),
      ‖∑ x6 ∈ Finset.range (x2 + (1 : ℕ)),
        (↑(if x6 ^ (3 : ℕ) ≤ x2 then if Nat.Prime x6 then Real.log ↑x6 else (0 : ℝ)
            else (0 : ℝ)) : ℂ) *
          Complex.exp (↑((2 : ℝ) * Real.pi * (↑x6 * x5)) * Complex.I)‖ ^ (2 : ℕ)) =
      ∑ k ∈ Finset.range (x2 + 1), (weight x2 k) ^ 2 := integral_norm_sq x2
  have hsum : ∑ k ∈ Finset.range (x2 + 1), (weight x2 k) ^ 2 ≤
      (Real.log (x2 : ℝ) / 3) * (Real.log 4 * y) := sum_weight_sq_le x2 hN1
  have hlog4 : Real.log 4 ≤ 2 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      have := Real.log_pow (2 : ℝ) 2
      norm_num at this
      linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hlogN0 : 0 ≤ Real.log (x2 : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlogy : Real.log (x2 : ℝ) ≤ 3 * y := by
    have := Real.log_le_rpow_div (x := (x2 : ℝ)) (Nat.cast_nonneg x2) (by norm_num : (0 : ℝ) < 1 / 3)
    have hyeq : (x2 : ℝ) ^ (1 / 3 : ℝ) = y := rfl
    rw [hyeq] at this
    linarith
  have hstep1 : (Real.log (x2 : ℝ) / 3) * (Real.log 4 * y) ≤ (3 * y / 3) * (2 * y) := by
    have h1 : Real.log (x2 : ℝ) / 3 ≤ 3 * y / 3 := by linarith
    have h2 : Real.log 4 * y ≤ 2 * y := mul_le_mul_of_nonneg_right hlog4 hy0
    have h3 : 0 ≤ Real.log 4 * y := mul_nonneg (Real.log_nonneg (by norm_num)) hy0
    exact mul_le_mul h1 h2 h3 (by linarith)
  -- `y ≥ 2 ^ 26` from `x2 ≥ 2 ^ 80`
  have hy26 : (2 : ℝ) ^ (26 : ℕ) ≤ y := by
    by_contra hlt
    have hlt' : y < (2 : ℝ) ^ (26 : ℕ) := lt_of_not_ge hlt
    have h1 : y ^ (3 : ℕ) < ((2 : ℝ) ^ (26 : ℕ)) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt' hy0 (by norm_num)
    have h2 : ((2 : ℝ) ^ (26 : ℕ)) ^ (3 : ℕ) = (2 : ℝ) ^ (78 : ℕ) := by ring
    have h3 : (2 : ℝ) ^ (80 : ℕ) ≤ (x2 : ℝ) := by exact_mod_cast hx2
    have h4 : (2 : ℝ) ^ (78 : ℕ) < (2 : ℝ) ^ (80 : ℕ) := by norm_num
    linarith
  have hyC : (11867904 : ℝ) ≤ y := by
    have : (11867904 : ℝ) ≤ (2 : ℝ) ^ (26 : ℕ) := by norm_num
    linarith
  have hfin : (3 * y / 3) * (2 * y) ≤ (x2 : ℝ) / 5933952 := by
    have hypos : 0 < y := by
      have : (0 : ℝ) < (2 : ℝ) ^ (26 : ℕ) := by norm_num
      linarith
    have hmul : (11867904 : ℝ) * (2 * y) ≤ y * (2 * y) :=
      mul_le_mul_of_nonneg_right hyC (by linarith)
    have hkey : 2 * y ^ 2 * 5933952 ≤ y ^ 3 := by nlinarith
    rw [← hy3]
    have : (3 * y / 3) * (2 * y) = 2 * y ^ 2 := by ring
    rw [this]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5933952)]
    linarith
  calc (∫ x5 in (0 : ℝ)..(1 : ℝ),
        ‖∑ x6 ∈ Finset.range (x2 + (1 : ℕ)),
          (↑(if x6 ^ (3 : ℕ) ≤ x2 then if Nat.Prime x6 then Real.log ↑x6 else (0 : ℝ)
              else (0 : ℝ)) : ℂ) *
            Complex.exp (↑((2 : ℝ) * Real.pi * (↑x6 * x5)) * Complex.I)‖ ^ (2 : ℕ))
      = ∑ k ∈ Finset.range (x2 + 1), (weight x2 k) ^ 2 := hrew
    _ ≤ (Real.log (x2 : ℝ) / 3) * (Real.log 4 * y) := hsum
    _ ≤ (3 * y / 3) * (2 * y) := hstep1
    _ ≤ (x2 : ℝ) / 5933952 := hfin
