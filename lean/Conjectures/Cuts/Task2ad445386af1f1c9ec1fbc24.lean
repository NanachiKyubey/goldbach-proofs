import Mathlib

/-!
Budget absorption inequality (cut L-goldbach-cut-2ad445386af1f1c9ec1fbc24).

For `x >= 73.2` and positive integers `f, q` with `f | q`, with `k = q / f`:

  omega(k) * log x <= sqrt x * ((log q - log f) * log x / (2 pi) + (log q - log f) / 2).

Since `log q - log f = log k`, this is `omega(k) * log x <= log k * sqrt x * (log x / (2 pi) + 1/2)`,
which follows from the elementary bound `omega(k) * log 2 <= log k` (the product of the distinct
prime factors of `k` is at most `k` and each of them is at least `2`) together with the numerical
fact `log x / log 2 <= sqrt x * (log x / (2 pi) + 1/2)` for `x >= 73.2`.
-/

namespace Conjectures.Cuts.Task2ad445386af1f1c9ec1fbc24_aux

/-- The number of distinct prime factors of `k`, times `log 2`, is at most `log k`. -/
lemma card_mul_log_two_le {k : ℕ} (hk : 1 ≤ k) :
    (k.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
  have hprod : (∏ p ∈ k.primeFactors, p) ∣ k := Nat.prod_primeFactors_dvd k
  have hle : 2 ^ k.primeFactors.card ≤ ∏ p ∈ k.primeFactors, p := by
    calc 2 ^ k.primeFactors.card = ∏ _p ∈ k.primeFactors, 2 := by
          simp [Finset.prod_const]
      _ ≤ ∏ p ∈ k.primeFactors, p := by
          refine Finset.prod_le_prod (fun p hp => ?_)
          have hp' := Nat.prime_of_mem_primeFactors hp
          exact hp'.two_le
  have h2 : (2 : ℝ) ^ k.primeFactors.card ≤ (k : ℝ) := by
    have hnat : 2 ^ k.primeFactors.card ≤ k := le_trans hle (Nat.le_of_dvd hk hprod)
    exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlog
  exact hlog

/-- For `x >= 73.2`, `log x / log 2 <= sqrt x * (log x / (2 pi) + 1/2)`. -/
lemma log_div_log_two_le (x : ℝ) (hx : 73.2 ≤ x) :
    Real.log x / Real.log 2 ≤ Real.sqrt x * (Real.log x / (2 * Real.pi) + 1 / 2) := by
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsq855 : (8.55 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  -- `log x = 2 log sqrt x <= 2 (sqrt x - 1)`
  have hloghalf : Real.log x / 2 ≤ Real.sqrt x - 1 := by
    have h := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hxpos.le] at h
    linarith
  have hA : (1 / 4 : ℝ) ≤ Real.sqrt x / (2 * Real.log x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hB : (8.55 / 6.3 : ℝ) ≤ Real.sqrt x / (2 * Real.pi) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h1 : (8.55 / 6.3 : ℝ) ≤ 8.55 / (2 * Real.pi) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      linarith
    exact le_trans h1 (div_le_div_of_nonneg_right hsq855 (by positivity))
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hC : (1 : ℝ) / Real.log 2 ≤ 8.55 / 6.3 + 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hbr : (1 : ℝ) / Real.log 2 ≤ Real.sqrt x / (2 * Real.pi) + Real.sqrt x / (2 * Real.log x) :=
    le_trans hC (add_le_add hB hA)
  have hmul : Real.log x * (1 / Real.log 2) ≤
      Real.log x * (Real.sqrt x / (2 * Real.pi) + Real.sqrt x / (2 * Real.log x)) :=
    mul_le_mul_of_nonneg_left hbr hlogpos.le
  have hrw : Real.log x * (Real.sqrt x / (2 * Real.pi) + Real.sqrt x / (2 * Real.log x)) =
      Real.sqrt x * (Real.log x / (2 * Real.pi) + 1 / 2) := by
    field_simp
  have hdiv : Real.log x / Real.log 2 = Real.log x * (1 / Real.log 2) := by
    rw [div_eq_mul_inv, one_div]
  linarith [hmul, hrw, hdiv]

end Conjectures.Cuts.Task2ad445386af1f1c9ec1fbc24_aux

open Conjectures.Cuts.Task2ad445386af1f1c9ec1fbc24_aux

theorem Conjectures.Cuts.Task2ad445386af1f1c9ec1fbc24 : ∀ (x1 : ℝ) (x2 x3 : ℕ), 73.2 ≤ x1 → (1 : ℕ) ≤ x2 → (1 : ℕ) ≤ x3 → x2 ∣ x3 → ↑(x3 / x2).primeFactors.card * Real.log x1 ≤ √x1 * ((Real.log ↑x3 - Real.log ↑x2) * Real.log x1 / ((2 : ℝ) * Real.pi) + (1 / 2 : ℝ) * (Real.log ↑x3 - Real.log ↑x2)) := by
  intro x1 x2 x3 hx h2 h3 hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 ≤ k := by
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0] at hk
      omega
    omega
  have hdiv : x3 / x2 = k := by
    rw [hk, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv]
  have hcast : (x3 : ℝ) = (x2 : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have hlog : Real.log (x3 : ℝ) - Real.log (x2 : ℝ) = Real.log (k : ℝ) := by
    rw [hcast, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hlog]
  have hlogx : 0 ≤ Real.log x1 := Real.log_nonneg (by linarith)
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (k.primeFactors.card : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    exact card_mul_log_two_le hk1
  have hstep1 : (k.primeFactors.card : ℝ) * Real.log x1 ≤
      Real.log (k : ℝ) / Real.log 2 * Real.log x1 :=
    mul_le_mul_of_nonneg_right hcard hlogx
  have hstep2 : Real.log (k : ℝ) / Real.log 2 * Real.log x1 ≤
      Real.log (k : ℝ) * (Real.sqrt x1 * (Real.log x1 / (2 * Real.pi) + 1 / 2)) := by
    have h := mul_le_mul_of_nonneg_left (log_div_log_two_le x1 hx) hlogk
    linarith [h, show Real.log (k : ℝ) / Real.log 2 * Real.log x1 =
        Real.log (k : ℝ) * (Real.log x1 / Real.log 2) by ring]
  have hrhs : Real.log (k : ℝ) * (Real.sqrt x1 * (Real.log x1 / (2 * Real.pi) + 1 / 2)) =
      Real.sqrt x1 * (Real.log (k : ℝ) * Real.log x1 / ((2 : ℝ) * Real.pi) +
        (1 / 2 : ℝ) * Real.log (k : ℝ)) := by ring
  linarith [hstep1, hstep2, hrhs]
