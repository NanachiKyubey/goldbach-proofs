import Goldbach.Defs

/-!
# Three primes from any power-saving exceptional-set bound

If the number of even `n ∈ [X, 2X]` that are not a sum of two primes is `O(X^θ (log X)^A)` with
`θ < 1`, then every sufficiently large odd number is a sum of three primes, and every
sufficiently large even number is a sum of four primes.  The argument is a count: for odd
`n = 2k + 1` the numbers `n - p`, `p` an odd prime `≤ k`, are distinct even numbers in
`[k + 1, 2k + 2]`, and there are more such primes (Chebyshev) than exceptional numbers.

Mathlib only.
-/

namespace Goldbach

open Finset Filter
open scoped Classical

/-- The shape of an exceptional-set bound for sums of two primes. -/
def SumExceptionalBound (θ : ℝ) (A : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ * (Real.log X) ^ A

private theorem eventually_small {θ : ℝ} (hθ : θ < 1) (A : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, C * x ^ θ * (Real.log x) ^ (A + 1) + 2 * Real.log x ≤ x / 4 := by
  have h1 : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ ((A + 1 : ℕ) : ℝ)‖ ≤ (1 / (8 * C)) * ‖x ^ (1 - θ)‖ :=
    (isLittleO_log_rpow_rpow_atTop ((A + 1 : ℕ) : ℝ) (by linarith : (0 : ℝ) < 1 - θ)).bound
      (by positivity)
  have h2 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / 16) * ‖x ^ (1 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound (by norm_num)
  filter_upwards [h1, h2, eventually_gt_atTop (1 : ℝ)] with x hx1 hx2 hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx1
  rw [Real.norm_of_nonneg hlog, Real.rpow_one, Real.norm_of_nonneg hx0.le] at hx2
  have hmul : x ^ θ * x ^ (1 - θ) = x := by
    rw [← Real.rpow_add hx0]; simp
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le _
  have key : C * x ^ θ * Real.log x ^ (A + 1) ≤ x / 8 := by
    calc C * x ^ θ * Real.log x ^ (A + 1)
        ≤ C * x ^ θ * (1 / (8 * C) * x ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left hx1 (mul_nonneg hC.le hxθ)
      _ = (x ^ θ * x ^ (1 - θ)) / 8 := by field_simp
      _ = x / 8 := by rw [hmul]
  linarith

/-- Every sufficiently large odd number is a sum of three primes, given any exceptional-set
bound for sums of two primes with exponent below one. -/
theorem three_primes_of_sumExceptionalBound {θ : ℝ} (hθ : θ < 1) {A : ℕ}
    (h : SumExceptionalBound θ A) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Odd n →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  obtain ⟨C, hC, hE⟩ := h
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_small hθ A C hC)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨2 * (X₀ + 3), fun n hn hodd => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨k, rfl⟩ := hodd
  have hk2 : 2 ≤ k := by omega
  have hsmall := hX₀ (k + 1) (by omega)
  -- the odd primes up to `k`
  let P : Finset ℕ := (Icc 3 k).filter Nat.Prime
  have hmaps : ∀ p ∈ P, 2 * k + 1 - p ∈ sumFailures (k + 1) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    obtain ⟨h3, hk⟩ := mem_Icc.mp hpI
    have hoddp : Odd p := hpp.odd_of_ne_two (by omega)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hoddp
      exact ⟨k - j, by omega⟩
    · rintro ⟨q, r, hq, hr, hqr⟩
      exact hno p q r hpp hq hr (by omega)
  have hinj : Set.InjOn (fun p => 2 * k + 1 - p) (P : Set ℕ) := by
    intro p hp p' hp' heq
    have h1 := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hp)).1).2
    have h2 := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hp')).1).2
    simp only at heq
    omega
  have hcard : P.card ≤ (sumFailures (k + 1)).card :=
    card_le_card_of_injOn _ hmaps hinj
  -- the primes up to `k` are `2` together with `P`
  have hpi : Nat.primeCounting k ≤ P.card + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : Nat.primesLE k ⊆ insert 2 P := by
      intro p hp
      have hp' : p < k + 1 ∧ p.Prime := by
        simpa [Nat.primesLE, Nat.primesBelow] using hp
      by_cases h2 : p = 2
      · simp [h2]
      · have := hp'.2.two_le
        exact mem_insert_of_mem
          (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp'.2⟩)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  -- Chebyshev's bounds
  have hψ1 := Chebyshev.psi_ge k
  have hψ2 := Chebyshev.psi_le_primeCounting_mul_log k
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hXr : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hXr] at hsmall
  have hfail := hE (k + 1) (by omega)
  rw [hXr] at hfail
  have hlogk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hlogkX : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogX0 : 0 ≤ Real.log ((k : ℝ) + 1) := hlogk0.trans hlogkX
  have hB0 : 0 ≤ C * ((k : ℝ) + 1) ^ θ * Real.log ((k : ℝ) + 1) ^ A :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) θ)) (pow_nonneg hlogX0 A)
  have hpiR : (Nat.primeCounting k : ℝ) ≤
      C * ((k : ℝ) + 1) ^ θ * Real.log ((k : ℝ) + 1) ^ A + 1 := by
    have e1 : (Nat.primeCounting k : ℝ) ≤ (P.card : ℝ) + 1 := by exact_mod_cast hpi
    have e2 : (P.card : ℝ) ≤ ((sumFailures (k + 1)).card : ℝ) := by exact_mod_cast hcard
    linarith
  have h1 : (Nat.primeCounting k : ℝ) * Real.log k ≤
      (C * ((k : ℝ) + 1) ^ θ * Real.log ((k : ℝ) + 1) ^ A + 1) * Real.log ((k : ℝ) + 1) :=
    mul_le_mul hpiR hlogkX hlogk0 (by linarith)
  have h2 : (C * ((k : ℝ) + 1) ^ θ * Real.log ((k : ℝ) + 1) ^ A + 1) * Real.log ((k : ℝ) + 1)
      = C * ((k : ℝ) + 1) ^ θ * Real.log ((k : ℝ) + 1) ^ (A + 1) + Real.log ((k : ℝ) + 1) := by
    ring
  have h3 : (k : ℝ) * (1 / 2) < (k : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_left hlog2 (by linarith)
  linarith

/-- Every sufficiently large even number is a sum of four primes, under the same hypothesis. -/
theorem four_primes_of_sumExceptionalBound {θ : ℝ} (hθ : θ < 1) {A : ℕ}
    (h : SumExceptionalBound θ A) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p + q + r + s = n := by
  obtain ⟨n₀, hn₀⟩ := three_primes_of_sumExceptionalBound hθ h
  refine ⟨n₀ + 3, fun n hn heven => ?_⟩
  obtain ⟨j, hj⟩ := heven
  have hodd : Odd (n - 3) := ⟨j - 2, by omega⟩
  obtain ⟨p, q, r, hp, hq, hr, hsum⟩ := hn₀ (n - 3) (by omega) hodd
  exact ⟨p, q, r, 3, hp, hq, hr, Nat.prime_three, by omega⟩

end Goldbach
