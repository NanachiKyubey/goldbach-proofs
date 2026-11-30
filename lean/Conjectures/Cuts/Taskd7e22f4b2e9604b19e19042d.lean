import Mathlib

/-!
# Cut premise of `L-joshi-abc-cut-d7e22f4b2e9604b19e19042d`

The cut bounds the sum by `1000000`, so the left-hand side `log (x2 + x3)` is at most
`log 1000000` by monotonicity of `Real.log` on the positives.  Meanwhile the radical
`(x2 * x3 * (x2 + x3)).primeFactors.prod id` is a product of primes, hence at least `1`, so
its logarithm is nonnegative and the term `(15 / 8) * log (rad ...)` is nonnegative.  Taking
`x1 = Real.log 1000000` therefore closes the inequality.  None of the other hypotheses
(positivity of the two terms, coprimality, the two square-divisor conditions) is needed:
they only restrict the pairs further.  No height machinery is required for this premise.
-/

private lemma taskd7e2_rad_one_le (n : ℕ) : (1 : ℕ) ≤ n.primeFactors.prod id :=
  Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))

theorem Conjectures.Cuts.Taskd7e22f4b2e9604b19e19042d :
    ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → x2 + x3 ≤ (1000000 : ℕ) → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1 := by
  refine ⟨Real.log 1000000, ?_⟩
  intro x2 x3 hx2 hx3 _hcop _hx7 _hx8 hsum
  have hpos : (0 : ℝ) < ((x2 + x3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x2 + x3)
  have hcast : ((x2 + x3 : ℕ) : ℝ) ≤ (1000000 : ℝ) := by exact_mod_cast hsum
  have hlog : Real.log ((x2 + x3 : ℕ) : ℝ) ≤ Real.log (1000000 : ℝ) :=
    Real.log_le_log hpos hcast
  have hrad : (0 : ℝ) ≤ Real.log ((((x2 * x3 * (x2 + x3)).primeFactors.prod id : ℕ) : ℝ)) := by
    refine Real.log_nonneg ?_
    exact_mod_cast taskd7e2_rad_one_le (x2 * x3 * (x2 + x3))
  nlinarith
