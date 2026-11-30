import Mathlib

/-!
# Cut premise 1/2 of `L-joshi-abc-cut-054b06cc5fc92c4a444b27ae`

The cut quantifies over pairs `x4`, `x5` with `x5 = 3 * x4` that are coprime.  Since `x4 ∣ x5`
and the pair is coprime, `Nat.eq_one_of_dvd_coprimes` forces `x4 = 1`, hence `x5 = 3`.  The
inequality then degenerates to the single numerical case

`log 9 ≤ (1 + x1) * log ((1 * 3 * ((3 - 1) / 2) * ((3 + 1) / 2)).primeFactors.prod id) + x3`,

and that radical product is `6`.  Taking `x3 = log 9` finishes, because `1 + x1 > 0` and
`log 6 ≥ 0`.  The parity hypothesis and the radical bound `rad < x5 ^ 2` are not needed: they
only restrict the (already unique) pair further.  No height machinery is required for this
premise.

Adapted from the fleet proof of `L-joshi-abc-cut-93a900d0d2883a99539bc83f`.
-/

theorem Conjectures.Cuts.Task1db8b087b80cd03a2637e99a :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → x5 = (3 : ℕ) * x4 → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3 := by
  intro x1 hx1
  refine ⟨Real.log 9, ?_⟩
  intro x4 x5 _hx4 _hlt hcop _heven heq _hrad
  have hdvd : x4 ∣ x5 := ⟨3, by omega⟩
  have h1 : x4 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  have h5 : x5 = 3 := by omega
  subst h1
  subst h5
  have hN : (1 : ℕ) * 3 * (((3 : ℕ) - 1) / 2) * (((3 : ℕ) + 1) / 2) = 6 := by norm_num
  have hP : (((1 : ℕ) * 3 * (((3 : ℕ) - 1) / 2) * (((3 : ℕ) + 1) / 2)).primeFactors.prod id) = 6 := by
    rw [hN]
    have h6 : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two,
        Nat.Prime.primeFactors Nat.prime_three]
      decide
    rw [h6]
    decide
  have hpow : ((3 : ℕ) ^ (2 : ℕ) : ℕ) = 9 := by norm_num
  rw [hP, hpow]
  push_cast
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) + x1) * Real.log 6 :=
    mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  linarith
