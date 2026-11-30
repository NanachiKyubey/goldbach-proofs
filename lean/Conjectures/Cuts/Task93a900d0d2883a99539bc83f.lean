import Mathlib

/-!
# Cut premise 1/2 of `L-joshi-abc-cut-db582fd89aac09fc03a0cc3e`

The cut quantifies over coprime pairs `x4`, `x5` with `x5 = 3 * x4`.  Since `x4 ∣ x5` and the pair
is coprime, `Nat.eq_one_of_dvd_coprimes` forces `x4 = 1`, hence `x5 = 3`.  The inequality then
degenerates to `log 9 ≤ (1 + x1) * log (rad 1 * rad 3 * rad ((3 - 1) / 2) * rad ((3 + 1) / 2)) + x3`,
where the radical product is `1 * 3 * 1 * 2 = 6`.  Taking `x3 = log 9` finishes, because the
radical is at least `1` (so its logarithm is nonnegative) and `1 + x1 > 0`.  The parity hypothesis
is not even needed.  No height machinery is required for this premise.
-/

theorem Conjectures.Cuts.Task93a900d0d2883a99539bc83f :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → x5 = (3 : ℕ) * x4 → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * ((x5 - x4) / (2 : ℕ)).primeFactors.prod id * ((x5 + x4) / (2 : ℕ)).primeFactors.prod id) + x3 := by
  intro x1 hx1
  refine ⟨Real.log 9, ?_⟩
  intro x4 x5 _hx4 _hlt hcop _heven heq
  have hdvd : x4 ∣ x5 := ⟨3, by omega⟩
  have h1 : x4 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  have h5 : x5 = 3 := by omega
  subst h1
  subst h5
  have hP : (1 : ℕ).primeFactors.prod id * (3 : ℕ).primeFactors.prod id *
      (((3 : ℕ) - 1) / (2 : ℕ)).primeFactors.prod id *
      (((3 : ℕ) + 1) / (2 : ℕ)).primeFactors.prod id = 6 := by
    norm_num [Nat.primeFactors_one, Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three]
  rw [hP]
  have hpow : ((3 : ℕ) ^ (2 : ℕ) : ℕ) = 9 := by norm_num
  rw [hpow]
  push_cast
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) + x1) * Real.log 6 :=
    mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  linarith
