import Mathlib

/-!
# Cut premise 1/2 of `L-joshi-abc-cut-c9a2c8a43d1f184cb8c6b8db`

The cut quantifies over coprime pairs `x4`, `x5` with `x5 = 4 * x4`.  Since `x4 ∣ x5` and the
pair is coprime, `Nat.eq_one_of_dvd_coprimes` forces `x4 = 1`, hence `x5 = 4`.  The inequality
then degenerates to the single numerical case

`log 16 ≤ (1 + x1) * log (rad 1 * rad 4 * rad 3 * rad 5) + x3`,

whose radical product is `1 * 2 * 3 * 5 = 30 ≥ 1`.  Taking `x3 = log 16` finishes, because
`1 + x1 > 0` and the logarithm of the radical product is nonnegative.  The ordering and parity
hypotheses are not needed: they only restrict the (already unique) pair further.  No height
machinery is required for this premise.

Adapted from the fleet proof of `L-joshi-abc-cut-f40f40f0804cbf9e7d3a4a13`.
-/

private lemma taskc0c9_rad_one_le (n : ℕ) : (1 : ℕ) ≤ n.primeFactors.prod id :=
  Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))

theorem Conjectures.Cuts.Taskc0c9332989f94d1977309b70 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → x5 = (4 : ℕ) * x4 → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x5 - x4).primeFactors.prod id * (x5 + x4).primeFactors.prod id) + x3 := by
  intro x1 hx1
  refine ⟨Real.log 16, ?_⟩
  intro x4 x5 _hx4 _hlt hcop _hodd heq
  have hdvd : x4 ∣ x5 := ⟨4, by omega⟩
  have h1 : x4 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  have h5 : x5 = 4 := by omega
  subst h1
  subst h5
  have hrad : (1 : ℕ) ≤ (1 : ℕ).primeFactors.prod id * (4 : ℕ).primeFactors.prod id *
      ((4 : ℕ) - 1).primeFactors.prod id * ((4 : ℕ) + 1).primeFactors.prod id := by
    have h := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (taskc0c9_rad_one_le 1) (taskc0c9_rad_one_le 4))
        (taskc0c9_rad_one_le ((4 : ℕ) - 1)))
      (taskc0c9_rad_one_le ((4 : ℕ) + 1))
    simpa using h
  have hL : Real.log ((((4 : ℕ) ^ (2 : ℕ) : ℕ) : ℝ)) = Real.log 16 := by norm_num
  rw [hL]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) + x1) *
      Real.log ((((1 : ℕ).primeFactors.prod id * (4 : ℕ).primeFactors.prod id *
        ((4 : ℕ) - 1).primeFactors.prod id * ((4 : ℕ) + 1).primeFactors.prod id : ℕ) : ℝ)) := by
    refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
    exact_mod_cast hrad
  linarith
