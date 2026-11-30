import Mathlib

/-!
# Cut premise 1/2 of `L-joshi-abc-cut-0309ca5f8596af58aa5cdb06`

The cut quantifies over coprime pairs `x4`, `x5` with `x5 = 48 * x4`.  Since `x4 ∣ x5` and the
pair is coprime, `Nat.eq_one_of_dvd_coprimes` forces `x4 = 1`, hence `x5 = 48`.  The inequality
then degenerates to the single numerical case

`log (48 ^ 2) ≤ (1 + x1) * log (rad (1 * 48 * 47 * 49)) + x3`,

and the radical is `≥ 1`.  Taking `x3 = log (48 ^ 2)` finishes, because `1 + x1 > 0` and the
logarithm of the radical is nonnegative.  The ordering, parity and radical-size hypotheses are not
needed: they only restrict the (already unique) pair further.  No height machinery is required for
this premise.

Adapted from the fleet proof of `L-joshi-abc-cut-c0c9332989f94d1977309b70`.
-/

private lemma task7f9c_rad_one_le (n : ℕ) : (1 : ℕ) ≤ n.primeFactors.prod id :=
  Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))

theorem Conjectures.Cuts.Task7f9c131b972cff39a08637bf :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → x5 = (48 : ℕ) * x4 → (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id) + x3 := by
  intro x1 hx1
  refine ⟨Real.log ((((48 : ℕ) ^ (2 : ℕ) : ℕ) : ℝ)), ?_⟩
  intro x4 x5 _hx4 _hlt hcop _hodd heq _hrad
  have hdvd : x4 ∣ x5 := ⟨48, by omega⟩
  have h1 : x4 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  have h5 : x5 = 48 := by omega
  subst h1
  subst h5
  have hrad : (1 : ℕ) ≤ ((1 : ℕ) * 48 * ((48 : ℕ) - 1) * ((48 : ℕ) + 1)).primeFactors.prod id :=
    task7f9c_rad_one_le _
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) + x1) *
      Real.log ((((1 : ℕ) * 48 * ((48 : ℕ) - 1) * ((48 : ℕ) + 1)).primeFactors.prod id : ℕ) : ℝ) := by
    refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
    exact_mod_cast hrad
  linarith
