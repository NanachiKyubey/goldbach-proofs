import Mathlib

/-!
# Cut premise 1/2 of `L-joshi-abc-cut-054b06cc5fc92c4a444b27ae`

The cut quantifies over coprime pairs `x4`, `x5` with `x5 = 15 * x4`.  Since `x4 ∣ x5` and the
pair is coprime, `Nat.eq_one_of_dvd_coprimes` forces `x4 = 1`, hence `x5 = 15`.  The inequality
degenerates to the single numerical case

`log (15 ^ 2) ≤ (1 + x1) * log ((1 * 15 * ((15 - 1) / 2) * ((15 + 1) / 2)).primeFactors.prod id) + x3`,

and that radical product is `≥ 1`.  Taking `x3 = log (15 ^ 2)` finishes, because `1 + x1 > 0` and
the logarithm of the radical product is nonnegative.  The ordering, parity and radical-size
hypotheses are not needed: they only restrict the (already unique) pair further.  No height
machinery is required for this premise.

Adapted from the fleet proof of `L-joshi-abc-cut-1db8b087b80cd03a2637e99a`.
-/

private lemma taskadb7_rad_one_le (n : ℕ) : (1 : ℕ) ≤ n.primeFactors.prod id :=
  Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))

theorem Conjectures.Cuts.Taskadb7c778d69a458436d5ef44 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → x5 = (15 : ℕ) * x4 → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3 := by
  intro x1 hx1
  refine ⟨Real.log ((((15 : ℕ) ^ (2 : ℕ) : ℕ) : ℝ)), ?_⟩
  intro x4 x5 _hx4 _hlt hcop _heven heq _hrad
  have hdvd : x4 ∣ x5 := ⟨15, by omega⟩
  have h1 : x4 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  have h5 : x5 = 15 := by omega
  subst h1
  subst h5
  have hrad : (1 : ℕ) ≤ ((1 : ℕ) * 15 * (((15 : ℕ) - 1) / 2) * (((15 : ℕ) + 1) / 2)).primeFactors.prod id :=
    taskadb7_rad_one_le _
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) + x1) *
      Real.log ((((1 : ℕ) * 15 * (((15 : ℕ) - 1) / 2) * (((15 : ℕ) + 1) / 2)).primeFactors.prod id : ℕ) : ℝ) := by
    refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
    exact_mod_cast hrad
  linarith
