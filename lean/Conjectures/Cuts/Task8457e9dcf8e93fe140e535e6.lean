import Mathlib

/-!
# Cut premise 1/2 of `L-joshi-abc-cut-c2d73cbc39b95b209f6519d4`

The cut quantifies over coprime pairs `x4`, `x5` with `x5 = 2 * x4`.  Since `x4 ∣ x5` and the
pair is coprime, `Nat.eq_one_of_dvd_coprimes` forces `x4 = 1`, hence `x5 = 2`.  The inequality then
degenerates to `log 4 ≤ (1 + x1) * log (rad 12) + x3`, which holds with `x3 = log 4` because the
radical is at least `1` (so its logarithm is nonnegative) and `1 + x1 > 0`.  No height machinery
is needed for this premise.
-/

private lemma task8457_rad_one_le (n : ℕ) : (1 : ℕ) ≤ n.primeFactors.prod id :=
  Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))

private lemma task8457_log_rad_nonneg (n : ℕ) :
    (0 : ℝ) ≤ Real.log (((n.primeFactors.prod id : ℕ) : ℝ)) := by
  refine Real.log_nonneg ?_
  exact_mod_cast task8457_rad_one_le n

theorem Conjectures.Cuts.Task8457e9dcf8e93fe140e535e6 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x5 = (2 : ℕ) * x4 → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 ^ (2 : ℕ) * (x5 ^ (2 : ℕ) - x4 ^ (2 : ℕ)) * x5 ^ (2 : ℕ)).primeFactors.prod id) + x3 := by
  intro x1 hx1
  refine ⟨Real.log ↑((2 : ℕ) ^ (2 : ℕ)), ?_⟩
  intro x4 x5 _hx4 _hlt hcop hx5
  have hdvd : x4 ∣ x5 := ⟨2, by omega⟩
  have h1 : x4 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  subst h1
  have h5 : x5 = 2 := by omega
  subst h5
  have hrad := task8457_log_rad_nonneg ((1 : ℕ) ^ (2 : ℕ) * ((2 : ℕ) ^ (2 : ℕ) - (1 : ℕ) ^ (2 : ℕ)) * (2 : ℕ) ^ (2 : ℕ))
  have hcoef : (0 : ℝ) ≤ 1 + x1 := by linarith
  have hmul : (0 : ℝ) ≤ (1 + x1) * Real.log ↑(((1 : ℕ) ^ (2 : ℕ) * ((2 : ℕ) ^ (2 : ℕ) - (1 : ℕ) ^ (2 : ℕ)) * (2 : ℕ) ^ (2 : ℕ)).primeFactors.prod id) :=
    mul_nonneg hcoef hrad
  linarith
