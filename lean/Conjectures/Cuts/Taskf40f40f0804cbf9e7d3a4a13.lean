import Mathlib

theorem Conjectures.Cuts.Taskf40f40f0804cbf9e7d3a4a13 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → x5 = (2 : ℕ) * x4 → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x5 - x4).primeFactors.prod id * (x5 + x4).primeFactors.prod id) + x3 := by
  intro x1 hx1
  refine ⟨Real.log 4, ?_⟩
  intro x4 x5 _hx4 _hlt hcop _hodd heq
  have hdvd : x4 ∣ x5 := ⟨2, by omega⟩
  have h1 : x4 = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  have h5 : x5 = 2 := by omega
  subst h1
  subst h5
  have hP : (1 : ℕ).primeFactors.prod id * (2 : ℕ).primeFactors.prod id *
      ((2 : ℕ) - 1).primeFactors.prod id * ((2 : ℕ) + 1).primeFactors.prod id = 6 := by
    norm_num [Nat.primeFactors_one, Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three]
  rw [hP]
  have hpow : ((2 : ℕ) ^ (2 : ℕ) : ℕ) = 4 := by norm_num
  rw [hpow]
  push_cast
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) + x1) * Real.log 6 :=
    mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  linarith
