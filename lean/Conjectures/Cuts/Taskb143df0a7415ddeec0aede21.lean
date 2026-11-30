import Mathlib

theorem Conjectures.Cuts.Taskb143df0a7415ddeec0aede21 :
    (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → x4 + x5 ≤ (x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ (2 : ℕ) → ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1) := by
  refine ⟨2, 1, by norm_num, by norm_num, 0, ?_⟩
  intro a b _ha _hab _hcop _hN _hlt hle
  rw [one_mul, Real.rpow_two]
  have hcast : ((a + b : ℕ) : ℝ) ≤ (((a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hle
  rw [Nat.cast_add, Nat.cast_pow] at hcast
  exact hcast
