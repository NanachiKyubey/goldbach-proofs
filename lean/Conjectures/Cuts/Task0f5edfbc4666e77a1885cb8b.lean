import Mathlib

/-- Small sum cut: for sums bounded by `1000000` the radical of the triple is at least `1`,
so the exponent `2` and the constant `1000000` already dominate every admissible pair. -/
theorem Conjectures.Cuts.Task0f5edfbc4666e77a1885cb8b :
    ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 → x4 + x5 ≤ (1000000 : ℕ) → ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1 := by
  refine ⟨2, 1000000, by norm_num, by norm_num, 0, ?_⟩
  intro x4 x5 _ _ _ _ _ hsum
  have hrad : (1 : ℕ) ≤ (x4 * x5 * (x4 + x5)).primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have hrad' : (1 : ℝ) ≤ (((x4 * x5 * (x4 + x5)).primeFactors.prod id : ℕ) : ℝ) := by
    exact_mod_cast hrad
  have hpow : (1 : ℝ) ≤ (((x4 * x5 * (x4 + x5)).primeFactors.prod id : ℕ) : ℝ) ^ (2 : ℝ) :=
    Real.one_le_rpow hrad' (by norm_num)
  have hsum' : ((x4 : ℝ) + (x5 : ℝ)) ≤ 1000000 := by
    have h : ((x4 + x5 : ℕ) : ℝ) ≤ ((1000000 : ℕ) : ℝ) := by exact_mod_cast hsum
    push_cast at h
    exact h
  nlinarith
