import Mathlib

theorem Conjectures.Cuts.Task4455a001294dabd41c88ae41 : (∀ (x1 : ℕ),   x1 = (0 : ℕ) →     have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => ↑((x3 ^ (2 : ℕ) + (1 : ℕ)).factorization x4) * Real.log ↑x4;     have x4 : ℕ → Bool → ℝ := fun (x4 : ℕ) (x5 : Bool) => ∑ x6 ∈ Finset.Ioc x4 ((2 : ℕ) * x4), {x7 ∈ (x6 ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x4 < x7 ∧ x7 ^ (100000 : ℕ) ≤ x6 ^ (132301 : ℕ) ∧ if x5 = Bool.true then x7 ^ (20 : ℕ) ≤ x6 ^ (23 : ℕ) else x6 ^ (23 : ℕ) < x7 ^ (20 : ℕ)}.sum (x3 x6);     ∃ x5 > x1, x4 x5 Bool.false ≤ (53 / 100 : ℝ) * ↑x5 * Real.log ↑x5) := by
  dsimp only
  intro B hB
  subst B
  refine ⟨1, by norm_num, ?_⟩
  have hpow : ¬ (5 : ℕ) ^ 100000 ≤ 2 ^ 132301 := by
    have hbase : (2 : ℕ) ^ 4 < 5 ^ 2 := by norm_num
    have h := Nat.pow_lt_pow_left hbase (by norm_num : 50000 ≠ 0)
    have h2 : (2 : ℕ) ^ 132301 < 2 ^ 200000 :=
      Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    rw [← pow_mul, ← pow_mul] at h
    exact not_le.mpr (h2.trans h)
  rw [show Finset.Ioc (1 : ℕ) 2 = {2} by decide, Finset.sum_singleton]
  have hpf : (2 ^ 2 + 1).primeFactors = {5} := by norm_num [Nat.primeFactors]
  rw [hpf, Finset.filter_singleton]
  simp [hpow]
