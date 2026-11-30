import Mathlib

open scoped BigOperators

theorem Conjectures.Cuts.Taskab73db1b976d755cc9c44646 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 : ℕ), x5 ≤ x6 → ↑{x8 : ℕ | x8 ∈ Finset.Icc (4 : ℕ) x6 ∧ ((4 : ℕ) ≤ x8 ∧ Even x8 ∧ ¬∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 + x10 = x8) ∧ ∃ (x9 : ℕ), x8 = (4 : ℕ) * x9}.ncard ≤ x4 * ↑x6 ^ ((4 / 7 : ℝ) + x1) ∧ (0 : ℕ) ≤ x5) := by

  intro x1 hx1 hx1'
  refine ⟨(1 : ℝ), 1, by norm_num, ?_⟩
  intro x6 hx6
  refine ⟨?_, by norm_num⟩
  have hx6R : (1 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hx6
  have hexp : (1 : ℝ) ≤ (4 / 7 : ℝ) + x1 := by linarith
  have hmain : ∀ (T : Set ℕ), T ⊆ ↑(Finset.Icc (4 : ℕ) x6) →
      (T.ncard : ℝ) ≤ (x6 : ℝ) ^ ((4 / 7 : ℝ) + x1) := by
    intro T hT
    have hcard : T.ncard ≤ (Finset.Icc (4 : ℕ) x6).card := by
      have h := Set.ncard_le_ncard hT (Finset.finite_toSet (Finset.Icc (4 : ℕ) x6))
      simpa using h
    have hcard2 : (Finset.Icc (4 : ℕ) x6).card ≤ x6 := by
      rw [Nat.card_Icc]
      omega
    have hle : T.ncard ≤ x6 := le_trans hcard hcard2
    have hcast : (T.ncard : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hle
    calc (T.ncard : ℝ) ≤ (x6 : ℝ) := hcast
      _ = (x6 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (x6 : ℝ) ^ ((4 / 7 : ℝ) + x1) := Real.rpow_le_rpow_of_exponent_le hx6R hexp
  calc (↑{x8 : ℕ | x8 ∈ Finset.Icc (4 : ℕ) x6 ∧ ((4 : ℕ) ≤ x8 ∧ Even x8 ∧ ¬∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 + x10 = x8) ∧ ∃ (x9 : ℕ), x8 = (4 : ℕ) * x9}.ncard : ℝ)
      ≤ (x6 : ℝ) ^ ((4 / 7 : ℝ) + x1) := hmain _ (fun y hy => hy.1)
    _ = (1 : ℝ) * (x6 : ℝ) ^ ((4 / 7 : ℝ) + x1) := by ring
