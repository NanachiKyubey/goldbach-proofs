import Mathlib
import Conjectures.Goldbach.ExceptionFourSeventhsCountingBridge

theorem Conjectures.Cuts.Taska9a6bd3d569516b018b380bc : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 : ℕ), x5 ≤ x6 → ↑{x8 : ℕ | x8 ∈ Finset.Icc (4 : ℕ) x6 ∧ ((4 : ℕ) ≤ x8 ∧ Even x8 ∧ ¬∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 + x10 = x8) ∧ ∃ (x9 : ℕ), x8 = (4 : ℕ) * x9 + (2 : ℕ)}.ncard ≤ x4 * ↑x6 ^ ((4 / 7 : ℝ) + x1)) := by
  intro x1 hx1pos hx1gt
  refine ⟨1, 0, by norm_num, ?_⟩
  intro x6 _
  set S : Set ℕ := {x8 : ℕ | x8 ∈ Finset.Icc (4 : ℕ) x6 ∧ ((4 : ℕ) ≤ x8 ∧ Even x8 ∧ ¬∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 + x10 = x8) ∧ ∃ (x9 : ℕ), x8 = (4 : ℕ) * x9 + (2 : ℕ)} with hSdef
  have hexp_pos : (0 : ℝ) < (4 / 7 : ℝ) + x1 := by linarith
  have hexp_one : (1 : ℝ) ≤ (4 / 7 : ℝ) + x1 := by linarith
  by_cases hx6 : x6 = 0
  · subst hx6
    have hSempty : S = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro n hn
      simp only [hSdef, Set.mem_setOf_eq, Finset.mem_Icc] at hn
      omega
    have hz : (↑(0 : ℕ) : ℝ) ^ ((4 / 7 : ℝ) + x1) = 0 := by
      rw [show (↑(0 : ℕ) : ℝ) = 0 by norm_num]
      exact Real.zero_rpow hexp_pos.ne'
    rw [hSempty, hz]
    simp
  · have hx6pos : (0 : ℕ) < x6 := Nat.pos_of_ne_zero hx6
    have hx6r : (1 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hx6pos
    have hsub : S ⊆ ↑(Finset.Icc (4 : ℕ) x6) := by
      intro n hn
      simp only [hSdef, Set.mem_setOf_eq] at hn
      exact hn.1
    have hcard : S.ncard ≤ x6 := by
      have h1 : S.ncard ≤ (Finset.Icc (4 : ℕ) x6).card := by
        rw [← Set.ncard_coe_finset (Finset.Icc (4 : ℕ) x6)]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Nat.card_Icc] at h1
      omega
    have hrpow : (x6 : ℝ) ≤ (x6 : ℝ) ^ ((4 / 7 : ℝ) + x1) := by
      calc (x6 : ℝ) = (x6 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x6 : ℝ) ^ ((4 / 7 : ℝ) + x1) :=
            Real.rpow_le_rpow_of_exponent_le hx6r hexp_one
    calc (↑S.ncard : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hcard
      _ ≤ (x6 : ℝ) ^ ((4 / 7 : ℝ) + x1) := hrpow
      _ = 1 * (x6 : ℝ) ^ ((4 / 7 : ℝ) + x1) := (one_mul _).symm
