import Mathlib

theorem refutation :
    ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (1000 : ℕ) < x3 → (0 : ℕ) < x4 → (∀ (x9 : Fin x3) (x10 : Fin x4), x5 x9 x10 = (0 : ℝ) ∨ x5 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → (1000 : ℕ) ≤ x5.rank → ∀ (x12 : Finset (Fin x3)) (x13 : Finset (Fin x4)), (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x15 : ℝ), ∀ x16 ∈ x12, ∀ x18 ∈ x13, x5 x16 x18 = x15) := by
  intro H
  classical
  set A : Matrix (Fin 1001) (Fin 1001) ℝ := 1
  have hrank : A.rank = 1001 := by simp [A]
  have hbin : ∀ (i j : Fin 1001), A i j = (0 : ℝ) ∨ A i j = (1 : ℝ) := by
    intro i j
    by_cases hij : i = j
    · right; simp [A, hij]
    · left; simp [A, hij]
  have hexp : (0 : ℝ) ≤ (1 : ℝ) * (A.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
    rw [hrank]
    have : (0 : ℝ) ≤ ((1001 : ℕ) : ℝ) := by positivity
    exact mul_nonneg zero_le_one (Real.rpow_nonneg this _)
  have htwo : (1 : ℝ) ≤ Real.rpow (2 : ℝ) ((1 : ℝ) * (A.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
    Real.one_le_rpow (by norm_num) hexp
  have harea : (↑(1001 : ℕ) : ℝ) * (↑(1001 : ℕ) : ℝ) ≤
      ((Finset.univ : Finset (Fin 1001)).card : ℝ) * ((Finset.univ : Finset (Fin 1001)).card : ℝ) *
        Real.rpow (2 : ℝ) ((1 : ℝ) * (A.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    have hcard : ((Finset.univ : Finset (Fin 1001)).card : ℝ) = (1001 : ℝ) := by simp
    rw [hcard]
    have hprod : (0 : ℝ) ≤ (↑(1001 : ℕ) : ℝ) * (↑(1001 : ℕ) : ℝ) := by positivity
    exact le_mul_of_one_le_right hprod htwo
  obtain ⟨c, hc⟩ := H 1 (by norm_num) 1001 1001 A (by norm_num) (by norm_num) (by norm_num)
    hbin (by omega) (by omega) Finset.univ Finset.univ harea
  have h1 : A (0 : Fin 1001) (0 : Fin 1001) = c := hc 0 (Finset.mem_univ _) 0 (Finset.mem_univ _)
  have h2 : A (0 : Fin 1001) (1 : Fin 1001) = c := hc 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
  have hne : (0 : Fin 1001) ≠ (1 : Fin 1001) := by decide
  have e1 : A (0 : Fin 1001) (0 : Fin 1001) = (1 : ℝ) := by simp [A]
  have e2 : A (0 : Fin 1001) (1 : Fin 1001) = (0 : ℝ) := by simp [A, hne]
  linarith

theorem Conjectures.Cuts.Refuteb88187179d22bef628a8eab3 : ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (1000 : ℕ) < x3 → (0 : ℕ) < x4 → (∀ (x9 : Fin x3) (x10 : Fin x4), x5 x9 x10 = (0 : ℝ) ∨ x5 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → (1000 : ℕ) ≤ x5.rank → ∀ (x12 : Finset (Fin x3)) (x13 : Finset (Fin x4)), (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x15 : ℝ), ∀ x16 ∈ x12, ∀ x18 ∈ x13, x5 x16 x18 = x15) := by
  first
  | exact refutation
