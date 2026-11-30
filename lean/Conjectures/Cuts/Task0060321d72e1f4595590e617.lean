import Mathlib

open scoped BigOperators

theorem Conjectures.Cuts.Task0060321d72e1f4595590e617 : (∀ (x1 : ℕ), ((0 : ℝ) < ∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2, (if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ)) * if Nat.Prime (x1 - x2) then Real.log ↑(x1 - x2) else (0 : ℝ)) → (0 : ℕ) < {x3 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x3 ∧ Nat.Prime (x1 - x3)}.card) := by

  intro n hsum
  by_contra hcon
  set S : Finset ℕ := (Finset.range (n + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (n - q)) with hS
  have hcard : S.card = 0 := by omega
  have hempty : S = ∅ := Finset.card_eq_zero.mp hcard
  have hsum0 : (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      (if Nat.Prime p then Real.log (p : ℝ) else (0 : ℝ)) *
      (if Nat.Prime (n - p) then Real.log ((n - p : ℕ) : ℝ) else (0 : ℝ))) = 0 := by
    refine Finset.sum_eq_zero (fun p hp => ?_)
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hnp : ¬ Nat.Prime (n - p) := by
      intro h
      have hmem : p ∈ S := by
        rw [hS, Finset.mem_filter]
        exact ⟨(Finset.mem_filter.mp hp).1, hpp, h⟩
      rw [hempty] at hmem
      simpa using hmem
    simp [hpp, hnp]
  rw [hsum0] at hsum
  exact lt_irrefl (0 : ℝ) hsum
