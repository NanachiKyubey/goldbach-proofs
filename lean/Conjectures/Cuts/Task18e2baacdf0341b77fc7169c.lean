import Mathlib

theorem Conjectures.Cuts.Task18e2baacdf0341b77fc7169c :
    (let x1 : ℝ → ℕ → Prop := fun (x1 : ℝ) (x2 : ℕ) => ∃ x3 ∈ Finset.Icc (1 : ℕ) x2, ⌊(↑x3 : ℝ) ^ ((1 : ℝ) / x1)⌋₊ = x2;
      have x2 : ℝ → ℕ → ℝ := fun (x2 : ℝ) (x3 : ℕ) => if Nat.Prime x3 ∧ x1 x2 x3 then (↑x3 : ℝ) ^ ((1 : ℝ) - x2) * Real.log (↑x3 : ℝ) / x2 else (0 : ℝ);
      have x3 : ℕ → ℝ := fun (x3 : ℕ) => if Nat.Prime x3 then Real.log (↑x3 : ℝ) else (0 : ℝ);
      have x4 : ℝ → ℕ → ℝ := fun (x4 : ℝ) (x5 : ℕ) => x2 x4 x5 - x3 x5; ∀ (x5 x6 : ℝ) (x7 : ℕ), ∑ x8 ∈ Finset.range (x7 + (1 : ℕ)), x2 x5 x8 * x2 x6 (x7 - x8) = ∑ x8 ∈ Finset.range (x7 + (1 : ℕ)), x2 x5 x8 * x2 (1 : ℝ) (x7 - x8) + ∑ x8 ∈ Finset.range (x7 + (1 : ℕ)), x2 x6 x8 * x2 (1 : ℝ) (x7 - x8) - ∑ x8 ∈ Finset.range (x7 + (1 : ℕ)), x2 (1 : ℝ) x8 * x2 (1 : ℝ) (x7 - x8) + ∑ x8 ∈ Finset.range (x7 + (1 : ℕ)), x4 x5 x8 * x4 x6 (x7 - x8)) := by
  intro ps w base err u v n
  have hw1 (m : ℕ) : w 1 m = base m := by
    by_cases hm : Nat.Prime m
    · have hps : ps 1 m := by
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm.one_lt.le, le_rfl⟩, ?_⟩
        simp
      simp [w, base, hm, hps]
    · simp [w, base, hm]
  have hReflect :
      (∑ i ∈ Finset.range (n + 1), w v i * w 1 (n - i)) =
        ∑ i ∈ Finset.range (n + 1), w 1 i * w v (n - i) := by
    calc
      _ = ∑ i ∈ Finset.range (n + 1), w v (n - i) * w 1 (n - (n - i)) := by
        simpa using (Finset.sum_range_reflect (fun i => w v i * w 1 (n - i)) (n + 1)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_comm]
  rw [hReflect]
  simp only [hw1, err, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
