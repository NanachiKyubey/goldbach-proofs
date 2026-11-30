import Mathlib

theorem Conjectures.Cuts.Taskc121646315d8d723246f391e : (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x1 → (0 : ℕ) < x2 → (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) → (1 : ℕ) ≤ x3.rank → x3.rank ^ (2 : ℕ) < (Set.range x3).ncard → x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard → Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) → x1 ≤ (1000 : ℕ) → ∃ (x12 : Finset (Fin x1)) (x13 : Finset (Fin x2)) (x14 : ℝ), (x14 = (0 : ℝ) ∨ x14 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x15 ∈ x12.product x13 | x3 x15.1 x15.2 ≠ x14}.card ≤ x12.card * x13.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro m n M hm hn h01 hr1 hr2 hr3 hcontra hm1000
  exfalso
  have hr1r : (1 : ℝ) ≤ (↑M.rank : ℝ) := by exact_mod_cast hr1
  have h3 : (1 : ℝ) ≤ (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.one_le_rpow hr1r (by norm_num)
  have hexp : (10 : ℝ) ≤ 300 * (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
    nlinarith [h3]
  have hbig : (1024 : ℝ) ≤
      Real.rpow 2 ((300 : ℝ) * (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    have h10 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hstep := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hexp
    calc (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := h10
      _ ≤ _ := hstep
  have hrange : Set.range M = Set.image M Set.univ := Set.image_univ.symm
  have hncard : (Set.range M).ncard ≤ m := by
    rw [hrange]
    calc (Set.image M Set.univ).ncard ≤ (Set.univ : Set (Fin m)).ncard :=
          Set.ncard_image_le Set.finite_univ
      _ = m := by rw [Set.ncard_univ]; simp
  have hm1000r : (m : ℝ) ≤ 1000 := by exact_mod_cast hm1000
  have hnc : ((Set.range M).ncard : ℝ) ≤ 1000 := by
    have h1 : ((Set.range M).ncard : ℝ) ≤ (m : ℝ) := by exact_mod_cast hncard
    linarith
  linarith [hcontra, hbig, hnc]
