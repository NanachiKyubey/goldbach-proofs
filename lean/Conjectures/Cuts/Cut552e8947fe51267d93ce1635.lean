import Mathlib

-- child 1 zh: 复用行模式数至多为秩平方的统一近单色矩形界。
-- child 1 en: Reuse the uniform near-monochromatic rectangle bound for at most rank squared row patterns.
-- child 2 zh: 仅当不同的行模式数和列模式数都超过实秩平方时，证明统一近单色矩形界。
-- child 2 en: Prove the uniform near-monochromatic rectangle bound when both row-pattern and column-pattern counts exceed rank squared.

theorem Conjectures.Cuts.Cut552e8947fe51267d93ce1635
    (hFew : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (Set.range x4).ncard ≤ x4.rank ^ (2 : ℕ) → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (hBoth : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) → 1 ≤ M.rank →
      M.rank ^ 2 < (Set.range M).ncard →
      M.rank ^ 2 < (Set.range M.transpose).ncard →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = 0 ∨ v = 1) ∧
        4 * (M.rank + 1) * ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)).card ≤
          A.card * B.card ∧
        (m : ℝ) * n ≤ (A.card : ℝ) * B.card * Real.rpow 2
          (C * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < (Set.range x4).ncard → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  classical
  obtain ⟨C₁, hC₁, hfew⟩ := hFew
  obtain ⟨C₂, hC₂, hboth⟩ := hBoth
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro m n M hm hn hb hr hrows
  by_cases hc : (Set.range M.transpose).ncard ≤ M.rank ^ 2
  · obtain ⟨A, B, v, hv, herr, hbound⟩ := hfew n m M.transpose hn hm
      (fun i j => hb j i) (by simpa only [Matrix.rank_transpose] using hr)
      (by simpa only [Matrix.rank_transpose] using hc)
    have herrors :
        ((B.product A).filter (fun ij => M ij.1 ij.2 ≠ v)).card =
        ((A.product B).filter (fun ij => M.transpose ij.1 ij.2 ≠ v)).card := by
      apply Finset.card_bij (fun ij _ => (ij.2, ij.1))
      · intro ij hij
        obtain ⟨hij, hne⟩ := Finset.mem_filter.mp hij
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hne⟩
      · intro a _ha b _hb hab
        exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
      · intro ij hij
        obtain ⟨hij, hne⟩ := Finset.mem_filter.mp hij
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
        exact ⟨(ij.2, ij.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hne⟩, rfl⟩
    refine ⟨B, A, v, hv, ?_, ?_⟩
    · rw [herrors]
      simpa only [Matrix.rank_transpose, Nat.mul_comm] using herr
    · rw [Matrix.rank_transpose] at hbound
      calc
        (m : ℝ) * n = (n : ℝ) * m := by ring
        _ ≤ (A.card : ℝ) * B.card * Real.rpow 2
            (C₁ * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) := hbound
        _ = (B.card : ℝ) * A.card * Real.rpow 2
            (C₁ * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          exact mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
            (Real.rpow_nonneg (Nat.cast_nonneg M.rank) _)
  · obtain ⟨A, B, v, hv, herr, hbound⟩ :=
      hboth m n M hm hn hb hr hrows (Nat.lt_of_not_ge hc)
    refine ⟨A, B, v, hv, herr, le_trans hbound ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (Real.rpow_nonneg (Nat.cast_nonneg M.rank) _)
