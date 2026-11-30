import Mathlib
open scoped BigOperators

/-! Bounded window `M ≤ 2`: the collision set sits inside `(A^r) × (A^r)`,
hence has at most `|A|^(2r)` elements; for `|A| ≤ 2` this is absorbed by
`1024 * |A|^k` for every exponent `k` occurring in the statement. -/

theorem Conjectures.Cuts.Task5a8bb75bff7acd6f3d8b6d08 :
    ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 x6 ≤ (2 : ℕ) →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     (↑{x12 ∈ x11.product x11 | ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.1 x13) : ℤ) x1 = ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.2 x13) : ℤ) x1 ∧ (∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ (6 : ℕ) ≤ (Finset.image x12.1 Finset.univ ∪ Finset.image x12.2 Finset.univ).card ∧ ∀ (x13 x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 ≠ x13.2 → x14.1 ≠ x14.2 → x12.1 x13.1 + x12.1 x13.2 ≠ x12.2 x14.1 + x12.2 x14.2 ∧ x12.1 x13.1 ^ (2 : ℕ) + x12.1 x13.2 ^ (2 : ℕ) ≠ x12.2 x14.1 ^ (2 : ℕ) + x12.2 x14.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x12.1 x13.1) : ℤ) x1 + Polynomial.eval (↑(x12.1 x13.2) : ℤ) x1 ≠ Polynomial.eval (↑(x12.2 x14.1) : ℤ) x1 + Polynomial.eval (↑(x12.2 x14.2) : ℤ) x1 ∧ (x1.natDegree = (4 : ℕ) → ((↑(x12.1 x13.1) : ℤ) - (↑(x12.1 x13.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x12.2 x14.1) : ℤ) - (↑(x12.2 x14.2) : ℤ)) ^ (2 : ℕ)) ∧ x12.1 x13.1 * x12.1 x13.2 ≠ x12.2 x14.1 * x12.2 x14.2}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x9.card : ℝ) ^ (4 : ℕ) := by
  intro P hdeg ε hε
  refine ⟨1024, by norm_num, ?_⟩
  intro M hM hM2 A hA
  have hMeq : M = 2 := by omega
  subst hMeq
  have hAc : A.card ≤ 2 := by
    have h := Finset.card_le_card hA
    have h2 : (Finset.Icc 1 2).card = 2 := by decide
    omega
  have hX : (Fintype.piFinset fun _ : Fin 4 => A).card = A.card ^ 4 := by
    rw [Fintype.card_piFinset]
    simp
  have hprod : ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).card = A.card ^ 8 := by
    rw [show ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).card = (Fintype.piFinset fun _ : Fin 4 => A).card * (Fintype.piFinset fun _ : Fin 4 => A).card from Finset.card_product _ _, hX]
    ring
  have hcast : ((((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).card : ℕ) : ℝ) = (A.card : ℝ) ^ 8 := by
    rw [hprod]; push_cast; ring
  have hn : (A.card : ℝ) ≤ 2 := by exact_mod_cast hAc
  have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hr : (1 : ℝ) ≤ (2 : ℝ) ^ ε := Real.one_le_rpow (by norm_num) (le_of_lt hε)
  refine le_trans (b := ((((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).card : ℕ) : ℝ)) ?_ ?_
  · exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · rw [hcast]
    have step1 : (A.card : ℝ) ^ 8 ≤ 1024 * (A.card : ℝ) ^ 4 := by
      calc (A.card : ℝ) ^ 8 = (A.card : ℝ) ^ 4 * (A.card : ℝ) ^ 4 := by ring
        _ ≤ (A.card : ℝ) ^ 4 * (2 : ℝ) ^ 4 := by gcongr
        _ ≤ (A.card : ℝ) ^ 4 * 1024 := by gcongr; norm_num
        _ = 1024 * (A.card : ℝ) ^ 4 := by ring
    have step2 : 1024 * (A.card : ℝ) ^ 4 ≤ 1024 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
      have h4 : (0 : ℝ) ≤ (A.card : ℝ) ^ 4 := pow_nonneg hn0 4
      calc 1024 * (A.card : ℝ) ^ 4 = 1024 * 1 * (A.card : ℝ) ^ 4 := by ring
        _ ≤ 1024 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
            apply mul_le_mul_of_nonneg_right _ h4
            exact mul_le_mul_of_nonneg_left hr (by norm_num)
    exact le_trans step1 step2
