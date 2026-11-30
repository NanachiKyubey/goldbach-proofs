import Mathlib
open scoped BigOperators

/-! Cut of `L-goldbach-cut-9eeac441ecf3e75635489010` by the size of the ambient interval: child 1 is the bounded
window `M ≤ 2`, child 2 is the tail `2+1 ≤ M`. -/

theorem Conjectures.Cuts.Cutd915c6da7786a486a914e0ee
    (h₁ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 → x6 ≤ 2 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11.1 x12.1 ≠ x11.2 x12.2) ∧ (6 : ℕ) ≤ (Finset.image x11.1 Finset.univ ∪ Finset.image x11.2 Finset.univ).card ∧ ∀ (x12 x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 → x13.1 ≠ x13.2 → x11.1 x12.1 + x11.1 x12.2 ≠ x11.2 x13.1 + x11.2 x13.2 ∧ x11.1 x12.1 ^ (2 : ℕ) + x11.1 x12.2 ^ (2 : ℕ) ≠ x11.2 x13.1 ^ (2 : ℕ) + x11.2 x13.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x11.1 x12.1) : ℤ) x1 + Polynomial.eval (↑(x11.1 x12.2) : ℤ) x1 ≠ Polynomial.eval (↑(x11.2 x13.1) : ℤ) x1 + Polynomial.eval (↑(x11.2 x13.2) : ℤ) x1 ∧ (x1.natDegree = (4 : ℕ) → ((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ)) ∧ x11.1 x12.1 * x11.1 x12.2 ≠ x11.2 x13.1 * x11.2 x13.2}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 → 2+1 ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11.1 x12.1 ≠ x11.2 x12.2) ∧ (6 : ℕ) ≤ (Finset.image x11.1 Finset.univ ∪ Finset.image x11.2 Finset.univ).card ∧ ∀ (x12 x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 → x13.1 ≠ x13.2 → x11.1 x12.1 + x11.1 x12.2 ≠ x11.2 x13.1 + x11.2 x13.2 ∧ x11.1 x12.1 ^ (2 : ℕ) + x11.1 x12.2 ^ (2 : ℕ) ≠ x11.2 x13.1 ^ (2 : ℕ) + x11.2 x13.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x11.1 x12.1) : ℤ) x1 + Polynomial.eval (↑(x11.1 x12.2) : ℤ) x1 ≠ Polynomial.eval (↑(x11.2 x13.1) : ℤ) x1 + Polynomial.eval (↑(x11.2 x13.2) : ℤ) x1 ∧ (x1.natDegree = (4 : ℕ) → ((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ)) ∧ x11.1 x12.1 * x11.1 x12.2 ≠ x11.2 x13.1 * x11.2 x13.2}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) :
    ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11.1 x12.1 ≠ x11.2 x12.2) ∧ (6 : ℕ) ≤ (Finset.image x11.1 Finset.univ ∪ Finset.image x11.2 Finset.univ).card ∧ ∀ (x12 x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 → x13.1 ≠ x13.2 → x11.1 x12.1 + x11.1 x12.2 ≠ x11.2 x13.1 + x11.2 x13.2 ∧ x11.1 x12.1 ^ (2 : ℕ) + x11.1 x12.2 ^ (2 : ℕ) ≠ x11.2 x13.1 ^ (2 : ℕ) + x11.2 x13.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x11.1 x12.1) : ℤ) x1 + Polynomial.eval (↑(x11.1 x12.2) : ℤ) x1 ≠ Polynomial.eval (↑(x11.2 x13.1) : ℤ) x1 + Polynomial.eval (↑(x11.2 x13.2) : ℤ) x1 ∧ (x1.natDegree = (4 : ℕ) → ((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ)) ∧ x11.1 x12.1 * x11.1 x12.2 ≠ x11.2 x13.1 * x11.2 x13.2}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ) := by
  intro P hdeg ε hε
  obtain ⟨c₁, hc₁, hb₁⟩ := h₁ P hdeg ε hε
  obtain ⟨c₂, hc₂, hb₂⟩ := h₂ P hdeg ε hε
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, ?_⟩
  intro M hM A hA
  by_cases hs : M ≤ 2
  · have h := hb₁ M hM hs A hA
    refine le_trans h ?_
    gcongr
    exact le_max_left _ _
  · have h3 : 2+1 ≤ M := by omega
    have h := hb₂ M hM h3 A hA
    refine le_trans h ?_
    gcongr
    exact le_max_right _ _
