import Mathlib

-- Cut of L-goldbach-cut-792bba92cd6ba2aa675ab0a4 by the size of the support A.
-- child 1 zh: 小支撑基例：|A| 至多 5 时，碰撞计数由平凡基数上界 |A|^6 直接控制。
-- child 1 en: Small-support base case: for |A| at most 5 the trivial cardinality bound |A|^6 already gives C M^eps |A|^3.
-- child 2 zh: 稀疏支撑：6 不超过 |A| 且 |A| 不超过 M^(eps/4) 时，同一平凡基数上界给出所需界。
-- child 2 en: Sparse supports: for 6 at most |A| at most M^(eps/4) the same trivial cardinality bound gives the bound.
-- child 3 zh: 稠密支撑：|A| 大于 M^(eps/4) 时是真正的多项式等和碰撞计数问题。
-- child 3 en: Dense supports: for |A| greater than M^(eps/4) this is the genuine equal-sum collision counting problem.

theorem Conjectures.Cuts.Cut99248ffa3da2096797b9c5b4
    (h₁ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (↑x8.card : ℝ) ≤ (5 : ℝ) →                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x12 ∈ x11 | x10 x12.1 = x10 x12.2};                   ↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (6 : ℝ) ≤ (↑x8.card : ℝ) → (↑x8.card : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / (4 : ℝ)) →                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x12 ∈ x11 | x10 x12.1 = x10 x12.2};                   ↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ))
    (h₃ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (↑x6 : ℝ) ^ (x3 / (4 : ℝ)) < (↑x8.card : ℝ) →                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x12 ∈ x11 | x10 x12.1 = x10 x12.2};                   ↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x12 ∈ x11 | x10 x12.1 = x10 x12.2};                   ↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  classical
  intro P hP eps heps
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁ P hP eps heps
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂ P hP eps heps
  obtain ⟨C₃, hC₃, hb₃⟩ := h₃ P hP eps heps
  refine ⟨max C₁ (max C₂ C₃), lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro M hM A hA
  have hMpos : (0 : ℝ) ≤ (M : ℝ) ^ eps := by positivity
  have hApos : (0 : ℝ) ≤ (A.card : ℝ) ^ (3 : ℕ) := by positivity
  by_cases hsmall : (A.card : ℝ) ≤ 5
  · have h := hb₁ M hM A hA hsmall
    exact le_trans h (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hMpos) hApos)
  · by_cases hdense : (M : ℝ) ^ (eps / (4 : ℝ)) < (A.card : ℝ)
    · have h := hb₃ M hM A hA hdense
      exact le_trans h (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hMpos) hApos)
    · have hcard : 6 ≤ A.card := by
        have h5 : (5 : ℝ) < (A.card : ℝ) := lt_of_not_ge hsmall
        have h5n : 5 < A.card := by exact_mod_cast h5
        omega
      have h6 : (6 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
      have h := hb₂ M hM A hA h6 (le_of_not_gt hdense)
      exact le_trans h (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hMpos) hApos)
