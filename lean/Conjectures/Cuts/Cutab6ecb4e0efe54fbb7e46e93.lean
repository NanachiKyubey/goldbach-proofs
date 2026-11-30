import Mathlib

/-!
# 拆题：残留四元组碰撞，按支撑大小两分

小支撑 |A| ≤ M^(ε/4)：碰撞対总数 ≤ |T×T| = K^8 ≤ K^4·M^ε，取 C=1 即可（平凡计数）；
大支撑 |A| > M^(ε/4)：真正的计数节省所在。两支覆盖全部情形，常数取 max。
-/

-- child 1 zh: 小支撑（|A| ≤ M^(ε/4)）时，残留四元组碰撞 ≤ C·M^ε·|A|⁴。
-- child 2 zh: 大支撑（|A| > M^(ε/4)）时，同一界成立。

theorem Conjectures.Cuts.Cutab6ecb4e0efe54fbb7e46e93
    (h₁ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (↑x8.card : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / 4) →                   let x10 : ℕ → ℤ := fun (x10 : ℕ) => Polynomial.eval (↑x10 : ℤ) x1;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x10 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x10 (x15.1 x16.1) = x10 (x15.2 x16.2);                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)), x17.1 ≠ x17.2 ∧ x18.1 ≠ x18.2 ∧ x10 (x16.1 x17.1) + x10 (x16.1 x17.2) = x10 (x16.2 x18.1) + x10 (x16.2 x18.2);                   (↑{x17 ∈ x14 | ¬x15 x17 ∧ ¬x16 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (↑x6 : ℝ) ^ (x3 / 4) < (↑x8.card : ℝ) →                   let x10 : ℕ → ℤ := fun (x10 : ℕ) => Polynomial.eval (↑x10 : ℤ) x1;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x10 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x10 (x15.1 x16.1) = x10 (x15.2 x16.2);                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)), x17.1 ≠ x17.2 ∧ x18.1 ≠ x18.2 ∧ x10 (x16.1 x17.1) + x10 (x16.1 x17.2) = x10 (x16.2 x18.1) + x10 (x16.2 x18.2);                   (↑{x17 ∈ x14 | ¬x15 x17 ∧ ¬x16 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ))
    : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   let x10 : ℕ → ℤ := fun (x10 : ℕ) => Polynomial.eval (↑x10 : ℤ) x1;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x10 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x10 (x15.1 x16.1) = x10 (x15.2 x16.2);                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)), x17.1 ≠ x17.2 ∧ x18.1 ≠ x18.2 ∧ x10 (x16.1 x17.1) + x10 (x16.1 x17.2) = x10 (x16.2 x18.1) + x10 (x16.2 x18.2);                   (↑{x17 ∈ x14 | ¬x15 x17 ∧ ¬x16 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ) := by
  intro P hdeg eps heps
  obtain ⟨C₁, hC₁, H₁⟩ := h₁ P hdeg eps heps
  obtain ⟨C₂, hC₂, H₂⟩ := h₂ P hdeg eps heps
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro M hM A hA
  by_cases h : (A.card : ℝ) ≤ (M : ℝ) ^ (eps / 4)
  · have hmain := H₁ M hM A hA h
    have hle : C₁ * (M : ℝ) ^ eps * (A.card : ℝ) ^ (4 : ℕ)
        ≤ max C₁ C₂ * (M : ℝ) ^ eps * (A.card : ℝ) ^ (4 : ℕ) := by
      gcongr
      exact le_max_left _ _
    exact le_trans hmain hle
  · have hlt : (M : ℝ) ^ (eps / 4) < (A.card : ℝ) := lt_of_not_ge h
    have hmain := H₂ M hM A hA hlt
    have hle : C₂ * (M : ℝ) ^ eps * (A.card : ℝ) ^ (4 : ℕ)
        ≤ max C₁ C₂ * (M : ℝ) ^ eps * (A.card : ℝ) ^ (4 : ℕ) := by
      gcongr
      exact le_max_right _ _
    exact le_trans hmain hle