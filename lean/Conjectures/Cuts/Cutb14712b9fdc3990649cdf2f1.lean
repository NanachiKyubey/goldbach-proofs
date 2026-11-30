import Mathlib

-- child 1 en: For polynomials of degree at least 4, bound disjoint-index quadruple collisions with a matching pair product.
-- child 1 zh: 对次数至少为 4 的整系数多项式，控制存在两项乘积相等的无共享指标四元组碰撞数。
-- child 2 en: For polynomials of degree at least 4, bound disjoint-index quadruple collisions with a matching squared pair difference.
-- child 2 zh: 对次数至少为 4 的整系数多项式，控制存在两项差平方相等的无共享指标四元组碰撞数。

theorem Conjectures.Cuts.Cutb14712b9fdc3990649cdf2f1
    (h_prod : ∀ (x1 : Polynomial ℤ), (4 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x8; (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ))
    (h_diff : ∀ (x1 : Polynomial ℤ), (4 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x8; (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ ((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) = ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ (((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) = ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ) ∨ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  classical
  intro x1 hx1 x3 hx3
  obtain ⟨C₁, hC₁, hp⟩ := h_prod x1 hx1 x3 hx3
  obtain ⟨C₂, hC₂, hd⟩ := h_diff x1 hx1 x3 hx3
  refine ⟨C₁ + C₂, Left.add_pos hC₁ hC₂, fun x6 hx6 x8 hx8 => ?_⟩
  let x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x8
  let S := {x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ (((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) = ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ) ∨ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2)}
  let S₁ := {x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2}
  let S₂ := {x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ ((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) = ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ)}
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro z hz
    obtain ⟨hmem, hsum, hdisj, x12, x13, hij, hkl, hor⟩ := Finset.mem_filter.mp hz
    rcases hor with hsq | hmul
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hsum, hdisj, x12, x13, hij, hkl, hsq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hsum, hdisj, x12, x13, hij, hkl, hmul⟩)
  have hcard : S.card ≤ S₁.card + S₂.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le S₁ S₂)
  have hcard_r : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hcard
  have hb₁ : (S₁.card : ℝ) ≤ C₁ * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ) := hp x6 hx6 x8 hx8
  have hb₂ : (S₂.card : ℝ) ≤ C₂ * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ) := hd x6 hx6 x8 hx8
  change (S.card : ℝ) ≤ (C₁ + C₂) * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)
  calc
    (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hcard_r
    _ ≤ C₁ * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ) + C₂ * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ) := by linarith
    _ = (C₁ + C₂) * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ) := by ring
