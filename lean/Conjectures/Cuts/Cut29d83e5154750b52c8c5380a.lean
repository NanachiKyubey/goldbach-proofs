import Mathlib

-- child 1 en: For cubic integer polynomials and M >= 3, bound non-permuted triple collisions by O(M^eps |A|^4).
-- child 1 zh: 对三次整系数多项式及 M >= 3，将非重排三元组碰撞数控制在 O(M^eps |A|^4)。
-- child 2 en: For integer polynomials of degree at least 4 and M >= 3, bound non-permuted triple collisions by O(M^eps |A|^3).
-- child 2 zh: 对次数至少为 4 的整系数多项式及 M >= 3，将非重排三元组碰撞数控制在 O(M^eps |A|^3)。

theorem Conjectures.Cuts.Cut29d83e5154750b52c8c5380a
    (h_cubic : ∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → (2 : ℕ) + (1 : ℕ) ≤ x6 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6, have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (u : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(u x13)) x1; (↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card : ℝ) ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ (4 : ℕ))
    (h_higher : ∀ (x1 : Polynomial ℤ), (4 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → (2 : ℕ) + (1 : ℕ) ≤ x6 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6, have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (u : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(u x13)) x1; (↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card : ℝ) ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 (2 : ℕ) + (1 : ℕ) ≤ x6 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
  intro x1 hx1 x3 hx3
  by_cases hdeg : x1.natDegree = (3 : ℕ)
  · obtain ⟨C, hC, hb⟩ := h_cubic x1 hdeg x3 hx3
    refine ⟨C, hC, fun x6 hx6 hx63 x9 hx9 => ?_⟩
    simpa only [if_pos hdeg] using hb x6 hx6 hx63 x9 hx9
  · obtain ⟨C, hC, hb⟩ := h_higher x1 (by omega) x3 hx3
    refine ⟨C, hC, fun x6 hx6 hx63 x9 hx9 => ?_⟩
    simpa only [if_neg hdeg] using hb x6 hx6 hx63 x9 hx9
