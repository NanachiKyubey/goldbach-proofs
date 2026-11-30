import Mathlib

-- child 1 en: For polynomials of degree at least 4 on dense subsets, bound non-permuted triple collisions possessing a local pair match by O(M^eps |A|^3).
-- child 1 zh: 对次数至少为 4 的整系数多项式在稠密子集上，将具有局部两项匹配的非重排三元组碰撞数控制在 O(M^eps |A|^3)。
-- child 2 en: For polynomials of degree at least 4 on dense subsets, bound non-permuted triple collisions avoiding all five local pair matches by O(M^eps |A|^3).
-- child 2 zh: 对次数至少为 4 的整系数多项式在稠密子集上，将避开全部五类局部两项匹配的非重排三元组碰撞数控制在 O(M^eps |A|^3)。

theorem Conjectures.Cuts.Cut09933061b73e0c0a98acc0c2
    (h_local : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, (↑x7 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x9.card : ℝ) → have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => x9; have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (u : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(u x14) : ℤ) x1; (↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ (∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ (⇑x15 : Fin (3 : ℕ) → Fin (3 : ℕ))) ∧ ∃ (p q : Fin (3 : ℕ) × Fin (3 : ℕ)), p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ (x14.1 p.1 + x14.1 p.2 = x14.2 q.1 + x14.2 q.2 ∨ x14.1 p.1 ^ (2 : ℕ) + x14.1 p.2 ^ (2 : ℕ) = x14.2 q.1 ^ (2 : ℕ) + x14.2 q.2 ^ (2 : ℕ) ∨ x14.1 p.1 * x14.1 p.2 = x14.2 q.1 * x14.2 q.2 ∨ ((↑(x14.1 p.1) : ℤ) - (↑(x14.1 p.2) : ℤ)) ^ (2 : ℕ) = ((↑(x14.2 q.1) : ℤ) - (↑(x14.2 q.2) : ℤ)) ^ (2 : ℕ) ∨ Polynomial.eval (↑(x14.1 p.1) : ℤ) x1 + Polynomial.eval (↑(x14.1 p.2) : ℤ) x1 = Polynomial.eval (↑(x14.2 q.1) : ℤ) x1 + Polynomial.eval (↑(x14.2 q.2) : ℤ) x1)}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ))
    (h_generic : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, (↑x7 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x9.card : ℝ) → have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => x9; have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (u : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(u x14) : ℤ) x1; (↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ (∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ (⇑x15 : Fin (3 : ℕ) → Fin (3 : ℕ))) ∧ ¬∃ (p q : Fin (3 : ℕ) × Fin (3 : ℕ)), p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ (x14.1 p.1 + x14.1 p.2 = x14.2 q.1 + x14.2 q.2 ∨ x14.1 p.1 ^ (2 : ℕ) + x14.1 p.2 ^ (2 : ℕ) = x14.2 q.1 ^ (2 : ℕ) + x14.2 q.2 ^ (2 : ℕ) ∨ x14.1 p.1 * x14.1 p.2 = x14.2 q.1 * x14.2 q.2 ∨ ((↑(x14.1 p.1) : ℤ) - (↑(x14.1 p.2) : ℤ)) ^ (2 : ℕ) = ((↑(x14.2 q.1) : ℤ) - (↑(x14.2 q.2) : ℤ)) ^ (2 : ℕ) ∨ Polynomial.eval (↑(x14.1 p.1) : ℤ) x1 + Polynomial.eval (↑(x14.1 p.2) : ℤ) x1 = Polynomial.eval (↑(x14.2 q.1) : ℤ) x1 + Polynomial.eval (↑(x14.2 q.2) : ℤ) x1)}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     (↑x7 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x9.card : ℝ) →                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x9;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14) : ℤ) x1;                       (↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ (⇑x15 : Fin (3 : ℕ) → Fin (3 : ℕ))}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ)) := by
  classical
  intro x1 hx1 hx1ne x4 hx4
  obtain ⟨C₁, hC₁, hl⟩ := h_local x1 hx1 hx1ne x4 hx4
  obtain ⟨C₂, hC₂, hg⟩ := h_generic x1 hx1 hx1ne x4 hx4
  refine ⟨C₁ + C₂, Left.add_pos hC₁ hC₂, fun x7 hx7 x9 hx9 hdense => ?_⟩
  let x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => x9
  let x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun u => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(u x14) : ℤ) x1
  let L (z : (Fin (3 : ℕ) → ℕ) × (Fin (3 : ℕ) → ℕ)) : Prop :=
    ∃ (p q : Fin (3 : ℕ) × Fin (3 : ℕ)), p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧
      (z.1 p.1 + z.1 p.2 = z.2 q.1 + z.2 q.2 ∨
       z.1 p.1 ^ (2 : ℕ) + z.1 p.2 ^ (2 : ℕ) = z.2 q.1 ^ (2 : ℕ) + z.2 q.2 ^ (2 : ℕ) ∨
       z.1 p.1 * z.1 p.2 = z.2 q.1 * z.2 q.2 ∨
       ((↑(z.1 p.1) : ℤ) - (↑(z.1 p.2) : ℤ)) ^ (2 : ℕ) = ((↑(z.2 q.1) : ℤ) - (↑(z.2 q.2) : ℤ)) ^ (2 : ℕ) ∨
       Polynomial.eval (↑(z.1 p.1) : ℤ) x1 + Polynomial.eval (↑(z.1 p.2) : ℤ) x1 = Polynomial.eval (↑(z.2 q.1) : ℤ) x1 + Polynomial.eval (↑(z.2 q.2) : ℤ) x1)
  let S := {z ∈ x12.product x12 | x13 z.1 = x13 z.2 ∧ ∀ (σ : Equiv.Perm (Fin (3 : ℕ))), z.2 ≠ z.1 ∘ (⇑σ : Fin (3 : ℕ) → Fin (3 : ℕ))}
  let S₁ := {z ∈ x12.product x12 | x13 z.1 = x13 z.2 ∧ (∀ (σ : Equiv.Perm (Fin (3 : ℕ))), z.2 ≠ z.1 ∘ (⇑σ : Fin (3 : ℕ) → Fin (3 : ℕ))) ∧ L z}
  let S₂ := {z ∈ x12.product x12 | x13 z.1 = x13 z.2 ∧ (∀ (σ : Equiv.Perm (Fin (3 : ℕ))), z.2 ≠ z.1 ∘ (⇑σ : Fin (3 : ℕ) → Fin (3 : ℕ))) ∧ ¬L z}
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro z hz
    obtain ⟨hm, hs, hp⟩ := Finset.mem_filter.mp hz
    by_cases hLz : L z
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hs, hp, hLz⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hs, hp, hLz⟩)
  have hcard : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le S₁ S₂)
  have hb₁ : (S₁.card : ℝ) ≤ C₁ * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ) := hl x7 hx7 x9 hx9 hdense
  have hb₂ : (S₂.card : ℝ) ≤ C₂ * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ) := hg x7 hx7 x9 hx9 hdense
  change (S.card : ℝ) ≤ (C₁ + C₂) * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ)
  calc
    (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hcard
    _ ≤ C₁ * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ) + C₂ * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ) := by linarith
    _ = (C₁ + C₂) * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ) := by ring
