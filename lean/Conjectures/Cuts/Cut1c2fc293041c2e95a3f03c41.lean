import Mathlib

-- child 1 zh: 对次数至少为三的整系数多项式，控制左右三元组下标总和相等且非置换的等和碰撞数。
-- child 1 en: For integer polynomials of degree at least three, bound non-permutation triple collisions with equal coordinate sums.
-- child 2 zh: 对次数至少为三的整系数多项式，控制左右三元组下标总和不等且非置换的等和碰撞数。
-- child 2 en: For integer polynomials of degree at least three, bound non-permutation triple collisions with unequal coordinate sums.

theorem Conjectures.Cuts.Cut1c2fc293041c2e95a3f03c41
    (h₁ : ∀ (P : Polynomial ℤ), (3 : ℕ) ≤ P.natDegree → ∀ (ε : ℝ), (0 : ℝ) < ε →
      ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (M : ℕ), (2 : ℕ) ≤ M → (2 : ℕ) + (1 : ℕ) ≤ M →
        ∀ A ⊆ Finset.Icc (1 : ℕ) M,
          have T : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => A;
          have w : (Fin (3 : ℕ) → ℕ) → ℤ := fun (t : Fin (3 : ℕ) → ℕ) => ∑ i : Fin (3 : ℕ), Polynomial.eval (↑(t i)) P;
          ↑{z ∈ T.product T | w z.1 = w z.2 ∧ (∀ (σ : Equiv.Perm (Fin (3 : ℕ))), z.2 ≠ z.1 ∘ ⇑σ) ∧
            ∑ i : Fin (3 : ℕ), z.1 i = ∑ i : Fin (3 : ℕ), z.2 i}.card ≤
            C * ↑M ^ ε * ↑A.card ^ if P.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ))
    (h₂ : ∀ (P : Polynomial ℤ), (3 : ℕ) ≤ P.natDegree → ∀ (ε : ℝ), (0 : ℝ) < ε →
      ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (M : ℕ), (2 : ℕ) ≤ M → (2 : ℕ) + (1 : ℕ) ≤ M →
        ∀ A ⊆ Finset.Icc (1 : ℕ) M,
          have T : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => A;
          have w : (Fin (3 : ℕ) → ℕ) → ℤ := fun (t : Fin (3 : ℕ) → ℕ) => ∑ i : Fin (3 : ℕ), Polynomial.eval (↑(t i)) P;
          ↑{z ∈ T.product T | w z.1 = w z.2 ∧ (∀ (σ : Equiv.Perm (Fin (3 : ℕ))), z.2 ≠ z.1 ∘ ⇑σ) ∧
            ∑ i : Fin (3 : ℕ), z.1 i ≠ ∑ i : Fin (3 : ℕ), z.2 i}.card ≤
            C * ↑M ^ ε * ↑A.card ^ if P.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 (2 : ℕ) + (1 : ℕ) ≤ x6 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, hbound₁⟩ := h₁ P hdeg ε hε
  obtain ⟨C₂, hC₂, hbound₂⟩ := h₂ P hdeg ε hε
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun M hM2 hM3 A hA => ?_⟩
  have hm₁ := hbound₁ M hM2 hM3 A hA
  have hm₂ := hbound₂ M hM2 hM3 A hA
  let T : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 => A
  let w : (Fin 3 → ℕ) → ℤ := fun t => ∑ i : Fin 3, Polynomial.eval (↑(t i)) P
  let S := {z ∈ T.product T | w z.1 = w z.2 ∧ ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ ⇑σ}
  let S₁ := {z ∈ T.product T | w z.1 = w z.2 ∧ (∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ ⇑σ) ∧
    ∑ i : Fin 3, z.1 i = ∑ i : Fin 3, z.2 i}
  let S₂ := {z ∈ T.product T | w z.1 = w z.2 ∧ (∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ ⇑σ) ∧
    ∑ i : Fin 3, z.1 i ≠ ∑ i : Fin 3, z.2 i}
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro z hz
    obtain ⟨hzT, hzw, hzperm⟩ := Finset.mem_filter.mp hz
    by_cases hsum : ∑ i : Fin 3, z.1 i = ∑ i : Fin 3, z.2 i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzT, hzw, hzperm, hsum⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzT, hzw, hzperm, hsum⟩)
  have hcard : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  calc
    (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hcard
    _ ≤ C₁ * ↑M ^ ε * ↑A.card ^ (if P.natDegree = 3 then 4 else 3) +
        C₂ * ↑M ^ ε * ↑A.card ^ (if P.natDegree = 3 then 4 else 3) := add_le_add hm₁ hm₂
    _ = (C₁ + C₂) * ↑M ^ ε * ↑A.card ^ (if P.natDegree = 3 then 4 else 3) := by ring
