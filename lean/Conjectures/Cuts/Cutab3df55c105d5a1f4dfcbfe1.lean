import Mathlib

-- child 1 zh: 对三次及以上整系数多项式，控制无共享指标且满足左右坐标总和相等或存在五类两项局部匹配的三元组碰撞数。
-- child 1 en: For polynomials of degree at least 3, bound disjoint-index triple collisions having equal index sums or a matching pair relation among sum, square sum, product, gap, or polynomial sum.
-- child 2 zh: 对三次及以上整系数多项式，控制无共享指标且左右坐标总和不等、亦不存在上述五类两项局部匹配的不可约三元组碰撞数。
-- child 2 en: For polynomials of degree at least 3, bound disjoint-index triple collisions with unequal index sums and avoiding all five types of matching pair relations.

theorem Conjectures.Cuts.Cutab3df55c105d5a1f4dfcbfe1
  (hStructMatch : ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let w : (Fin 3 → ↥A) → ℤ := fun t => ∑ j : Fin 3, P.eval ((t j : ℕ) : ℤ)
      let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
      ((U.filter (fun z =>
        w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
        ((∑ j : Fin 3, (z.1 j : ℕ)) = (∑ j : Fin 3, (z.2 j : ℕ)) ∨
         ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
           ((z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∨
            (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 = (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∨
            (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∨
            (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 = (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∨
            P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) =
              P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3)
  (hCoreResidual : ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let w : (Fin 3 → ↥A) → ℤ := fun t => ∑ j : Fin 3, P.eval ((t j : ℕ) : ℤ)
      let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
      ((U.filter (fun z =>
        w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
        (∑ j : Fin 3, (z.1 j : ℕ)) ≠ (∑ j : Fin 3, (z.2 j : ℕ)) ∧
        ∀ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          (z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) ≠ (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∧
          (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 ≠ (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∧
          (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) ≠ (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∧
          (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 ≠ (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∧
          P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) ≠
            P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :
  (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x12 ∈ x11 | x10 x12.1 = x10 x12.2};                   ↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, h₁⟩ := hStructMatch P hdeg ε hε
  obtain ⟨C₂, hC₂, h₂⟩ := hCoreResidual P hdeg ε hε
  refine ⟨C₁ + C₂, by linarith, fun M hM A hA => ?_⟩
  let w : (Fin 3 → ↥A) → ℤ := fun t => ∑ j : Fin 3, P.eval ((t j : ℕ) : ℤ)
  let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
  let W := U.filter (fun z => w z.1 = w z.2)
  let S := W.filter (fun z => ∀ i j : Fin 3, z.1 i ≠ z.2 j)
  let F₁ := U.filter (fun z =>
    w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
    ((∑ j : Fin 3, (z.1 j : ℕ)) = (∑ j : Fin 3, (z.2 j : ℕ)) ∨
     ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
       ((z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∨
        (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 = (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∨
        (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∨
        (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 = (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∨
        P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) =
          P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))))
  let F₂ := U.filter (fun z =>
    w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
    (∑ j : Fin 3, (z.1 j : ℕ)) ≠ (∑ j : Fin 3, (z.2 j : ℕ)) ∧
    ∀ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      (z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) ≠ (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∧
      (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 ≠ (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∧
      (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) ≠ (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∧
      (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 ≠ (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∧
      P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) ≠
        P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))
  have hsub : S ⊆ F₁ ∪ F₂ := by
    intro z hz
    obtain ⟨hzW, hdisj⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzU, hweq⟩ := Finset.mem_filter.mp hzW
    by_cases hcond : ((∑ j : Fin 3, (z.1 j : ℕ)) = (∑ j : Fin 3, (z.2 j : ℕ)) ∨
        ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          ((z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∨
           (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 = (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∨
           (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∨
           (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 = (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∨
           P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) =
             P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ)))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, hweq, hdisj, hcond⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzU, hweq, hdisj, ?_⟩)
      push_neg at hcond
      refine ⟨hcond.1, fun p₁ p₂ hp₁ hp₂ => ?_⟩
      exact hcond.2 p₁ p₂ hp₁ hp₂
  have hcardReal : (S.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le F₁ F₂)
  have hb₁ : (F₁.card : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := h₁ M hM A hA
  have hb₂ : (F₂.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := h₂ M hM A hA
  change (S.card : ℝ) ≤ (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3
  calc
    (S.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := hcardReal
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 + C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 :=
        (add_le_add hb₁ hb₂)
    _ = (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
