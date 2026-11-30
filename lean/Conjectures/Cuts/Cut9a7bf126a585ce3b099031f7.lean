import Mathlib

-- child 1 zh: 对次数至少为 4 的整系数多项式，控制六个下标两两互异且满足左右下标总和相等或存在五类两项局部匹配的三元组碰撞数。
-- child 1 en: For polynomials of degree at least 4, bound six-distinct triple collisions having equal index sums or a matching pair relation among sum, square sum, product, gap, or polynomial sum.
-- child 2 zh: 对次数至少为 4 的整系数多项式，控制六个下标两两互异且左右下标总和不等、亦不存在上述五类两项局部匹配的不可约三元组碰撞数。
-- child 2 en: For polynomials of degree at least 4, bound six-distinct triple collisions with unequal index sums and avoiding all five types of matching pair relations.

theorem Conjectures.Cuts.Cut9a7bf126a585ce3b099031f7
  (hStructMatch : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let w : (Fin 3 → ↥A) → ℤ := fun t => ∑ j : Fin 3, P.eval ((t j : ℕ) : ℤ)
      let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
      ((U.filter (fun z =>
        w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
        Function.Injective z.1 ∧ Function.Injective z.2 ∧
        ((∑ j : Fin 3, (z.1 j : ℕ)) = (∑ j : Fin 3, (z.2 j : ℕ)) ∨
         ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
           ((z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∨
            (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 = (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∨
            (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∨
            (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 = (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∨
            P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) =
              P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3)
  (hCoreResidual : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let w : (Fin 3 → ↥A) → ℤ := fun t => ∑ j : Fin 3, P.eval ((t j : ℕ) : ℤ)
      let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
      ((U.filter (fun z =>
        w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
        Function.Injective z.1 ∧ Function.Injective z.2 ∧
        (∑ j : Fin 3, (z.1 j : ℕ)) ≠ (∑ j : Fin 3, (z.2 j : ℕ)) ∧
        ∀ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          (z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) ≠ (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∧
          (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 ≠ (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∧
          (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) ≠ (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∧
          (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 ≠ (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∧
          P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) ≠
            P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :
  (∀ (x1 : Polynomial ℤ), (4 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1; have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ; ↑{x12 ∈ x11 | x10 x12.1 = x10 x12.2 ∧ (∀ (x13 x14 : Fin (3 : ℕ)), x12.1 x13 ≠ x12.2 x14) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, h1⟩ := hStructMatch P hdeg ε hε
  obtain ⟨C₂, hC₂, h2⟩ := hCoreResidual P hdeg ε hε
  refine ⟨C₁ + C₂, by linarith, fun M hM A hA => ?_⟩
  have h1m := h1 M hM A hA
  have h2m := h2 M hM A hA
  let w : (Fin 3 → ↥A) → ℤ := fun t => ∑ j : Fin 3, P.eval ((t j : ℕ) : ℤ)
  let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
  let S := U.filter (fun z =>
    w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
    Function.Injective z.1 ∧ Function.Injective z.2)
  let S₁ := U.filter (fun z =>
    w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
    Function.Injective z.1 ∧ Function.Injective z.2 ∧
    ((∑ j : Fin 3, (z.1 j : ℕ)) = (∑ j : Fin 3, (z.2 j : ℕ)) ∨
     ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
       ((z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∨
        (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 = (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∨
        (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∨
        (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 = (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∨
        P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) =
          P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))))
  let S₂ := U.filter (fun z =>
    w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
    Function.Injective z.1 ∧ Function.Injective z.2 ∧
    (∑ j : Fin 3, (z.1 j : ℕ)) ≠ (∑ j : Fin 3, (z.2 j : ℕ)) ∧
    ∀ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      (z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) ≠ (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∧
      (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 ≠ (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∧
      (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) ≠ (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∧
      (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 ≠ (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∧
      P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) ≠
        P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro z hz
    obtain ⟨hzU, hzw, hdisj, hinj1, hinj2⟩ := Finset.mem_filter.mp hz
    by_cases hcond :
        (∑ j : Fin 3, (z.1 j : ℕ)) = (∑ j : Fin 3, (z.2 j : ℕ)) ∨
        ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          ((z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∨
           (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 = (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∨
           (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∨
           (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 = (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∨
           P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) =
             P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, hzw, hdisj, hinj1, hinj2, hcond⟩)
    · push Not at hcond
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hzU, hzw, hdisj, hinj1, hinj2, hcond.1, hcond.2⟩)
  have hle : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  calc
    (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hle
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 + C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := add_le_add h1m h2m
    _ = (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
