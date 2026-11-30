import Mathlib

-- child 1 zh: 对次数至少为 4 的整系数多项式，控制存在两项普通和、平方和、乘积、绝对间距或多项式和匹配的高次六元三元组碰撞数。
-- child 1 en: For polynomials of degree at least 4, bound six-distinct triple collisions having a matching pair sum, square sum, product, distance, or polynomial sum.
-- child 2 zh: 对次数至少为 4 的整系数多项式，控制六个下标两两互异且不存在上述五类两项局部匹配的三元组碰撞数。
-- child 2 en: For polynomials of degree at least 4, bound six-distinct triple collisions avoiding all five types of matching pair relations.

theorem Conjectures.Cuts.Cut6eac742d21c5919672e92272
  (hPairMatch : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      let w := fun t : Fin 3 → ℕ => ∑ j : Fin 3, P.eval (t j : ℤ)
      ((T.product T).filter (fun z =>
        w z.1 = w z.2 ∧
        ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          (z.1 p₁.1 + z.1 p₁.2 = z.2 p₂.1 + z.2 p₂.2 ∨
           z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 = z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∨
           z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2 ∨
           ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∨
           P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) = P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ)))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3)
  (hNoPairMatch : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      let w := fun t : Fin 3 → ℕ => ∑ j : Fin 3, P.eval (t j : ℤ)
      ((T.product T).filter (fun z =>
        w z.1 = w z.2 ∧ (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
        Function.Injective z.1 ∧ Function.Injective z.2 ∧
        ∀ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
          z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∧
          z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2 ∧
          ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∧
          P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠ P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :
  ∀ (x1 : Polynomial ℤ), (4 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (3 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8; have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1; ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ (∀ (x13 : Fin (3 : ℕ) × Fin (3 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, h1⟩ := hPairMatch P hdeg ε hε
  obtain ⟨C₂, hC₂, h2⟩ := hNoPairMatch P hdeg ε hε
  refine ⟨C₁ + C₂, by linarith, fun M hM A hA => ?_⟩
  have h1m := h1 M hM A hA
  have h2m := h2 M hM A hA
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let w := fun t : Fin 3 → ℕ => ∑ j : Fin 3, P.eval (t j : ℤ)
  let S := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
    Function.Injective z.1 ∧ Function.Injective z.2)
  let S₁ := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧
    ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
      (z.1 p₁.1 + z.1 p₁.2 = z.2 p₂.1 + z.2 p₂.2 ∨
       z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 = z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∨
       z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2 ∨
       ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∨
       P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) = P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ)))
  let S₂ := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
    Function.Injective z.1 ∧ Function.Injective z.2 ∧
    ∀ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
      z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∧
      z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2 ∧
      ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∧
      P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠ P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ))
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro z hz
    obtain ⟨hzTT, hzw, hdisj, hinj1, hinj2⟩ := Finset.mem_filter.mp hz
    by_cases hpm : ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
        (z.1 p₁.1 + z.1 p₁.2 = z.2 p₂.1 + z.2 p₂.2 ∨
         z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 = z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∨
         z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2 ∨
         ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∨
         P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) = P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzTT, hzw, hpm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hzw, hdisj, hinj1, hinj2, fun p₁ p₂ hp₁ hp₂ => ?_⟩)
      push Not at hpm
      exact hpm p₁ p₂ hp₁ hp₂
  have hcard : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  calc
    (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hcard
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 + C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := add_le_add h1m h2m
    _ = (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
