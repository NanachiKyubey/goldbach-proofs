import Mathlib

-- child 1 zh: 对次数至少为 4 的整系数多项式，控制存在两项绝对间距相等或两项乘积相等的无共享指标四元组碰撞数。
-- child 1 en: For polynomials of degree at least 4, bound disjoint-index quadruple collisions with a matching pair difference magnitude or product.
-- child 2 zh: 对次数至少为 4 的整系数多项式，在排除两项普通和、平方和、多项式等和及两项间距与乘积匹配后，控制去重坐标至少 6 的不可约残差四元组碰撞数。
-- child 2 en: For degree at least 4 polynomials, bound irreducible residual collisions with support at least 6 excluding pair sums, square sums, polynomial sums, pair gaps, and pair products.

theorem Conjectures.Cuts.Cut1bae2deb1f2f62d3607f4a26
  (hGapProd : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (∀ i j : Fin 4, z.1 i ≠ z.2 j) ∧
        (∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          (((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∨
           z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2)))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4)
  (hCore : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2) ∧
        (6 ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card) ∧
        (∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
          z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∧
          P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠
            P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ) ∧
          ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∧
          z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :
  (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | (6 : ℕ) ≤ (Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ).card};                   (↑{x15 ∈ x14 | ∀ (x16 x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x16.1 ≠ x16.2 → x17.1 ≠ x17.2 → Polynomial.eval (↑(x15.1 x16.1) : ℤ) x1 + Polynomial.eval (↑(x15.1 x16.2) : ℤ) x1 ≠ Polynomial.eval (↑(x15.2 x17.1) : ℤ) x1 + Polynomial.eval (↑(x15.2 x17.2) : ℤ) x1}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, h₁⟩ := hGapProd P hdeg ε hε
  obtain ⟨C₂, hC₂, h₂⟩ := hCore P hdeg ε hε
  refine ⟨C₁ + C₂, by linarith, fun M hM A hA => ?_⟩
  let T := Fintype.piFinset fun _ : Fin 4 => A
  let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
  let D := (T.product T).filter (fun z => w z.1 = w z.2 ∧ ∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2)
  let R := D.filter (fun z => ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
    z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
    z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2)
  let S := R.filter (fun z => 6 ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card)
  let U := S.filter (fun z => ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
    P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠
      P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ))
  let F₁ := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ (∀ i j : Fin 4, z.1 i ≠ z.2 j) ∧
    (∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
      (((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∨
       z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2)))
  let F₂ := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ (∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2) ∧
    (6 ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card) ∧
    (∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
      z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∧
      P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠
        P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ) ∧
      ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∧
      z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2))
  have hsub : U ⊆ F₁ ∪ F₂ := by
    intro z hz
    obtain ⟨hzS, hzU⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzR, hzCard⟩ := Finset.mem_filter.mp hzS
    obtain ⟨hzD, hzRcond⟩ := Finset.mem_filter.mp hzR
    obtain ⟨hzT, hweq, hcross⟩ := Finset.mem_filter.mp hzD
    by_cases h1 : ∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
        (((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∨
         z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzT, hweq, fun i j => hcross (i, j), h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzT, hweq, hcross, hzCard, ?_⟩)
      intro p₁ p₂ hp₁ hp₂
      have hr := hzRcond p₁ p₂ hp₁ hp₂
      have hu := hzU p₁ p₂ hp₁ hp₂
      push_neg at h1
      have h12 := h1 p₁ p₂ hp₁ hp₂
      exact ⟨hr.1, hr.2, hu, h12.1, h12.2⟩
  have hcardReal : (U.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le F₁ F₂)
  have hb₁ : (F₁.card : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := h₁ M hM A hA
  have hb₂ : (F₂.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := h₂ M hM A hA
  change (U.card : ℝ) ≤ (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4
  calc
    (U.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := hcardReal
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 + C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 :=
        (add_le_add hb₁ hb₂)
    _ = (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring
