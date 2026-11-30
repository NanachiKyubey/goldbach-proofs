import Mathlib

-- child 1 zh: 对三次整系数多项式，控制八个下标全互异、无匹配两项和或平方和，且满足总和差至多为 2、左右三项子集等和或三项和等于对侧二加一线性组合的四元组碰撞数。
-- child 1 en: For cubic integer polynomials, bound eight-distinct quadruple collisions without matching pair sums or square sums satisfying sum difference at most 2, 3-vs-3 equal subset sums, or a 3-to-(2+1) linear relation.
-- child 2 zh: 对三次整系数多项式，控制八个下标全互异、无匹配两项和或平方和，且排除上述四类带符号三元线性约束的不可约四元组碰撞数。
-- child 2 en: For cubic integer polynomials, bound eight-distinct quadruple collisions without matching pair sums or square sums avoiding all four classes of signed three-term linear constraints.

theorem Conjectures.Cuts.Cut3d79a12fc7c9aa5d7961905d
  (hSigned3Linear : ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        w z.1 = w z.2 ∧ (U z).card = 8 ∧
        (|(∑ j : Fin 4, (z.1 j : ℤ)) - (∑ j : Fin 4, (z.2 j : ℤ))| ≤ 2 ∨
         (∃ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ)) ∨
         (∃ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ)) ∨
         (∃ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ))))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5)
  (hCoreResidual : ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        w z.1 = w z.2 ∧ (∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2) ∧
        (∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
          z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2) ∧
        (U z).card = 8 ∧
        2 < |(∑ j : Fin 4, (z.1 j : ℤ)) - (∑ j : Fin 4, (z.2 j : ℤ))| ∧
        (∀ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) ≠ (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ)) ∧
        (∀ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) ≠ 2 * (z.2 a : ℤ) + (z.2 b : ℤ)) ∧
        (∀ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) ≠ 2 * (z.1 a : ℤ) + (z.1 b : ℤ)))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) :
  (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   have x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)};                   have x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ;                   ↑{x15 ∈ x13 | (x14 x15).card = (8 : ℕ)}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (5 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, h₁⟩ := hSigned3Linear P hdeg ε hε
  obtain ⟨C₂, hC₂, h₂⟩ := hCoreResidual P hdeg ε hε
  refine ⟨C₁ + C₂, by linarith, fun M hM A hA => ?_⟩
  let T := Fintype.piFinset fun _ : Fin 4 => A
  let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
  let C1 := (T.product T).filter (fun z => w z.1 = w z.2 ∧ ∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2)
  let C2 := C1.filter (fun z => ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
    z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
    z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2)
  let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
  let S := C2.filter (fun z => (U z).card = 8)
  let F₁ := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ (U z).card = 8 ∧
    (|(∑ j : Fin 4, (z.1 j : ℤ)) - (∑ j : Fin 4, (z.2 j : ℤ))| ≤ 2 ∨
     (∃ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ)) ∨
     (∃ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ)) ∨
     (∃ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ))))
  let F₂ := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ (∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2) ∧
    (∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
      z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2) ∧
    (U z).card = 8 ∧
    2 < |(∑ j : Fin 4, (z.1 j : ℤ)) - (∑ j : Fin 4, (z.2 j : ℤ))| ∧
    (∀ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) ≠ (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ)) ∧
    (∀ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) ≠ 2 * (z.2 a : ℤ) + (z.2 b : ℤ)) ∧
    (∀ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) ≠ 2 * (z.1 a : ℤ) + (z.1 b : ℤ)))
  have hsub : S ⊆ F₁ ∪ F₂ := by
    intro z hz
    obtain ⟨hzC2, h8⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzC1, hzPair⟩ := Finset.mem_filter.mp hzC2
    obtain ⟨hzTT, hweq, hcross⟩ := Finset.mem_filter.mp hzC1
    by_cases hcond : (|(∑ j : Fin 4, (z.1 j : ℤ)) - (∑ j : Fin 4, (z.2 j : ℤ))| ≤ 2 ∨
        (∃ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ)) ∨
        (∃ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ)) ∨
        (∃ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ)))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzTT, hweq, h8, hcond⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hweq, hcross, hzPair, h8, ?_⟩)
      push_neg at hcond
      exact ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩
  have hcardReal : (S.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le F₁ F₂)
  have hb₁ : (F₁.card : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := h₁ M hM A hA
  have hb₂ : (F₂.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := h₂ M hM A hA
  change (S.card : ℝ) ≤ (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5
  calc
    (S.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := hcardReal
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 + C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 :=
        (add_le_add hb₁ hb₂)
    _ = (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by ring
