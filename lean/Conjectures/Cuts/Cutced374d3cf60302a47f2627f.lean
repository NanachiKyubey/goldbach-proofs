import Mathlib

-- child 1 zh: 对三次整系数多项式，当支撑充分大且左右四元组下标总和相等时，控制八项全互异且无匹配两项和或平方和的碰撞数。
-- child 1 en: For cubic integer polynomials with large support, bound eight-distinct quadruple collisions having equal total index sum and no matching pair sum or square sum.
-- child 2 zh: 对三次整系数多项式，当支撑充分大且左右四元组下标总和不等时，控制八项全互异且无匹配两项和或平方和的碰撞数。
-- child 2 en: For cubic integer polynomials with large support, bound eight-distinct quadruple collisions having unequal total index sum and no matching pair sum or square sum.

theorem Conjectures.Cuts.Cutced374d3cf60302a47f2627f
  (hTotalSum : ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (M : ℝ) ^ (ε / 3) < (A.card : ℝ) →
        let T := Fintype.piFinset fun _ : Fin 4 => A
        let w := fun t : Fin 4 → ℕ => ∑ j : Fin 4, P.eval (t j : ℤ)
        let C1 := (T.product T).filter (fun z => w z.1 = w z.2 ∧ ∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2)
        let C2 := C1.filter (fun z => ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
          z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2)
        let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
        ((C2.filter (fun z => (U z).card = 8 ∧ ∑ j : Fin 4, z.1 j = ∑ j : Fin 4, z.2 j)).card : ℝ) ≤
          C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5)
  (hUnequalSum : ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (M : ℝ) ^ (ε / 3) < (A.card : ℝ) →
        let T := Fintype.piFinset fun _ : Fin 4 => A
        let w := fun t : Fin 4 → ℕ => ∑ j : Fin 4, P.eval (t j : ℤ)
        let C1 := (T.product T).filter (fun z => w z.1 = w z.2 ∧ ∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2)
        let C2 := C1.filter (fun z => ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
          z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2)
        let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
        ((C2.filter (fun z => (U z).card = 8 ∧ ∑ j : Fin 4, z.1 j ≠ ∑ j : Fin 4, z.2 j)).card : ℝ) ≤
          C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) :
  ∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (↑x6 : ℝ) ^ (x3 / (3 : ℝ)) < (↑x8.card : ℝ) → have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8; have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13) : ℤ) x1; have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2}; have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)}; have x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ; (↑{x16 ∈ x14 | (x15 x16).card = (8 : ℕ)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, h1⟩ := hTotalSum P hdeg ε hε
  obtain ⟨C₂, hC₂, h2⟩ := hUnequalSum P hdeg ε hε
  refine ⟨C₁ + C₂, by linarith, fun M hM A hA hAcard => ?_⟩
  have h1m := h1 M hM A hA hAcard
  have h2m := h2 M hM A hA hAcard
  let T := Fintype.piFinset fun _ : Fin 4 => A
  let w := fun t : Fin 4 → ℕ => ∑ j : Fin 4, P.eval (t j : ℤ)
  let C1 := (T.product T).filter (fun z => w z.1 = w z.2 ∧ ∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2)
  let C2 := C1.filter (fun z => ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
    z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
    z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2)
  let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
  have hsub : (C2.filter (fun z => (U z).card = 8)) ⊆
      (C2.filter (fun z => (U z).card = 8 ∧ ∑ j : Fin 4, z.1 j = ∑ j : Fin 4, z.2 j)) ∪
      (C2.filter (fun z => (U z).card = 8 ∧ ∑ j : Fin 4, z.1 j ≠ ∑ j : Fin 4, z.2 j)) := by
    intro z hz
    obtain ⟨hzC, hzU⟩ := Finset.mem_filter.mp hz
    by_cases hs : ∑ j : Fin 4, z.1 j = ∑ j : Fin 4, z.2 j
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzC, hzU, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, hzU, hs⟩)
  have hcard_le : ((C2.filter (fun z => (U z).card = 8)).card : ℝ) ≤
      ((C2.filter (fun z => (U z).card = 8 ∧ ∑ j : Fin 4, z.1 j = ∑ j : Fin 4, z.2 j)).card : ℝ) +
      ((C2.filter (fun z => (U z).card = 8 ∧ ∑ j : Fin 4, z.1 j ≠ ∑ j : Fin 4, z.2 j)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc
    (_ : ℝ) ≤ ((C2.filter (fun z => (U z).card = 8 ∧ ∑ j : Fin 4, z.1 j = ∑ j : Fin 4, z.2 j)).card : ℝ) +
        ((C2.filter (fun z => (U z).card = 8 ∧ ∑ j : Fin 4, z.1 j ≠ ∑ j : Fin 4, z.2 j)).card : ℝ) := hcard_le
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 + C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := add_le_add h1m h2m
    _ = (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by ring
