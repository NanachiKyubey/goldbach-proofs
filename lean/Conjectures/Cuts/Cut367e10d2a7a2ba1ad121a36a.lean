import Mathlib

-- child 1 zh: 对次数至少为 4 的整系数多项式，控制存在两项乘积相等的非对角八元四元组碰撞数。
-- child 1 en: For polynomials of degree at least 4, bound off-diagonal eight-tuple collisions having a matching pair product.
-- child 2 zh: 对次数至少为 4 的整系数多项式，控制无两项乘积相等且满足其余排他条件的八元四元组碰撞数。
-- child 2 en: For polynomials of degree at least 4, bound eight-tuple collisions with no matching pair product and the remaining exclusion conditions.

theorem Conjectures.Cuts.Cut367e10d2a7a2ba1ad121a36a
  (hProd : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4)
  (hNoProd : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2) ∧
        6 ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card ∧
        ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
          z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
          z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∧
          P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠ P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ) ∧
          (P.natDegree = 4 → ((z.1 p₁.1 : ℤ) - (z.1 p₁.2 : ℤ)) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - (z.2 p₂.2 : ℤ)) ^ 2) ∧
          z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2)).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :
  (∀ (x1 : Polynomial ℤ), (4 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8; (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11.1 x12.1 ≠ x11.2 x12.2) ∧ (6 : ℕ) ≤ (Finset.image x11.1 Finset.univ ∪ Finset.image x11.2 Finset.univ).card ∧ ∀ (x12 x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 → x13.1 ≠ x13.2 → x11.1 x12.1 + x11.1 x12.2 ≠ x11.2 x13.1 + x11.2 x13.2 ∧ x11.1 x12.1 ^ (2 : ℕ) + x11.1 x12.2 ^ (2 : ℕ) ≠ x11.2 x13.1 ^ (2 : ℕ) + x11.2 x13.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x11.1 x12.1) : ℤ) x1 + Polynomial.eval (↑(x11.1 x12.2) : ℤ) x1 ≠ Polynomial.eval (↑(x11.2 x13.1) : ℤ) x1 + Polynomial.eval (↑(x11.2 x13.2) : ℤ) x1 ∧ (x1.natDegree = (4 : ℕ) → ((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ) ∧ x11.1 x12.1 * x11.1 x12.2 ≠ x11.2 x13.1 * x11.2 x13.2)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, h1⟩ := hProd P hdeg ε hε
  obtain ⟨C₂, hC₂, h2⟩ := hNoProd P hdeg ε hε
  refine ⟨C₁ + C₂, by linarith, fun M hM A hA => ?_⟩
  have h1m := h1 M hM A hA
  have h2m := h2 M hM A hA
  let T := Fintype.piFinset fun _ : Fin 4 => A
  let S := (T.product T).filter (fun z =>
    (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
    (∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2) ∧
    6 ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card ∧
    ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
      z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∧
      P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠ P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ) ∧
      (P.natDegree = 4 → ((z.1 p₁.1 : ℤ) - (z.1 p₁.2 : ℤ)) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - (z.2 p₂.2 : ℤ)) ^ 2 ∧
        z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2))
  let S₁ := (T.product T).filter (fun z =>
    (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
    (∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧ z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2))
  let S₂ := (T.product T).filter (fun z =>
    (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
    (∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2) ∧
    6 ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card ∧
    ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
      z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∧
      P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠ P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ) ∧
      (P.natDegree = 4 → ((z.1 p₁.1 : ℤ) - (z.1 p₁.2 : ℤ)) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - (z.2 p₂.2 : ℤ)) ^ 2) ∧
      z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2)
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro z hz
    obtain ⟨hzTT, hPsum, hdisj, hcard6, hcond⟩ := Finset.mem_filter.mp hz
    by_cases hpr : ∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧ z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzTT, hPsum, hpr⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hPsum, hdisj, hcard6, fun p₁ p₂ hp₁ hp₂ => ?_⟩)
      have hc := hcond p₁ p₂ hp₁ hp₂
      refine ⟨hc.1, hc.2.1, hc.2.2.1, fun h4 => (hc.2.2.2 h4).1, ?_⟩
      intro heq
      exact hpr ⟨p₁, p₂, hp₁, hp₂, heq⟩
  have hle : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  calc
    (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hle
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 + C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := add_le_add h1m h2m
    _ = (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring
