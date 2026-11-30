import Mathlib

-- child 1 zh: 对次数至少为 4 的整系数多项式，控制存在共享下标或同侧重复下标的三元组等和碰撞数。
-- child 1 en: For polynomials of degree at least 4, bound triple collisions having a shared index or a repeated coordinate on either side.
-- child 2 zh: 对次数至少为 4 的整系数多项式，控制六个下标两两互异的三元组等和碰撞数。
-- child 2 en: For polynomials of degree at least 4, bound triple collisions with all six indices pairwise distinct.

theorem Conjectures.Cuts.Cut512bfc3c770d0adde71eee27
  (hSharedOrRep : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      let w := fun t : Fin 3 → ℕ => ∑ j : Fin 3, P.eval (t j : ℤ)
      ((T.product T).filter (fun z =>
        w z.1 = w z.2 ∧ (∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ σ) ∧
        ((∃ q : Fin 3 × Fin 3, z.1 q.1 = z.2 q.2) ∨
          ¬Function.Injective z.1 ∨ ¬Function.Injective z.2))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3)
  (hDistinct6 : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      let w := fun t : Fin 3 → ℕ => ∑ j : Fin 3, P.eval (t j : ℤ)
      ((T.product T).filter (fun z =>
        w z.1 = w z.2 ∧ (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
        Function.Injective z.1 ∧ Function.Injective z.2)).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :
  ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → (2 : ℕ) + (1 : ℕ) ≤ x7 → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10; have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1; ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ) := by
  intro P hdeg3 hne3 ε hε
  have hdeg4 : 4 ≤ P.natDegree := by omega
  obtain ⟨C₁, hC₁, h1⟩ := hSharedOrRep P hdeg4 ε hε
  obtain ⟨C₂, hC₂, h2⟩ := hDistinct6 P hdeg4 ε hε
  refine ⟨C₁ + C₂, by linarith, fun M _ hM3 A hA => ?_⟩
  have h1m := h1 M hM3 A hA
  have h2m := h2 M hM3 A hA
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let w := fun t : Fin 3 → ℕ => ∑ j : Fin 3, P.eval (t j : ℤ)
  let S := (T.product T).filter (fun z => w z.1 = w z.2 ∧ ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ σ)
  let S₁ := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ (∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ σ) ∧
    ((∃ q : Fin 3 × Fin 3, z.1 q.1 = z.2 q.2) ∨ ¬Function.Injective z.1 ∨ ¬Function.Injective z.2))
  let S₂ := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
    Function.Injective z.1 ∧ Function.Injective z.2)
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro z hz
    have hzTT := (Finset.mem_filter.mp hz).1
    have hzw := (Finset.mem_filter.mp hz).2.1
    have hzperm := (Finset.mem_filter.mp hz).2.2
    by_cases hcond : (∃ q : Fin 3 × Fin 3, z.1 q.1 = z.2 q.2) ∨ ¬Function.Injective z.1 ∨ ¬Function.Injective z.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzTT, hzw, hzperm, hcond⟩)
    · push Not at hcond
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hzw, hcond.1, hcond.2.1, hcond.2.2⟩)
  have hcard : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  calc
    (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hcard
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 + C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := add_le_add h1m h2m
    _ = (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
