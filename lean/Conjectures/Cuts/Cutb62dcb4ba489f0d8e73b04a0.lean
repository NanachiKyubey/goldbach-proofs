import Mathlib

-- child 1 zh: 值碰撞部分：六个指标两两不同、两侧三元组各自单射且等值的配对中，至少有一个指标 i 满足 P(u i) = P(v i) 的那些，至多为 C·M^ε·|A|^3。
-- child 1 en: Value-collision part: among the six-distinct, injective, equal-sum pairs, those with P(u i) = P(v i) for at least one index i number at most C M^eps |A|^3.
-- child 2 zh: 非碰撞核心：同样条件下的配对中，对每个指标 i 都有 P(u i) ≠ P(v i) 的那些，至多为 C·M^ε·|A|^3。
-- child 2 en: Non-collision core: among the same pairs, those with P(u i) ≠ P(v i) for every index i number at most C M^eps |A|^3.

theorem Conjectures.Cuts.Cutb62dcb4ba489f0d8e73b04a0
    (h₁ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ (∀ (x13 : Fin (3 : ℕ) × Fin (3 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2 ∧ (∃ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12.1 x13)) x1 = Polynomial.eval (↑(x12.2 x13)) x1)}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ (∀ (x13 : Fin (3 : ℕ) × Fin (3 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2 ∧ (∀ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12.1 x13)) x1 ≠ Polynomial.eval (↑(x12.2 x13)) x1)}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ (∀ (x13 : Fin (3 : ℕ) × Fin (3 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  intro P hP ε hε
  obtain ⟨C₁, hC₁, b₁⟩ := h₁ P hP ε hε
  obtain ⟨C₂, hC₂, b₂⟩ := h₂ P hP ε hε
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro M hM A hA
  dsimp only at b₁ b₂ ⊢
  let T : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    (Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A)
  let w : (Fin 3 → ℕ) → ℤ := fun u => ∑ i : Fin 3, P.eval (↑(u i))
  let F : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    T.filter (fun z => w z.1 = w z.2 ∧ (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
      Function.Injective z.1 ∧ Function.Injective z.2)
  let F0 : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    T.filter (fun z => w z.1 = w z.2 ∧ (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
      Function.Injective z.1 ∧ Function.Injective z.2 ∧
      (∃ i : Fin 3, P.eval (↑(z.1 i)) = P.eval (↑(z.2 i))))
  let F1 : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    T.filter (fun z => w z.1 = w z.2 ∧ (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
      Function.Injective z.1 ∧ Function.Injective z.2 ∧
      (∀ i : Fin 3, P.eval (↑(z.1 i)) ≠ P.eval (↑(z.2 i))))
  have hF0 : (F0.card : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := b₁ M hM A hA
  have hF1 : (F1.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := b₂ M hM A hA
  have hunion : F = F0 ∪ F1 := by
    ext z
    simp only [F, F0, F1, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hz
      by_cases h : ∃ i : Fin 3, P.eval (↑(z.1 i)) = P.eval (↑(z.2 i))
      · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, h⟩
      · exact Or.inr ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, fun i hi => h ⟨i, hi⟩⟩
    · rintro (⟨hT, hw, hq, h1, h2, _⟩ | ⟨hT, hw, hq, h1, h2, _⟩) <;> exact ⟨hT, hw, hq, h1, h2⟩
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_filter.mp hz0 with ⟨_, _, _, _, _, hex⟩
    rcases Finset.mem_filter.mp hz1 with ⟨_, _, _, _, _, hall⟩
    obtain ⟨i, hi⟩ := hex
    exact hall i hi
  have hcard : F.card = F0.card + F1.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  change (F.card : ℝ) ≤ (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3
  rw [hcard]
  push_cast
  linarith
