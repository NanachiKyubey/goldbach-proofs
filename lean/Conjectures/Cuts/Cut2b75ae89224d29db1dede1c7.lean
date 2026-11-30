import Mathlib

-- child 1 zh: 对四次整系数多项式，控制存在一对两项绝对间距相等的无共享指标四元组碰撞数。
-- child 1 en: For quartic integer polynomials, bound disjoint-index quadruple collisions with a matching pair difference magnitude.
-- child 2 zh: 对四次整系数多项式，控制存在一对两项乘积相等的无共享指标四元组碰撞数。
-- child 2 en: For quartic integer polynomials, bound disjoint-index quadruple collisions with a matching pair product.
-- child 3 zh: 对四次及以上整系数多项式，在排除两项普通和、平方和、多项式等和及四次情形的两项间距与乘积匹配后，控制去重坐标至少 6 的剩余四元组碰撞数。
-- child 3 en: For degree at least 4 polynomials, bound residual collisions with support at least 6 excluding pair sums, square sums, polynomial sums, and quartic matching pair gaps or products.

theorem Conjectures.Cuts.Cut2b75ae89224d29db1dede1c7
  (hGap4 : ∀ P : Polynomial ℤ, P.natDegree = 4 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (∀ i j : Fin 4, z.1 i ≠ z.2 j) ∧
        (∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4)
  (hProd4 : ∀ P : Polynomial ℤ, P.natDegree = 4 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (∀ i j : Fin 4, z.1 i ≠ z.2 j) ∧
        (∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2))).card ≤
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
          (P.natDegree = 4 →
            ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∧
            z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2)))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :
  (∀ (x1 : Polynomial ℤ), (4 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8; let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1; have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2}; have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)}; have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | (6 : ℕ) ≤ (Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ).card}; (↑{x15 ∈ x14 | ∀ (x16 x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x16.1 ≠ x16.2 → x17.1 ≠ x17.2 → Polynomial.eval (↑(x15.1 x16.1) : ℤ) x1 + Polynomial.eval (↑(x15.1 x16.2) : ℤ) x1 ≠ Polynomial.eval (↑(x15.2 x17.1) : ℤ) x1 + Polynomial.eval (↑(x15.2 x17.2) : ℤ) x1}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  classical
  intro P hdeg ε hε
  obtain ⟨C₃, hC₃, h₃⟩ := hCore P hdeg ε hε
  by_cases hdeg4 : P.natDegree = 4
  · obtain ⟨C₁, hC₁, h₁⟩ := hGap4 P hdeg4 ε hε
    obtain ⟨C₂, hC₂, h₂⟩ := hProd4 P hdeg4 ε hε
    refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
    intro M hM A hA
    have b₁ := h₁ M hM A hA
    have b₂ := h₂ M hM A hA
    have b₃ := h₃ M hM A hA
    dsimp only at b₁ b₂ b₃ ⊢
    let T := Fintype.piFinset (fun _ : Fin 4 => A)
    let w := fun u : Fin 4 → ℕ => ∑ j : Fin 4, P.eval (u j : ℤ)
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
        ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2))
    let F₂ := (T.product T).filter (fun z =>
      w z.1 = w z.2 ∧ (∀ i j : Fin 4, z.1 i ≠ z.2 j) ∧
      (∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
        z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2))
    let F₃ := (T.product T).filter (fun z =>
      w z.1 = w z.2 ∧ (∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2) ∧
      (6 ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card) ∧
      (∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
        z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
        z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∧
        P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠
          P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ) ∧
        (P.natDegree = 4 →
          ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∧
          z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2)))
    have hsub : U ⊆ F₁ ∪ (F₂ ∪ F₃) := by
      intro z hz
      obtain ⟨hzS, hzU⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzR, hzCard⟩ := Finset.mem_filter.mp hzS
      obtain ⟨hzD, hzRcond⟩ := Finset.mem_filter.mp hzR
      obtain ⟨hzT, hweq, hcross⟩ := Finset.mem_filter.mp hzD
      by_cases h1 : ∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzT, hweq, fun i j => hcross (i, j), h1⟩)
      · by_cases h2 : ∃ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
            z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hzT, hweq, fun i j => hcross (i, j), h2⟩))
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_filter.mpr ⟨hzT, hweq, hcross, hzCard, ?_⟩
          intro p₁ p₂ hp₁ hp₂
          have hr := hzRcond p₁ p₂ hp₁ hp₂
          have hu := hzU p₁ p₂ hp₁ hp₂
          refine ⟨hr.1, hr.2, hu, ?_⟩
          intro _
          push Not at h1 h2
          exact ⟨h1 p₁ p₂ hp₁ hp₂, h2 p₁ p₂ hp₁ hp₂⟩
    have hcardNat : U.card ≤ F₁.card + (F₂.card + F₃.card) :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hcardReal : (U.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) + (F₃.card : ℝ) := by
      have hcast : (U.card : ℝ) ≤ (F₁.card : ℝ) + ((F₂.card : ℝ) + (F₃.card : ℝ)) := by
        exact_mod_cast hcardNat
      linarith
    have hb₁ : (F₁.card : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := b₁
    have hb₂ : (F₂.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := b₂
    have hb₃ : (F₃.card : ℝ) ≤ C₃ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := b₃
    change (U.card : ℝ) ≤ (C₁ + C₂ + C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4
    calc
      (U.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) + (F₃.card : ℝ) := hcardReal
      _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 +
          C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 +
          C₃ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by linarith
      _ = _ := by ring
  · refine ⟨C₃, hC₃, ?_⟩
    intro M hM A hA
    have b₃ := h₃ M hM A hA
    dsimp only at b₃ ⊢
    let T := Fintype.piFinset (fun _ : Fin 4 => A)
    let w := fun u : Fin 4 → ℕ => ∑ j : Fin 4, P.eval (u j : ℤ)
    let D := (T.product T).filter (fun z => w z.1 = w z.2 ∧ ∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2)
    let R := D.filter (fun z => ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
      z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2)
    let S := R.filter (fun z => 6 ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card)
    let U := S.filter (fun z => ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠
        P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ))
    let F₃ := (T.product T).filter (fun z =>
      w z.1 = w z.2 ∧ (∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2) ∧
      (6 ≤ (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card) ∧
      (∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
        z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
        z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∧
        P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) ≠
          P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ) ∧
        (P.natDegree = 4 →
          ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 ≠ ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∧
          z.1 p₁.1 * z.1 p₁.2 ≠ z.2 p₂.1 * z.2 p₂.2)))
    have hsub : U ⊆ F₃ := by
      intro z hz
      obtain ⟨hzS, hzU⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzR, hzCard⟩ := Finset.mem_filter.mp hzS
      obtain ⟨hzD, hzRcond⟩ := Finset.mem_filter.mp hzR
      obtain ⟨hzT, hweq, hcross⟩ := Finset.mem_filter.mp hzD
      refine Finset.mem_filter.mpr ⟨hzT, hweq, hcross, hzCard, ?_⟩
      intro p₁ p₂ hp₁ hp₂
      exact ⟨(hzRcond p₁ p₂ hp₁ hp₂).1, (hzRcond p₁ p₂ hp₁ hp₂).2, hzU p₁ p₂ hp₁ hp₂,
        fun h => absurd h hdeg4⟩
    have hcardReal : (U.card : ℝ) ≤ (F₃.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcardReal.trans b₃
