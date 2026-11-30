import Mathlib

-- child 1 zh: 小差集或极稀疏区（A 的差集大小不超过 M 的 ε 除 2 次幂乘 A.card 的两倍，或 A.card 不超过 M 的 ε 除 2 次幂）时，三次整系数多项式下的过滤碰撞四元组数不超过某个正常数乘 M 的 ε 次幂乘 A.card 的五次幂。
-- child 1 en: In the small difference-set or extremely sparse region the filtered collision count of quadruples for a cubic integer polynomial is bounded by a positive constant times M to the epsilon times A.card to the fifth.
-- child 2 zh: 剩余情形（差集大小严格超过 M 的 ε 除 2 次幂乘 A.card 的两倍，且 A.card 严格超过 M 的 ε 除 2 次幂）下，同一过滤碰撞计数满足同样的上界。
-- child 2 en: In the remaining case the same filtered collision count obeys the same upper bound.

theorem Conjectures.Cuts.Cute58c76333d4bcca936432843
    (hExtremeDensity : ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let diffCard : ℕ := ((A ×ˢ A).image (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))).card
        let qs : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
        let f : (Fin 4 → ℕ) → ℤ := fun x => ∑ i : Fin 4, Polynomial.eval (↑(x i) : ℤ) P
        let collision : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
          {z ∈ qs.product qs | f z.1 = f z.2 ∧ ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2}
        let filtered : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
          {z ∈ collision | ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
            z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
            z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2}
        let support : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) → Finset ℕ :=
          fun z => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
        ((diffCard : ℝ) ≤ 2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ∨
          (A.card : ℝ) ≤ (M : ℝ) ^ (ε / 2)) →
        (↑{z ∈ filtered | 7 ≤ (support z).card}.card : ℝ) ≤
          C * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5)
    (hMiddleSparse : ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let diffCard : ℕ := ((A ×ˢ A).image (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))).card
        let qs : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
        let f : (Fin 4 → ℕ) → ℤ := fun x => ∑ i : Fin 4, Polynomial.eval (↑(x i) : ℤ) P
        let collision : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
          {z ∈ qs.product qs | f z.1 = f z.2 ∧ ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2}
        let filtered : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
          {z ∈ collision | ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
            z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
            z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2}
        let support : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) → Finset ℕ :=
          fun z => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
        (2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) < (diffCard : ℝ) ∧
          (M : ℝ) ^ (ε / 2) < (A.card : ℝ)) →
        (↑{z ∈ filtered | 7 ≤ (support z).card}.card : ℝ) ≤
          C * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5) :
    (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let qs : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
        let f : (Fin 4 → ℕ) → ℤ := fun x => ∑ i : Fin 4, Polynomial.eval (↑(x i) : ℤ) P
        let collision : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
          {z ∈ qs.product qs | f z.1 = f z.2 ∧ ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2}
        let filtered : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
          {z ∈ collision | ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
            z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
            z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2}
        let support : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) → Finset ℕ :=
          fun z => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
        (↑{z ∈ filtered | 7 ≤ (support z).card}.card : ℝ) ≤
          C * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5) := by
  intro P hP ε hε
  obtain ⟨C₁, hC₁pos, hC₁⟩ := hExtremeDensity P hP ε hε
  obtain ⟨C₂, hC₂pos, hC₂⟩ := hMiddleSparse P hP ε hε
  refine ⟨C₁ + C₂, add_pos hC₁pos hC₂pos, ?_⟩
  intro M hM A hA
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hprod : (0 : ℝ) ≤ (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5 :=
    mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hMpos ε)) (by positivity)
  by_cases hcase :
    (((A ×ˢ A).image (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))).card : ℝ) ≤
        2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ∨ (A.card : ℝ) ≤ (M : ℝ) ^ (ε / 2)
  · have h := hC₁ M hM A hA hcase
    dsimp only at h ⊢
    nlinarith [h, hprod, hC₂pos]
  · push_neg at hcase
    have h := hC₂ M hM A hA hcase
    dsimp only at h ⊢
    nlinarith [h, hprod, hC₁pos]
