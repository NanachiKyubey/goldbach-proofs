import Mathlib

-- child 1 zh: 对任意三次整系数多项式和任意有限自然数集，满足左右存在两组互不相交的平行差关系的四元组等和碰撞数不超过 1728 倍集合基数的五次方。
-- child 1 en: For every cubic integer polynomial and every finite set of natural numbers, the number of quadruple polynomial collisions admitting two disjoint pairs of equal cross-side differences is at most 1728 times the fifth power of the set cardinality.
-- child 2 zh: 对三次整系数多项式，控制八个下标全互异、无匹配两项和或平方和、避开四类带符号三元线性约束且不存在两组互不相交平行差关系的不可约四元组碰撞数。
-- child 2 en: For cubic integer polynomials, bound eight-distinct quadruple collisions avoiding matching pair sums or square sums, the four signed three-term linear constraints, and disjoint pairs of parallel cross-side differences.
theorem Conjectures.Cuts.Cutb1888cd0b30d033ec82d1c90
    (h1 :
      ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (A : Finset ℕ),
        let T : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ : Fin 4 => A
        let w : (Fin 4 → ℕ) → ℤ := fun u => ∑ i : Fin 4, P.eval (u i : ℤ)
        {z ∈ T.product T |
          w z.1 = w z.2 ∧
          ∃ σ τ : Equiv.Perm (Fin 4),
            z.1 (σ 0) + z.2 (τ 1) = z.2 (τ 0) + z.1 (σ 1) ∧
            z.1 (σ 2) + z.2 (τ 3) = z.2 (τ 2) + z.1 (σ 3)}.card ≤
          1728 * A.card ^ 5)
    (h2 :
      ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
          let T : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ : Fin 4 => A
          let w : (Fin 4 → ℕ) → ℤ := fun u => ∑ i : Fin 4, P.eval (u i : ℤ)
          let s : (Fin 4 → ℕ) → ℕ := fun u => ∑ i : Fin 4, u i
          ({z ∈ T.product T |
            w z.1 = w z.2 ∧
            (∀ p q : Fin 4 × Fin 4, p.1 ≠ p.2 → q.1 ≠ q.2 →
              z.1 p.1 + z.1 p.2 ≠ z.2 q.1 + z.2 q.2 ∧
              z.1 p.1 ^ 2 + z.1 p.2 ^ 2 ≠ z.2 q.1 ^ 2 + z.2 q.2 ^ 2) ∧
            (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
            (s z.2 + 2 < s z.1 ∨ s z.1 + 2 < s z.2) ∧
            (∀ i j k : Fin 4,
              s z.1 + z.2 j ≠ s z.2 + z.1 i ∧
              s z.1 ≠ z.1 i + 2 * z.2 j + z.2 k ∧
              s z.2 ≠ z.2 i + 2 * z.1 j + z.1 k) ∧
            (∀ σ τ : Equiv.Perm (Fin 4),
              z.1 (σ 0) + z.2 (τ 1) ≠ z.2 (τ 0) + z.1 (σ 1) ∨
              z.1 (σ 2) + z.2 (τ 3) ≠ z.2 (τ 2) + z.1 (σ 3))}.card : ℝ) ≤
            C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   let x12 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x12 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x12.1 Finset.univ ∪ Finset.image x12.2 Finset.univ;                   (↑{x13 ∈ x10.product x10 | x11 x13.1 = x11 x13.2 ∧ (∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2) ∧ (∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)) ∧ (x12 x13).card = (8 : ℕ) ∧ (2 : ℤ) < |∑ x14 : Fin (4 : ℕ), (↑(x13.1 x14) : ℤ) - ∑ x14 : Fin (4 : ℕ), (↑(x13.2 x14) : ℤ)| ∧ (∀ (x14 x15 : Fin (4 : ℕ)), ∑ x16 : Fin (4 : ℕ), (↑(x13.1 x16) : ℤ) - (↑(x13.1 x14) : ℤ) ≠ ∑ x16 : Fin (4 : ℕ), (↑(x13.2 x16) : ℤ) - (↑(x13.2 x15) : ℤ)) ∧ (∀ (x14 x15 x16 : Fin (4 : ℕ)), ∑ x17 : Fin (4 : ℕ), (↑(x13.1 x17) : ℤ) - (↑(x13.1 x14) : ℤ) ≠ (2 : ℤ) * (↑(x13.2 x15) : ℤ) + (↑(x13.2 x16) : ℤ)) ∧ ∀ (x14 x15 x16 : Fin (4 : ℕ)), ∑ x17 : Fin (4 : ℕ), (↑(x13.2 x17) : ℤ) - (↑(x13.2 x14) : ℤ) ≠ (2 : ℤ) * (↑(x13.1 x15) : ℤ) + (↑(x13.1 x16) : ℤ)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C, hC, hC_bound⟩ := h2 P hdeg ε hε
  refine ⟨(1728 : ℝ) + C, by positivity, ?_⟩
  intro M hM A hA
  dsimp only
  have h1_nat := h1 P hdeg A
  have h2_real := hC_bound M hM A hA
  dsimp only at h1_nat h2_real
  let T : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ : Fin 4 => A
  let w : (Fin 4 → ℕ) → ℤ := fun u => ∑ i : Fin 4, P.eval (u i : ℤ)
  let s : (Fin 4 → ℕ) → ℕ := fun u => ∑ i : Fin 4, u i
  let S1 := {z ∈ T.product T |
    w z.1 = w z.2 ∧
    ∃ σ τ : Equiv.Perm (Fin 4),
      z.1 (σ 0) + z.2 (τ 1) = z.2 (τ 0) + z.1 (σ 1) ∧
      z.1 (σ 2) + z.2 (τ 3) = z.2 (τ 2) + z.1 (σ 3)}
  let S2 := {z ∈ T.product T |
    w z.1 = w z.2 ∧
    (∀ p q : Fin 4 × Fin 4, p.1 ≠ p.2 → q.1 ≠ q.2 →
      z.1 p.1 + z.1 p.2 ≠ z.2 q.1 + z.2 q.2 ∧
      z.1 p.1 ^ 2 + z.1 p.2 ^ 2 ≠ z.2 q.1 ^ 2 + z.2 q.2 ^ 2) ∧
    (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
    (s z.2 + 2 < s z.1 ∨ s z.1 + 2 < s z.2) ∧
    (∀ i j k : Fin 4,
      s z.1 + z.2 j ≠ s z.2 + z.1 i ∧
      s z.1 ≠ z.1 i + 2 * z.2 j + z.2 k ∧
      s z.2 ≠ z.2 i + 2 * z.1 j + z.1 k) ∧
    (∀ σ τ : Equiv.Perm (Fin 4),
      z.1 (σ 0) + z.2 (τ 1) ≠ z.2 (τ 0) + z.1 (σ 1) ∨
      z.1 (σ 2) + z.2 (τ 3) ≠ z.2 (τ 2) + z.1 (σ 3))}
  have hs_cast (u : Fin 4 → ℕ) : (∑ i : Fin 4, (u i : ℤ)) = (s u : ℤ) := by
    dsimp only [s]
    exact (Nat.cast_sum Finset.univ u).symm
  have hsub :
      {x13 ∈ T.product T |
        w x13.1 = w x13.2 ∧
        (∀ x14 : Fin 4 × Fin 4, x13.1 x14.1 ≠ x13.2 x14.2) ∧
        (∀ x14 x15 : Fin 4 × Fin 4, x14.1 ≠ x14.2 → x15.1 ≠ x15.2 →
          x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧
          x13.1 x14.1 ^ 2 + x13.1 x14.2 ^ 2 ≠ x13.2 x15.1 ^ 2 + x13.2 x15.2 ^ 2) ∧
        (Finset.image x13.1 Finset.univ ∪ Finset.image x13.2 Finset.univ).card = 8 ∧
        (2 : ℤ) < |∑ x14 : Fin 4, (x13.1 x14 : ℤ) - ∑ x14 : Fin 4, (x13.2 x14 : ℤ)| ∧
        (∀ x14 x15 : Fin 4, ∑ x16 : Fin 4, (x13.1 x16 : ℤ) - (x13.1 x14 : ℤ) ≠
          ∑ x16 : Fin 4, (x13.2 x16 : ℤ) - (x13.2 x15 : ℤ)) ∧
        (∀ x14 x15 x16 : Fin 4, ∑ x17 : Fin 4, (x13.1 x17 : ℤ) - (x13.1 x14 : ℤ) ≠
          (2 : ℤ) * (x13.2 x15 : ℤ) + (x13.2 x16 : ℤ)) ∧
        (∀ x14 x15 x16 : Fin 4, ∑ x17 : Fin 4, (x13.2 x17 : ℤ) - (x13.2 x14 : ℤ) ≠
          (2 : ℤ) * (x13.1 x15 : ℤ) + (x13.1 x16 : ℤ))} ⊆
      S1 ∪ S2 := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzT, hw, _, hpair, hU, habs, h3, h21, h12⟩ := hz
    by_cases hp :
        ∃ σ τ : Equiv.Perm (Fin 4),
          z.1 (σ 0) + z.2 (τ 1) = z.2 (τ 0) + z.1 (σ 1) ∧
          z.1 (σ 2) + z.2 (τ 3) = z.2 (τ 2) + z.1 (σ 3)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzT, hw, hp⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzT, hw, hpair, hU, ?_, ?_, ?_⟩)
      · rw [hs_cast z.1, hs_cast z.2, lt_abs] at habs
        rcases habs with hgt | hlt
        · left; omega
        · right; omega
      · intro i j k
        refine ⟨?_, ?_, ?_⟩
        · intro heq
          have h3ij := h3 i j
          rw [hs_cast z.1, hs_cast z.2] at h3ij
          omega
        · intro heq
          have h21ijk := h21 i j k
          rw [hs_cast z.1] at h21ijk
          omega
        · intro heq
          have h12ijk := h12 i j k
          rw [hs_cast z.2] at h12ijk
          omega
      · intro σ τ
        by_cases heq1 : z.1 (σ 0) + z.2 (τ 1) = z.2 (τ 0) + z.1 (σ 1)
        · right
          intro heq2
          exact hp ⟨σ, τ, heq1, heq2⟩
        · left
          exact heq1
  have hcard_nat :
      {x13 ∈ T.product T |
        w x13.1 = w x13.2 ∧
        (∀ x14 : Fin 4 × Fin 4, x13.1 x14.1 ≠ x13.2 x14.2) ∧
        (∀ x14 x15 : Fin 4 × Fin 4, x14.1 ≠ x14.2 → x15.1 ≠ x15.2 →
          x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧
          x13.1 x14.1 ^ 2 + x13.1 x14.2 ^ 2 ≠ x13.2 x15.1 ^ 2 + x13.2 x15.2 ^ 2) ∧
        (Finset.image x13.1 Finset.univ ∪ Finset.image x13.2 Finset.univ).card = 8 ∧
        (2 : ℤ) < |∑ x14 : Fin 4, (x13.1 x14 : ℤ) - ∑ x14 : Fin 4, (x13.2 x14 : ℤ)| ∧
        (∀ x14 x15 : Fin 4, ∑ x16 : Fin 4, (x13.1 x16 : ℤ) - (x13.1 x14 : ℤ) ≠
          ∑ x16 : Fin 4, (x13.2 x16 : ℤ) - (x13.2 x15 : ℤ)) ∧
        (∀ x14 x15 x16 : Fin 4, ∑ x17 : Fin 4, (x13.1 x17 : ℤ) - (x13.1 x14 : ℤ) ≠
          (2 : ℤ) * (x13.2 x15 : ℤ) + (x13.2 x16 : ℤ)) ∧
        (∀ x14 x15 x16 : Fin 4, ∑ x17 : Fin 4, (x13.2 x17 : ℤ) - (x13.2 x14 : ℤ) ≠
          (2 : ℤ) * (x13.1 x15 : ℤ) + (x13.1 x16 : ℤ))}.card ≤
      S1.card + S2.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
  have hcard_real :
      (↑{x13 ∈ T.product T |
        w x13.1 = w x13.2 ∧
        (∀ x14 : Fin 4 × Fin 4, x13.1 x14.1 ≠ x13.2 x14.2) ∧
        (∀ x14 x15 : Fin 4 × Fin 4, x14.1 ≠ x14.2 → x15.1 ≠ x15.2 →
          x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧
          x13.1 x14.1 ^ 2 + x13.1 x14.2 ^ 2 ≠ x13.2 x15.1 ^ 2 + x13.2 x15.2 ^ 2) ∧
        (Finset.image x13.1 Finset.univ ∪ Finset.image x13.2 Finset.univ).card = 8 ∧
        (2 : ℤ) < |∑ x14 : Fin 4, (x13.1 x14 : ℤ) - ∑ x14 : Fin 4, (x13.2 x14 : ℤ)| ∧
        (∀ x14 x15 : Fin 4, ∑ x16 : Fin 4, (x13.1 x16 : ℤ) - (x13.1 x14 : ℤ) ≠
          ∑ x16 : Fin 4, (x13.2 x16 : ℤ) - (x13.2 x15 : ℤ)) ∧
        (∀ x14 x15 x16 : Fin 4, ∑ x17 : Fin 4, (x13.1 x17 : ℤ) - (x13.1 x14 : ℤ) ≠
          (2 : ℤ) * (x13.2 x15 : ℤ) + (x13.2 x16 : ℤ)) ∧
        (∀ x14 x15 x16 : Fin 4, ∑ x17 : Fin 4, (x13.2 x17 : ℤ) - (x13.2 x14 : ℤ) ≠
          (2 : ℤ) * (x13.1 x15 : ℤ) + (x13.1 x16 : ℤ))}.card : ℝ) ≤
      (S1.card : ℝ) + (S2.card : ℝ) := by
    simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ).mpr hcard_nat)
  have h1_real : (S1.card : ℝ) ≤ (1728 : ℝ) * (A.card : ℝ) ^ (5 : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr h1_nat)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show 1 ≤ M by omega)
  have hMpow : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
  have h1_scaled : (S1.card : ℝ) ≤ (1728 : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ (5 : ℕ) := by
    calc (S1.card : ℝ) ≤ (1728 : ℝ) * (A.card : ℝ) ^ (5 : ℕ) := h1_real
      _ = (1728 : ℝ) * (1 : ℝ) * (A.card : ℝ) ^ (5 : ℕ) := by ring
      _ ≤ (1728 : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ (5 : ℕ) := by
        gcongr
  have h2_real' : (S2.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ (5 : ℕ) := h2_real
  have hsum : (S1.card : ℝ) + (S2.card : ℝ) ≤ ((1728 : ℝ) + C) * (M : ℝ) ^ ε * (A.card : ℝ) ^ (5 : ℕ) := by
    calc (S1.card : ℝ) + (S2.card : ℝ)
        ≤ (1728 : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ (5 : ℕ) +
            C * (M : ℝ) ^ ε * (A.card : ℝ) ^ (5 : ℕ) := add_le_add h1_scaled h2_real'
      _ = ((1728 : ℝ) + C) * (M : ℝ) ^ ε * (A.card : ℝ) ^ (5 : ℕ) := by ring
  exact hcard_real.trans hsum
