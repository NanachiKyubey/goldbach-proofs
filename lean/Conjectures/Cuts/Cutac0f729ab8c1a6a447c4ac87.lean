import Mathlib

-- child 1 zh: 三次情形：对次数恰为 3 的整系数多项式 P 与任意 ε>0，存在常数 C>0，使得对所有 N≥3 及 A⊆[1,N]，三元组等和、非置换且下标和不等的碰撞数不超过 C·N^ε·|A|^4。
-- child 1 en: Cubic case: for every integer polynomial P of degree exactly 3 and every ε>0 there is C>0 such that for all N≥3 and A⊆[1,N], the number of equal-sum, non-permutation triple collisions with unequal index sums is at most C·N^ε·|A|^4.
-- child 2 zh: 高次情形：对次数至少为 4 的整系数多项式 P 与任意 ε>0，存在常数 C>0，使得对所有 N≥3 及 A⊆[1,N]，同一碰撞数不超过 C·N^ε·|A|^3。
-- child 2 en: Higher-degree case: for every integer polynomial P of degree at least 4 and every ε>0 there is C>0 such that for all N≥3 and A⊆[1,N], the same collision count is at most C·N^ε·|A|^3.

-- 拆分思路：父命题右端的指数按 natDegree 是否等于 3 分成 4 与 3 两种情形，
-- 两个前提分别对应三次与四次及以上，彼此独立。三次情形可走配对和纤维加除数界的路线
-- （固定四个坐标后剩余两项之和的纤维为 N^ε 量级），高次情形是真正的阻塞点。

theorem Conjectures.Cuts.Cutac0f729ab8c1a6a447c4ac87
    (h₁ : ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧ ∀ (N : ℕ), 3 ≤ N → ∀ A ⊆ Finset.Icc (1 : ℕ) N,
        (({x ∈ (Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A) |
            (∑ i : Fin 3, Polynomial.eval ((x.1 i : ℕ) : ℤ) P) = (∑ i : Fin 3, Polynomial.eval ((x.2 i : ℕ) : ℤ) P) ∧
            (∀ σ : Equiv.Perm (Fin 3), x.2 ≠ x.1 ∘ ⇑σ) ∧
            ∑ i : Fin 3, x.1 i ≠ ∑ i : Fin 3, x.2 i}.card : ℕ) : ℝ) ≤
          C * (N : ℝ) ^ ε * (A.card : ℝ) ^ (4 : ℕ))
    (h₂ : ∀ (P : Polynomial ℤ), 4 ≤ P.natDegree → ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧ ∀ (N : ℕ), 3 ≤ N → ∀ A ⊆ Finset.Icc (1 : ℕ) N,
        (({x ∈ (Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A) |
            (∑ i : Fin 3, Polynomial.eval ((x.1 i : ℕ) : ℤ) P) = (∑ i : Fin 3, Polynomial.eval ((x.2 i : ℕ) : ℤ) P) ∧
            (∀ σ : Equiv.Perm (Fin 3), x.2 ≠ x.1 ∘ ⇑σ) ∧
            ∑ i : Fin 3, x.1 i ≠ ∑ i : Fin 3, x.2 i}.card : ℕ) : ℝ) ≤
          C * (N : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 (2 : ℕ) + (1 : ℕ) ≤ x6 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ (∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14) ∧ ∑ x14 : Fin (3 : ℕ), x13.1 x14 ≠ ∑ x14 : Fin (3 : ℕ), x13.2 x14}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
  intro P hdeg ε hε
  by_cases h3 : P.natDegree = 3
  · -- 三次情形：直接套用前提 h₁，并把指数中的条件分支化简为 4
    obtain ⟨C, hC, hb⟩ := h₁ P h3 ε hε
    refine ⟨C, hC, ?_⟩
    intro N _ hN A hA
    simp only [h3, ite_true]
    exact hb N (by omega) A hA
  · -- 高次情形：次数至少为 4，套用前提 h₂，指数分支化简为 3
    have h4 : 4 ≤ P.natDegree := by omega
    obtain ⟨C, hC, hb⟩ := h₂ P h4 ε hε
    refine ⟨C, hC, ?_⟩
    intro N _ hN A hA
    simp only [h3, ite_false]
    exact hb N (by omega) A hA
