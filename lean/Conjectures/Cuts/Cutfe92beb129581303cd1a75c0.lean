import Mathlib

-- child 1 zh: 网格点集行列超额删点引理：任意位于 [0, n) x [0, n) 内的有限点集 S 都存在子集 T，使每行每列至多含 2 个点，且删去的点数不超过各列与各行超出 2 的超额量之和。
-- child 1 en: Grid row and column excess deletion lemma: any finite point set S in [0, n) x [0, n) contains a subset T with at most 2 points in every column and every row, losing at most the sum of column and row excesses over 2.
-- child 2 zh: 无行列硬上限约束的松弛网格点集构造：存在常数 d > 0，使对任意 B 存在边长 n > B 与网格点集 S，其点数减去各列超额量、各行超额量与严格斜向共线三元组数之和至少为 (3/2 + d) n。
-- child 2 en: Relaxed grid set construction without hard row or column caps: there exists d > 0 such that for every B there are n > B and a grid set S in [0, n) x [0, n) whose size minus column excess, row excess, and strictly oblique collinear triples is at least (3/2 + d) n.
theorem Conjectures.Cuts.Cutfe92beb129581303cd1a75c0
    (h1 :
      ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
        (∀ p ∈ S, p.1 < n ∧ p.2 < n) →
          ∃ T : Finset (ℕ × ℕ),
            T ⊆ S ∧
            (∀ x : ℕ, {p ∈ T | p.1 = x}.card ≤ 2) ∧
            (∀ y : ℕ, {p ∈ T | p.2 = y}.card ≤ 2) ∧
            S.card ≤ T.card +
              (∑ x ∈ Finset.range n, ({p ∈ S | p.1 = x}.card - 2)) +
              (∑ y ∈ Finset.range n, ({p ∈ S | p.2 = y}.card - 2)))
    (h2 :
      ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ),
        (∀ p ∈ S, p.1 < n ∧ p.2 < n) ∧
        ((3 / 2 : ℝ) + d) * (↑n : ℝ) +
          (↑(∑ x ∈ Finset.range n, ({p ∈ S | p.1 = x}.card - 2)) : ℝ) +
          (↑(∑ y ∈ Finset.range n, ({p ∈ S | p.2 = y}.card - 2)) : ℝ) +
          (↑{t ∈ (S ×ˢ S) ×ˢ S |
            t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
            ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) * ((↑t.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) =
            ((↑t.1.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) * ((↑t.2.1 : ℤ) - (↑t.1.1.1 : ℤ))}.card : ℝ) ≤
          (↑S.card : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ (∀ (x5 : ℕ), {x6 ∈ x4 | x6.1 = x5}.card ≤ (2 : ℕ)) ∧ (∀ (x5 : ℕ), {x6 ∈ x4 | x6.2 = x5}.card ≤ (2 : ℕ)) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)) := by
  rcases h2 with ⟨d, hd, h2'⟩
  refine ⟨d, hd, fun B => ?_⟩
  rcases h2' B with ⟨n, hBn, S, hS_mem, hS_ineq⟩
  rcases h1 n S hS_mem with ⟨T, hTS, hT_col, hT_row, hcard⟩
  refine ⟨n, hBn, T, fun p hp => hS_mem p (hTS hp), hT_col, hT_row, ?_⟩
  have hprod : (T ×ˢ T) ×ˢ T ⊆ (S ×ˢ S) ×ˢ S :=
    Finset.product_subset_product (Finset.product_subset_product hTS hTS) hTS
  have htri_nat :
      {x5 ∈ (T ×ˢ T) ×ˢ T |
        x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧
        ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) =
        ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card ≤
      {x5 ∈ (S ×ˢ S) ×ˢ S |
        x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧
        ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) =
        ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hprod)
  have htri_real :
      (↑{x5 ∈ (T ×ˢ T) ×ˢ T |
        x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧
        ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) =
        ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤
      (↑{x5 ∈ (S ×ˢ S) ×ˢ S |
        x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧
        ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) =
        ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) :=
    Nat.cast_le.mpr htri_nat
  have hcard_real :
      (↑S.card : ℝ) ≤
      (↑T.card : ℝ) +
        (↑(∑ x ∈ Finset.range n, ({p ∈ S | p.1 = x}.card - 2)) : ℝ) +
        (↑(∑ y ∈ Finset.range n, ({p ∈ S | p.2 = y}.card - 2)) : ℝ) := by
    exact_mod_cast hcard
  linarith
