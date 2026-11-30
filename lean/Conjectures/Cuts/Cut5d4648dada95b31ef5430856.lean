import Mathlib

-- Exact geometric collinear-triple decomposition for L-no-three-in-line-cut-5e4f6c60e931cd24684d1205
-- (route parent: L-no-three-in-line-density-gain).
-- Separates the lexicographically ordered collinear triple count E(T) into:
-- (1) exact column-choose-3 + row-choose-3 + strictly oblique triple identity,
-- (2) exact ascending vs descending monotone split of strictly oblique triples,
-- (3) the oversampled grid construction stated directly in terms of those four counts.
-- child 1 zh: 轴向与斜向共线精确分解：对任意 q×q 网格点集 T，字典序共线三元组总数等于各列点数的三组合数之和、各行点数的三组合数之和与严格斜向共线三元组数三者之和。
-- child 1 en: Exact axis-aligned vs oblique collinear decomposition: for any grid subset T of [0, q)^2, the lexicographically ordered collinear triple count equals the sum of choose(col(x), 3) over columns, choose(row(y), 3) over rows, and the count of strictly oblique collinear triples.
-- child 2 zh: 严格斜向共线的单调性分解：对任意有限格点集 T，严格斜向共线三元组总数等于严格递增斜向共线三元组数与严格递减斜向共线三元组数之和。
-- child 2 en: Monotone decomposition of strictly oblique collinear triples: for any finite grid set T, the count of strictly oblique collinear triples equals the sum of strictly ascending and strictly descending collinear triples.
-- child 3 zh: 分解形式的过采样网格构造：存在 d > 0 与 M，使对每个充分大的模四余一素数 q ≥ M，存在网格点集 T ⊆ [0, q)²，满足点数下界以及以列三组合、行三组合、递增斜向与递减斜向共线总数表示的过采样立方不等式。
-- child 3 en: Decomposed oversampled grid construction: there exist d > 0 and M such that every prime q >= M congruent to 1 mod 4 admits a grid subset T in [0, q)^2 satisfying the size lower bound and the cubic oversampling inequality written with column/row choose-3 sums and ascending/descending oblique triple counts.

theorem Conjectures.Cuts.Cut5d4648dada95b31ef5430856
    (hDecompAxis :
      ∀ (q : ℕ) (T : Finset (ℕ × ℕ)),
        (∀ p ∈ T, p.1 < q ∧ p.2 < q) →
        {t ∈ (T ×ˢ T) ×ˢ T |
          (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
          (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card =
        (∑ x ∈ Finset.range q, Nat.choose {p ∈ T | p.1 = x}.card 3) +
        (∑ y ∈ Finset.range q, Nat.choose {p ∈ T | p.2 = y}.card 3) +
        {t ∈ (T ×ˢ T) ×ˢ T |
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card)
    (hDecompOblique :
      ∀ (T : Finset (ℕ × ℕ)),
        {t ∈ (T ×ˢ T) ×ˢ T |
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card =
        {t ∈ (T ×ˢ T) ×ˢ T |
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
          t.1.1.2 < t.1.2.2 ∧ t.1.2.2 < t.2.2 ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card +
        {t ∈ (T ×ˢ T) ×ˢ T |
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
          t.2.2 < t.1.2.2 ∧ t.1.2.2 < t.1.1.2 ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card)
    (hConstruct :
      ∃ d : ℝ, 0 < d ∧ ∃ M : ℕ, ∀ q : ℕ, M ≤ q → Nat.Prime q →
        (∃ k : ℕ, q = 4 * k + 1) →
        ∃ T : Finset (ℕ × ℕ),
          (∀ p ∈ T, p.1 < q ∧ p.2 < q) ∧
          (3 : ℝ) * (((3 / 2 : ℝ) + d) * (q : ℝ)) ≤ (2 : ℝ) * (T.card : ℝ) ∧
          (27 : ℝ) *
            (((∑ x ∈ Finset.range q, Nat.choose {p ∈ T | p.1 = x}.card 3) +
              (∑ y ∈ Finset.range q, Nat.choose {p ∈ T | p.2 = y}.card 3) +
              {t ∈ (T ×ˢ T) ×ˢ T |
                t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
                t.1.1.2 < t.1.2.2 ∧ t.1.2.2 < t.2.2 ∧
                ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
                ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card +
              {t ∈ (T ×ˢ T) ×ˢ T |
                t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
                t.2.2 < t.1.2.2 ∧ t.1.2.2 < t.1.1.2 ∧
                ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
                ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card : ℕ) : ℝ) *
            (((3 / 2 : ℝ) + d) * (q : ℝ)) ^ (2 : ℕ) ≤
          (4 : ℝ) * (T.card : ℝ) ^ (3 : ℕ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ (3 : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ≤ (2 : ℝ) * (↑x7.card : ℝ) ∧ (27 : ℝ) * (↑{x8 ∈ (x7 ×ˢ x7) ×ˢ x7 | (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧ (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧ ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) = ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ^ (2 : ℕ) ≤ (4 : ℝ) * (↑x7.card : ℝ) ^ (3 : ℕ)) := by
  rcases hConstruct with ⟨d, hd, M, hM⟩
  refine ⟨d, hd, M, fun q hq hp hmod => ?_⟩
  rcases hM q hq hp hmod with ⟨T, hT, hSize, hCube⟩
  refine ⟨T, hT, hSize, ?_⟩
  have h1 := hDecompAxis q T hT
  have h2 := hDecompOblique T
  have hE :
      {x8 ∈ (T ×ˢ T) ×ˢ T |
        (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧
        (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧
        ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) =
        ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card =
      (∑ x ∈ Finset.range q, Nat.choose {p ∈ T | p.1 = x}.card 3) +
      (∑ y ∈ Finset.range q, Nat.choose {p ∈ T | p.2 = y}.card 3) +
      {t ∈ (T ×ˢ T) ×ˢ T |
        t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
        t.1.1.2 < t.1.2.2 ∧ t.1.2.2 < t.2.2 ∧
        ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
        ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card +
      {t ∈ (T ×ˢ T) ×ˢ T |
        t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
        t.2.2 < t.1.2.2 ∧ t.1.2.2 < t.1.1.2 ∧
        ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
        ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card := by
    rw [h1, h2]
    omega
  rw [hE]
  exact hCube
