import Mathlib

-- 拆题依据：本叶题对指数 x1 的依赖分成两个制度。x1 ≤ 1/2 时六幂总和被压到 N^x1，须用圆法/差分估计；
-- x1 > 1/2 时同一约束明显放宽，可用筛法计数直接给出正解数。两段合起来覆盖 x1 > 0 的全部取值。
-- The leaf splits on the exponent x1: the tight regime x1 ≤ 1/2 needs the circle method with differencing,
-- the loose regime x1 > 1/2 is reachable by sieve counting. Together they cover all x1 > 0.

-- child 1 zh: 紧约束制度 x1 ≤ 1/2：六幂总偏移被压到 N^x1 以内，用圆法与差分估计给出正解数。
-- child 1 en: Tight regime x1 ≤ 1/2: the six-power shift is squeezed below N^x1; use the circle method with differencing.
-- child 2 zh: 松约束制度 x1 > 1/2：同一约束放宽，用筛法计数即可给出正解数。
-- child 2 en: Loose regime x1 > 1/2: the same constraint is mild; sieve counting suffices.

theorem Conjectures.Cuts.Cutd7fed5c6ea2fd296afe6e6a3
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ 1 / 2 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (0 : ℕ) < {x7 ∈ (Finset.range (x4 + (1 : ℕ))).product (Fintype.piFinset fun (x7 : Fin (6 : ℕ)) => Finset.range (x4 + (1 : ℕ))) | Nat.Prime x7.1 ∧ Nat.Prime (x4 - (x7.1 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ)))) ∧ (↑(∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1}.card)
    (h₂ : ∀ (x1 : ℝ), (1 / 2 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (0 : ℕ) < {x7 ∈ (Finset.range (x4 + (1 : ℕ))).product (Fintype.piFinset fun (x7 : Fin (6 : ℕ)) => Finset.range (x4 + (1 : ℕ))) | Nat.Prime x7.1 ∧ Nat.Prime (x4 - (x7.1 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ)))) ∧ (↑(∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1}.card) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (0 : ℕ) < {x7 ∈ (Finset.range (x4 + (1 : ℕ))).product (Fintype.piFinset fun (x7 : Fin (6 : ℕ)) => Finset.range (x4 + (1 : ℕ))) | Nat.Prime x7.1 ∧ Nat.Prime (x4 - (x7.1 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ)))) ∧ (↑(∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1}.card) := by
  intro x1 hx
  by_cases h : x1 ≤ 1 / 2
  · exact h₁ x1 hx h
  · exact h₂ x1 (lt_of_not_ge h)
