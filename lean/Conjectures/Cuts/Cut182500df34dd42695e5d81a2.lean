import Mathlib

-- child 1 zh: 密度松弛：若密度三之二加 e 的点数下界成立且 d 不超过 e，则密度三之二加 d 的下界也成立。
-- child 1 en: Density relaxation: if a counting bound at three halves plus e holds and d is at most e, then the bound at three halves plus d holds.
-- child 2 zh: 构造前提：存在正余量 d' 不超过一与起点 N，使每个不小于 N 的模四余一素数都有网格点集，其点数减去字典序共线三元组数后至少为三之二加 d' 之半乘边长。
-- child 2 en: Construction premise: there are a positive margin d' at most one and a start N such that every large prime congruent to one mod four has a grid set whose size minus its lexicographic collinear triples is at least three halves plus half of d' times the side.
theorem Conjectures.Cuts.Cut182500df34dd42695e5d81a2
    (h₁ : ∀ (d e : ℝ) (q : ℕ) (c y : ℝ), d ≤ e →
      ((3 : ℝ) / 2 + e) * (q : ℝ) + c ≤ y →
      ((3 : ℝ) / 2 + d) * (q : ℝ) + c ≤ y)
    (h₂ : ∃ d' : ℝ, 0 < d' ∧ d' ≤ (1 : ℝ) ∧ ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      Nat.Prime q → (∃ k : ℕ, q = (4 : ℕ) * k + 1) →
      ∃ T : Finset (ℕ × ℕ), (∀ p ∈ T, p.1 < q ∧ p.2 < q) ∧
      ((3 : ℝ) / 2 + d' / 2) * (q : ℝ) +
        (↑{x8 ∈ T ×ˢ T ×ˢ T | (x8.1.1 < x8.2.1.1 ∨ x8.1.1 = x8.2.1.1 ∧ x8.1.2 < x8.2.1.2) ∧ (x8.2.1.1 < x8.2.2.1 ∨ x8.2.1.1 = x8.2.2.1 ∧ x8.2.1.2 < x8.2.2.2) ∧ ((↑x8.2.1.1 : ℤ) - (↑x8.1.1 : ℤ)) * ((↑x8.2.2.2 : ℤ) - (↑x8.1.2 : ℤ)) = ((↑x8.2.1.2 : ℤ) - (↑x8.1.2 : ℤ)) * ((↑x8.2.2.1 : ℤ) - (↑x8.1.1 : ℤ))}.card : ℝ) ≤ (T.card : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x8 ∈ x7 ×ˢ x7 ×ˢ x7 | (x8.1.1 < x8.2.1.1 ∨ x8.1.1 = x8.2.1.1 ∧ x8.1.2 < x8.2.1.2) ∧ (x8.2.1.1 < x8.2.2.1 ∨ x8.2.1.1 = x8.2.2.1 ∧ x8.2.1.2 < x8.2.2.2) ∧ ((↑x8.2.1.1 : ℤ) - (↑x8.1.1 : ℤ)) * ((↑x8.2.2.2 : ℤ) - (↑x8.1.2 : ℤ)) = ((↑x8.2.1.2 : ℤ) - (↑x8.1.2 : ℤ)) * ((↑x8.2.2.1 : ℤ) - (↑x8.1.1 : ℤ))}.card : ℝ) ≤ (↑x7.card : ℝ)) := by
  obtain ⟨d', hd', hd'le, N, w⟩ := h₂
  refine ⟨d' / 4, by linarith, N, ?_⟩
  intro q hq hp hmod
  obtain ⟨T, hbox, hineq⟩ := w q hq hp hmod
  refine ⟨T, hbox, ?_⟩
  exact h₁ (d' / 4) (d' / 2) q _ _ (by linarith) hineq
