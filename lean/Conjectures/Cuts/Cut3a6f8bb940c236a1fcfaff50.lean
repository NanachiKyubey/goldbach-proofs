import Mathlib

-- child 1 zh: 密度松弛：若以系数 b 的点数下界成立且 a 不超过 b，则以更小系数 a 的下界也成立。
-- child 1 en: Density relaxation: if a counting bound with coefficient b holds and a is at most b, then the bound with the smaller coefficient a holds.
-- child 2 zh: 构造前提：存在正余量 e，使每个素数边长都有网格点集，其点数减去字典序共线三元组数后至少为二加 e 乘边长。
-- child 2 en: Construction premise: there is a positive margin e such that every prime side length has a grid set whose size minus its lexicographic collinear triples is at least two plus e times the side.
theorem Conjectures.Cuts.Cut3a6f8bb940c236a1fcfaff50
    (h₁ : ∀ (a b : ℝ) (p : ℕ) (c y : ℝ), a ≤ b →
      b * (p : ℝ) + c ≤ y → a * (p : ℝ) + c ≤ y)
    (h₂ : ∃ e : ℝ, 0 < e ∧ ∀ p : ℕ, Nat.Prime p →
      ∃ T : Finset (ℕ × ℕ), (∀ q ∈ T, q.1 < p ∧ q.2 < p) ∧
      ((2 : ℝ) + e) * (p : ℝ) +
        (↑{q ∈ (T ×ˢ T) ×ˢ T | (q.1.1.1 < q.1.2.1 ∨ q.1.1.1 = q.1.2.1 ∧ q.1.1.2 < q.1.2.2) ∧ (q.1.2.1 < q.2.1 ∨ q.1.2.1 = q.2.1 ∧ q.1.2.2 < q.2.2) ∧ ((↑q.1.2.1 : ℤ) - (↑q.1.1.1 : ℤ)) * ((↑q.2.2 : ℤ) - (↑q.1.1.2 : ℤ)) = ((↑q.1.2.2 : ℤ) - (↑q.1.1.2 : ℤ)) * ((↑q.2.1 : ℤ) - (↑q.1.1.1 : ℤ))}.card : ℝ) ≤ (T.card : ℝ)) :
    (∀ (x1 : ℕ), Nat.Prime x1 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * (↑x1 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)) := by
  obtain ⟨e, he, w⟩ := h₂
  intro p hp
  obtain ⟨T, hbox, hineq⟩ := w p hp
  refine ⟨T, hbox, ?_⟩
  exact h₁ (2 : ℝ) ((2 : ℝ) + e) p _ _ (by linarith) hineq
