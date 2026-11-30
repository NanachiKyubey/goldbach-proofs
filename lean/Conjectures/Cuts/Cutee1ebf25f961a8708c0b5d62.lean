import Mathlib

-- child 1 zh: 强化 parity 预算：把左侧系数从 2 提高到 3，仍保留同一中央五次粗糙候选集。
-- child 1 en: Strengthened parity budget: raise the left coefficient from 2 to 3 on the same central fifth-rough candidate set.
-- child 2 zh: 一般算术事实：任意非负实数 A 都满足 2A 不超过 3A。
-- child 2 en: General arithmetic fact: every nonnegative real A satisfies 2A at most 3A.

theorem Conjectures.Cuts.Cutee1ebf25f961a8708c0b5d62
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 →
      (3 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card
        ≤ (5 : ℝ) * ∑ x5 ∈ Finset.range x2 with Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ), ↑(ArithmeticFunction.liouville (x2 - x5))
        + (10 : ℝ) * ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | Nat.Prime (x2 - x5)}.card)
    (h₂ : ∀ (A : ℝ), 0 ≤ A → (2 : ℝ) * A ≤ (3 : ℝ) * A) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (2 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card ≤ (5 : ℝ) * ∑ x5 ∈ Finset.range x2 with Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ), ↑(ArithmeticFunction.liouville (x2 - x5)) + (10 : ℝ) * ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | Nat.Prime (x2 - x5)}.card) := by
  obtain ⟨x1, h₁⟩ := h₁
  refine ⟨x1, ?_⟩
  intro x2 hx2 hEven
  have hA : (0 : ℝ) ≤ ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card := by
    positivity
  exact le_trans (h₂ _ hA) (h₁ x2 hx2 hEven)
