import Mathlib

/-!
Bridge for L-goldbach-cut-6291bd64563e89d9798a8943.

The frozen statement asks for the ordered form of the six-power Linnik representation.  The bridge
asks for the unordered representation as one input and the ordering step as a second, and composes
them.
-/

-- child 1 zh: 无序号版本：每个充分大的偶数都是两素数加六个二的正整数次幂。
-- child 1 en: Unordered form: every large even number is a sum of two primes and six powers of two.

-- child 2 zh: 排序步：任何这样的表示都可以整理成 p ≤ q 的形状。
-- child 2 en: Ordering step: any such representation can be rearranged so that p ≤ q.

theorem Conjectures.Cuts.Cutf439074aa1ce8df5a8f3792e
    (h₁ : ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → Even n → ∃ (p q : ℕ) (av : Fin (6 : ℕ) → ℕ), Nat.Prime p ∧ Nat.Prime q ∧ n = p + q + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (av x8 + (1 : ℕ)))
    (h₂ : ∀ (n : ℕ), (∃ (p q : ℕ) (av : Fin (6 : ℕ) → ℕ), Nat.Prime p ∧ Nat.Prime q ∧ n = p + q + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (av x8 + (1 : ℕ))) → (∃ (x5 x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 ≤ x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), n = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 ≤ x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) := by
  obtain ⟨N, hN⟩ := h₁
  exact ⟨N, fun n hn he => h₂ n (hN n hn he)⟩
