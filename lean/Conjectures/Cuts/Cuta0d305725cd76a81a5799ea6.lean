import Mathlib

-- child 1 zh: 低区 28 ≤ N ≤ 4·10¹⁸：在 GRH 与 4·10¹⁸ 以内二元哥德巴赫假设下结论成立。
-- child 1 en: Low range: under GRH and binary Goldbach up to 4e18, the conclusion holds for 28 ≤ N ≤ 4e18.
-- child 2 zh: 高区 N > 4·10¹⁸：在同样两个假设下结论对所有更大的偶数成立。
-- child 2 en: High range: under the same two hypotheses the conclusion holds for every even N > 4e18.

theorem Conjectures.Cuts.Cuta0d305725cd76a81a5799ea6
    (h₁ : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → N ≤ 4 * 10 ^ 18 → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))))
    (h₂ : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 4 * 10 ^ 18 < N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)))) :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) := by
  intro hG hB N hN hEven
  by_cases hle : N ≤ 4 * 10 ^ 18
  · exact h₁ hG hB N hN hle hEven
  · exact h₂ hG hB N (by omega) hEven
