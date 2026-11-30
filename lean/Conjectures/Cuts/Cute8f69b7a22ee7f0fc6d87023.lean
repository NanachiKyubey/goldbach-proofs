import Mathlib

-- child 1 zh: 若 GRH 前提成立，则所有满足 (2^13 - 2)·2^61 + 4·10^18 < N ≤ 10^40 的偶数 N（尾部参数 L 至少 140）都是两素数加 12 个正二幂之和。
-- child 1 en: Under the GRH hypothesis, every even N with (2^13 - 2)*2^61 + 4*10^18 < N <= 10^40 and tail parameter L at least 140 is a sum of two primes and twelve positive powers of two.
-- child 2 zh: 在同一 GRH 前提下，所有满足 N > 10^40 的偶数 N（尾部参数 L 至少 140）也有同样的表示。
-- child 2 en: Under the same GRH hypothesis, the same representation holds for every even N above 10^40 whose tail parameter L is at least 140.
-- The threshold 10^40 lies above the lower bound of the range and splits the range into two halves, so the parent follows by a single case split on N <= 10^40.

theorem Conjectures.Cuts.Cute8f69b7a22ee7f0fc6d87023
    (h₁ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (40 : ℕ) → Even x2 → (140 : ℕ) ≤ Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    (h₂ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → (10 : ℕ) ^ (40 : ℕ) < x2 → Even x2 → (140 : ℕ) ≤ Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → (140 : ℕ) ≤ Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  intro hGRH x2 hB hev hlog
  by_cases hT : x2 ≤ (10 : ℕ) ^ (40 : ℕ)
  · exact h₁ hGRH x2 hB hT hev hlog
  · exact h₂ hGRH x2 hB (Nat.lt_of_not_le hT) hev hlog
