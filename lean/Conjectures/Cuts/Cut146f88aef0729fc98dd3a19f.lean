import Mathlib

-- child 1 zh: 有限初段 x ≤ 10^6 上的偶数 x ≥ 14 都能写成 p + 10 + q（p,q 素数）。
-- child 1 en: On the finite range x <= 10^6 every even x >= 14 is p + 10 + q with p, q prime.
-- child 2 zh: 渐近段 x ≥ 10^6 上同一表示成立。
-- child 2 en: The same representation holds asymptotically for x >= 10^6.
theorem Conjectures.Cuts.Cut146f88aef0729fc98dd3a19f
    (h₁ : ∀ (x1 : ℕ), Even x1 → (14 : ℕ) ≤ x1 → x1 ≤ (1000000 : ℕ) → ∃ x4 ≤ x1, Nat.Prime x4 ∧ Nat.Prime (x1 - (10 : ℕ) - x4))
    (h₂ : ∀ (x1 : ℕ), Even x1 → (14 : ℕ) ≤ x1 → (1000000 : ℕ) ≤ x1 → ∃ x4 ≤ x1, Nat.Prime x4 ∧ Nat.Prime (x1 - (10 : ℕ) - x4))
    : (∀ (x1 : ℕ), Even x1 → (14 : ℕ) ≤ x1 → ∃ x4 ≤ x1, Nat.Prime x4 ∧ Nat.Prime (x1 - (10 : ℕ) - x4)) := by
  intro x heven h14
  by_cases hcut : x ≤ 1000000
  · exact h₁ x heven h14 hcut
  · exact h₂ x heven h14 (by omega)
