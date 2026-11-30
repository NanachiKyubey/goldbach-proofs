import Mathlib

-- child 1 zh: 当 3 整除 x 时，对充分大的 x，2·x^6 是两个素数之和（此时 3 整除目标，奇异级数含额外的 3 进因子）。
-- child 1 en: For x divisible by 3 and large, 2*x^6 is a sum of two primes; here 3 divides the target and the singular series gains the local factor at 3.
-- child 2 zh: 当 3 不整除 x 时，对充分大的 x，2·x^6 是两个素数之和（此时目标模 3 余 2，无 3 进增益）。
-- child 2 en: For x not divisible by 3 and large, 2*x^6 is a sum of two primes; here the target is 2 mod 3 and there is no local gain at 3.

theorem Conjectures.Cuts.Cut7b23d8eec81b54344586961a
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (3 : ℕ) ∣ x2 → ∃ (x5 : ℕ) (x6 : ℕ),
      Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ¬(3 : ℕ) ∣ x2 → ∃ (x5 : ℕ) (x6 : ℕ),
      Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ∃ (x4 : ℕ) (x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x4 + x5 = (2 : ℕ) * x2 ^ (6 : ℕ)) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨max a b, fun x hx => ?_⟩
  by_cases h3 : (3 : ℕ) ∣ x
  · exact ha x (le_trans (le_max_left a b) hx) h3
  · exact hb x (le_trans (le_max_right a b) hx) h3
