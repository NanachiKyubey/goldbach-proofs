import Mathlib

-- child 1 zh: 同一构造结论，限定素数 x1 ≡ 3 (mod 4)（x²+y²=1 型椭圆构造族）。
-- child 1 en: The identical construction conclusion restricted to primes x1 congruent to 3 modulo 4.
-- child 2 zh: 同一构造结论，限定素数 x1 ≡ 1 (mod 4)（非二次剩余 d 的植圆构造族）。
-- child 2 en: The identical construction conclusion restricted to primes x1 congruent to 1 modulo 4.

theorem Conjectures.Cuts.Cutf16a70ab4fcf89dda9ee2983 (h₁ : ∀ (x1 : ℕ), (3 : ℕ) < x1 → Nat.Prime x1 → x1 % 4 = 3 → ∃ (x4 : Finset (ℕ × ℕ)), ((∀ x5 ∈ x4, x5.1 < x1 ∧ x5.2 < x1) ∧ ∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ (3 : ℕ) * x1 < (2 : ℕ) * x4.card) (h₂ : ∀ (x1 : ℕ), (3 : ℕ) < x1 → Nat.Prime x1 → x1 % 4 = 1 → ∃ (x4 : Finset (ℕ × ℕ)), ((∀ x5 ∈ x4, x5.1 < x1 ∧ x5.2 < x1) ∧ ∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ (3 : ℕ) * x1 < (2 : ℕ) * x4.card) : (∀ (x1 : ℕ), (3 : ℕ) < x1 → Nat.Prime x1 → ∃ (x4 : Finset (ℕ × ℕ)), ((∀ x5 ∈ x4, x5.1 < x1 ∧ x5.2 < x1) ∧ ∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ (3 : ℕ) * x1 < (2 : ℕ) * x4.card) := by
  intro x1 hx3 hp
  rcases hp.eq_two_or_odd with rfl | hodd
  · exfalso; omega
  · by_cases hlt : x1 % 4 < 2
    · have h4 : x1 % 4 = 1 := by omega
      exact h₂ x1 hx3 hp h4
    · have h4 : x1 % 4 = 3 := by omega
      exact h₁ x1 hx3 hp h4
