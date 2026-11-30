import Mathlib

-- child 1 zh: 同一结论，限定素数 q ≡ 1 (mod 8)。
-- child 1 en: The identical conclusion restricted to primes q congruent to 1 modulo 8.
-- child 2 zh: 同一结论，限定素数 q ≡ 5 (mod 8)。
-- child 2 en: The identical conclusion restricted to primes q congruent to 5 modulo 8.

theorem Conjectures.Cuts.Cut37cf66a1dfaeeff32ecca151 (h₁ : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → x3 % 8 = 1 → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x8 ∈ x7 ×ˢ x7 ×ˢ x7 | (x8.1.1 < x8.2.1.1 ∨ x8.1.1 = x8.2.1.1 ∧ x8.1.2 < x8.2.1.2) ∧ (x8.2.1.1 < x8.2.2.1 ∨ x8.2.1.1 = x8.2.2.1 ∧ x8.2.1.2 < x8.2.2.2) ∧ ((↑x8.2.1.1 : ℤ) - (↑x8.1.1 : ℤ)) * ((↑x8.2.2.2 : ℤ) - (↑x8.1.2 : ℤ)) = ((↑x8.2.1.2 : ℤ) - (↑x8.1.2 : ℤ)) * ((↑x8.2.2.1 : ℤ) - (↑x8.1.1 : ℤ))}.card : ℝ) ≤ (↑x7.card : ℝ))) (h₂ : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → x3 % 8 = 5 → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x8 ∈ x7 ×ˢ x7 ×ˢ x7 | (x8.1.1 < x8.2.1.1 ∨ x8.1.1 = x8.2.1.1 ∧ x8.1.2 < x8.2.1.2) ∧ (x8.2.1.1 < x8.2.2.1 ∨ x8.2.1.1 = x8.2.2.1 ∧ x8.2.1.2 < x8.2.2.2) ∧ ((↑x8.2.1.1 : ℤ) - (↑x8.1.1 : ℤ)) * ((↑x8.2.2.2 : ℤ) - (↑x8.1.2 : ℤ)) = ((↑x8.2.1.2 : ℤ) - (↑x8.1.2 : ℤ)) * ((↑x8.2.2.1 : ℤ) - (↑x8.1.1 : ℤ))}.card : ℝ) ≤ (↑x7.card : ℝ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x8 ∈ x7 ×ˢ x7 ×ˢ x7 | (x8.1.1 < x8.2.1.1 ∨ x8.1.1 = x8.2.1.1 ∧ x8.1.2 < x8.2.1.2) ∧ (x8.2.1.1 < x8.2.2.1 ∨ x8.2.1.1 = x8.2.2.1 ∧ x8.2.1.2 < x8.2.2.2) ∧ ((↑x8.2.1.1 : ℤ) - (↑x8.1.1 : ℤ)) * ((↑x8.2.2.2 : ℤ) - (↑x8.1.2 : ℤ)) = ((↑x8.2.1.2 : ℤ) - (↑x8.1.2 : ℤ)) * ((↑x8.2.2.1 : ℤ) - (↑x8.1.1 : ℤ))}.card : ℝ) ≤ (↑x7.card : ℝ)) := by
  obtain ⟨d₁, hd₁, N₁, hP₁⟩ := h₁
  obtain ⟨d₂, hd₂, N₂, hP₂⟩ := h₂
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, max N₁ N₂, ?_⟩
  intro q hqN hprime hx641
  obtain ⟨x6, hx6⟩ := hx641
  obtain ⟨hqN1, hqN2⟩ := Nat.max_le.mp hqN
  have hge1 : ((3 : ℝ) / 2 + min d₁ d₂) * (q : ℝ) ≤ ((3 : ℝ) / 2 + d₁) * (q : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left d₁ d₂]) (Nat.cast_nonneg q)
  have hge2 : ((3 : ℝ) / 2 + min d₁ d₂) * (q : ℝ) ≤ ((3 : ℝ) / 2 + d₂) * (q : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_right d₁ d₂]) (Nat.cast_nonneg q)
  rcases Nat.mod_two_eq_zero_or_one x6 with hx0 | hx1
  · have h81 : q % 8 = 1 := by omega
    obtain ⟨x7, hx7g, hx7c⟩ := hP₁ q hqN1 hprime ⟨x6, hx6⟩ h81
    exact ⟨x7, hx7g, by linarith⟩
  · have h85 : q % 8 = 5 := by omega
    obtain ⟨x7, hx7g, hx7c⟩ := hP₂ q hqN2 hprime ⟨x6, hx6⟩ h85
    exact ⟨x7, hx7g, by linarith⟩
