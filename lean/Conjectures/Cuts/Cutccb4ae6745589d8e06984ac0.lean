import Mathlib

-- child 1 zh: 同一过采样构造结论，限定素数 q ≡ 1 (mod 8)。
-- child 1 en: The identical oversampled-construction conclusion restricted to primes q congruent to 1 modulo 8.
-- child 2 zh: 同一过采样构造结论，限定素数 q ≡ 5 (mod 8)。
-- child 2 en: The identical oversampled-construction conclusion restricted to primes q congruent to 5 modulo 8.

theorem Conjectures.Cuts.Cutccb4ae6745589d8e06984ac0 (h₁ : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → x3 % 8 = 1 → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ (3 : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ≤ (2 : ℝ) * (↑x7.card : ℝ) ∧ (27 : ℝ) * (↑{x8 ∈ (x7 ×ˢ x7) ×ˢ x7 | (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧ (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧ ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) = ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ^ (2 : ℕ) ≤ (4 : ℝ) * (↑x7.card : ℝ) ^ (3 : ℕ))) (h₂ : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → x3 % 8 = 5 → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ (3 : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ≤ (2 : ℝ) * (↑x7.card : ℝ) ∧ (27 : ℝ) * (↑{x8 ∈ (x7 ×ˢ x7) ×ˢ x7 | (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧ (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧ ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) = ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ^ (2 : ℕ) ≤ (4 : ℝ) * (↑x7.card : ℝ) ^ (3 : ℕ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ (3 : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ≤ (2 : ℝ) * (↑x7.card : ℝ) ∧ (27 : ℝ) * (↑{x8 ∈ (x7 ×ˢ x7) ×ˢ x7 | (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧ (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧ ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) = ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ^ (2 : ℕ) ≤ (4 : ℝ) * (↑x7.card : ℝ) ^ (3 : ℕ)) := by
  obtain ⟨d₁, hd₁, N₁, hP₁⟩ := h₁
  obtain ⟨d₂, hd₂, N₂, hP₂⟩ := h₂
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, max N₁ N₂, ?_⟩
  intro x3 hqN hp hx641
  obtain ⟨x6, hx6⟩ := hx641
  obtain ⟨hqN1, hqN2⟩ := Nat.max_le.mp hqN
  have hm₁ : ((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ) ≤ ((3 : ℝ) / 2 + d₁) * (x3 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left d₁ d₂]) (Nat.cast_nonneg x3)
  have hm₂ : ((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ) ≤ ((3 : ℝ) / 2 + d₂) * (x3 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_right d₁ d₂]) (Nat.cast_nonneg x3)
  have hmin0 : (0 : ℝ) ≤ min d₁ d₂ := le_min (le_of_lt hd₁) (le_of_lt hd₂)
  have hb₁ : 0 ≤ ((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg x3)
  have hbD₁ : 0 ≤ ((3 : ℝ) / 2 + d₁) * (x3 : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg x3)
  have hbD₂ : 0 ≤ ((3 : ℝ) / 2 + d₂) * (x3 : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg x3)
  have sq₁ : (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) * (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ))
      ≤ (((3 : ℝ) / 2 + d₁) * (x3 : ℝ)) * (((3 : ℝ) / 2 + d₁) * (x3 : ℝ)) :=
    mul_le_mul hm₁ hm₁ hb₁ hbD₁
  have sq₂ : (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) * (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ))
      ≤ (((3 : ℝ) / 2 + d₂) * (x3 : ℝ)) * (((3 : ℝ) / 2 + d₂) * (x3 : ℝ)) :=
    mul_le_mul hm₂ hm₂ hb₁ hbD₂
  rcases Nat.mod_two_eq_zero_or_one x6 with hx0 | hx1
  · have h81 : x3 % 8 = 1 := by omega
    obtain ⟨x7, hx7g, hx7c1, hx7c2⟩ := hP₁ x3 hqN1 hp ⟨x6, hx6⟩ h81
    refine ⟨x7, hx7g, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left hm₁ (by norm_num)).trans hx7c1
    · have hnn₁ : (0 : ℝ) ≤ 27 * (↑{x8 ∈ (x7 ×ˢ x7) ×ˢ x7 | (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧ (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧ ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) = ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card : ℝ) := by positivity
      have hsq₁ : (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) ^ (2 : ℕ) ≤ (((3 : ℝ) / 2 + d₁) * (x3 : ℝ)) ^ (2 : ℕ) := by
        have e1 : (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) ^ (2 : ℕ) = (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) * (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) := by ring
        have e2 : (((3 : ℝ) / 2 + d₁) * (x3 : ℝ)) ^ (2 : ℕ) = (((3 : ℝ) / 2 + d₁) * (x3 : ℝ)) * (((3 : ℝ) / 2 + d₁) * (x3 : ℝ)) := by ring
        rw [e1, e2]
        exact sq₁
      exact (mul_le_mul_of_nonneg_left hsq₁ hnn₁).trans hx7c2
  · have h85 : x3 % 8 = 5 := by omega
    obtain ⟨x7, hx7g, hx7c1, hx7c2⟩ := hP₂ x3 hqN2 hp ⟨x6, hx6⟩ h85
    refine ⟨x7, hx7g, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left hm₂ (by norm_num)).trans hx7c1
    · have hnn₂ : (0 : ℝ) ≤ 27 * (↑{x8 ∈ (x7 ×ˢ x7) ×ˢ x7 | (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧ (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧ ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) = ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card : ℝ) := by positivity
      have hsq₂ : (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) ^ (2 : ℕ) ≤ (((3 : ℝ) / 2 + d₂) * (x3 : ℝ)) ^ (2 : ℕ) := by
        have e1 : (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) ^ (2 : ℕ) = (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) * (((3 : ℝ) / 2 + min d₁ d₂) * (x3 : ℝ)) := by ring
        have e2 : (((3 : ℝ) / 2 + d₂) * (x3 : ℝ)) ^ (2 : ℕ) = (((3 : ℝ) / 2 + d₂) * (x3 : ℝ)) * (((3 : ℝ) / 2 + d₂) * (x3 : ℝ)) := by ring
        rw [e1, e2]
        exact sq₂
      exact (mul_le_mul_of_nonneg_left hsq₂ hnn₂).trans hx7c2
