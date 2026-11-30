import Mathlib

-- child 1 zh: 窗口上界 x7 为偶数时，六次矩超过支撑大小平方乘二次矩的正部积分不超过常数乘 x7 的幂乘支撑大小三次幂。
-- child 1 en: For even window bound x7, the integral of the positive excess of the sixth-power integrand above support size squared times the second-power integrand is at most a constant times x7 to the power times support size cubed.
-- child 2 zh: 窗口上界 x7 为奇数时的同一界。
-- child 2 en: The same bound for odd window bound x7.

theorem Conjectures.Cuts.Cut5e1c3a60bee26b68c9f788fc
  (h₁ : have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % 2 = 0 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x9 x11‖ ^ (6 : ℕ) - ↑x9.card ^ (2 : ℕ) * ‖x1 x2 x9 x11‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ))
  (h₂ : have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 % 2 = 1 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x9 x11‖ ^ (6 : ℕ) - ↑x9.card ^ (2 : ℕ) * ‖x1 x2 x9 x11‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ)) :
  have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x9 x11‖ ^ (6 : ℕ) - ↑x9.card ^ (2 : ℕ) * ‖x1 x2 x9 x11‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ) := by
  intro x1 x2 hdeg x4 hx4
  obtain ⟨C₁, hC₁, h₁'⟩ := h₁ x2 hdeg x4 hx4
  obtain ⟨C₂, hC₂, h₂'⟩ := h₂ x2 hdeg x4 hx4
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro x7 hx7 x9 hx9
  have hnn : (0 : ℝ) ≤ (x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x7) x4) (pow_nonneg (Nat.cast_nonneg x9.card) 3)
  by_cases h : x7 % 2 = 0
  · refine le_trans (h₁' x7 hx7 h x9 hx9) ?_
    calc C₁ * (x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ)
        = C₁ * ((x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ)) := by ring
      _ ≤ max C₁ C₂ * ((x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hnn
      _ = max C₁ C₂ * (x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ) := by ring
  · have hodd : x7 % 2 = 1 := by omega
    refine le_trans (h₂' x7 hx7 hodd x9 hx9) ?_
    calc C₂ * (x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ)
        = C₂ * ((x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ)) := by ring
      _ ≤ max C₁ C₂ * ((x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hnn
      _ = max C₁ C₂ * (x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ) := by ring
