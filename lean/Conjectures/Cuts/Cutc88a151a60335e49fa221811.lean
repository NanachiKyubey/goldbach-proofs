import Mathlib

-- child 1 zh: 移位恰为二的特殊情形
-- child 1 en: the special case of shift exactly two
-- child 2 zh: 其余偶数无平方因子移位
-- child 2 en: all other even squarefree shifts

theorem Conjectures.Cuts.Cutc88a151a60335e49fa221811
    (h₁ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (0 : ℝ) < x4.re → x4.re < (1 : ℝ) → DirichletCharacter.LFunction x3 x4 = (0 : ℂ) → x4.re = (1 / 2 : ℝ)) →   have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ);   have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), x2 x4 * x2 (x3 - x4);   ∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 x7 : ℕ), x5 ≤ x6 → Even x6 → (2 : ℕ) ≤ x7 → Even x7 → Squarefree x7 → x7 ^ (12 : ℕ) ≤ x6 → x7 = (2 : ℕ) → (x4 * ↑x6 * ∏ x14 ∈ x7.primeFactors, if x14 ∣ x6 then ↑x14 / (↑x14 - (1 : ℝ)) else (1 : ℝ)) ≤ x3 x6 + x3 (x6 + x7))
    (h₂ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (0 : ℝ) < x4.re → x4.re < (1 : ℝ) → DirichletCharacter.LFunction x3 x4 = (0 : ℂ) → x4.re = (1 / 2 : ℝ)) →   have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ);   have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), x2 x4 * x2 (x3 - x4);   ∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 x7 : ℕ), x5 ≤ x6 → Even x6 → (2 : ℕ) ≤ x7 → Even x7 → Squarefree x7 → x7 ^ (12 : ℕ) ≤ x6 → x7 ≠ (2 : ℕ) → (x4 * ↑x6 * ∏ x14 ∈ x7.primeFactors, if x14 ∣ x6 then ↑x14 / (↑x14 - (1 : ℝ)) else (1 : ℝ)) ≤ x3 x6 + x3 (x6 + x7)) :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (0 : ℝ) < x4.re → x4.re < (1 : ℝ) → DirichletCharacter.LFunction x3 x4 = (0 : ℂ) → x4.re = (1 / 2 : ℝ)) →   have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ);   have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), x2 x4 * x2 (x3 - x4);   ∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 x7 : ℕ), x5 ≤ x6 → Even x6 → (2 : ℕ) ≤ x7 → Even x7 → Squarefree x7 → x7 ^ (12 : ℕ) ≤ x6 → (x4 * ↑x6 * ∏ x14 ∈ x7.primeFactors, if x14 ∣ x6 then ↑x14 / (↑x14 - (1 : ℝ)) else (1 : ℝ)) ≤ x3 x6 + x3 (x6 + x7) := by
  intro hG
  have h1 := h₁ hG
  have h2 := h₂ hG
  dsimp only at h1 h2
  obtain ⟨c1, N1, hc1, H1⟩ := h1
  obtain ⟨c2, N2, hc2, H2⟩ := h2
  dsimp only
  refine ⟨min c1 c2, max N1 N2, ?_, ?_⟩
  · exact lt_min hc1 hc2
  · intro n d hn hEven hd2 hdEven hdSq hd12
    have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) hn
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hprod : (0 : ℝ) ≤ ∏ x14 ∈ d.primeFactors, (if x14 ∣ n then (x14 : ℝ) / ((x14 : ℝ) - 1) else 1) := by
      apply Finset.prod_nonneg
      intro p hp
      by_cases hpn : p ∣ n
      · rw [if_pos hpn]
        have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hpd : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        exact div_nonneg (by linarith) hpd.le
      · rw [if_neg hpn]
        norm_num
    by_cases h : d = 2
    · have hb := H1 n d hn1 hEven hd2 hdEven hdSq hd12 h
      calc min c1 c2 * (n : ℝ) * (∏ x14 ∈ d.primeFactors, (if x14 ∣ n then (x14 : ℝ) / ((x14 : ℝ) - 1) else 1))
          = (min c1 c2) * ((n : ℝ) * (∏ x14 ∈ d.primeFactors, (if x14 ∣ n then (x14 : ℝ) / ((x14 : ℝ) - 1) else 1))) := by ring
        _ ≤ c1 * ((n : ℝ) * (∏ x14 ∈ d.primeFactors, (if x14 ∣ n then (x14 : ℝ) / ((x14 : ℝ) - 1) else 1))) := by
            exact mul_le_mul_of_nonneg_right (min_le_left c1 c2) (mul_nonneg hnn hprod)
        _ = c1 * (n : ℝ) * (∏ x14 ∈ d.primeFactors, (if x14 ∣ n then (x14 : ℝ) / ((x14 : ℝ) - 1) else 1)) := by ring
        _ ≤ (∑ x4 ∈ Finset.range (n + 1), (if Nat.Prime x4 then Real.log (x4 : ℝ) else 0) * (if Nat.Prime (n - x4) then Real.log ((n - x4 : ℕ) : ℝ) else 0)) + (∑ x4 ∈ Finset.range (n + d + 1), (if Nat.Prime x4 then Real.log (x4 : ℝ) else 0) * (if Nat.Prime (n + d - x4) then Real.log ((n + d - x4 : ℕ) : ℝ) else 0)) := hb
    · have hb := H2 n d hn2 hEven hd2 hdEven hdSq hd12 h
      calc min c1 c2 * (n : ℝ) * (∏ x14 ∈ d.primeFactors, (if x14 ∣ n then (x14 : ℝ) / ((x14 : ℝ) - 1) else 1))
          = (min c1 c2) * ((n : ℝ) * (∏ x14 ∈ d.primeFactors, (if x14 ∣ n then (x14 : ℝ) / ((x14 : ℝ) - 1) else 1))) := by ring
        _ ≤ c2 * ((n : ℝ) * (∏ x14 ∈ d.primeFactors, (if x14 ∣ n then (x14 : ℝ) / ((x14 : ℝ) - 1) else 1))) := by
            exact mul_le_mul_of_nonneg_right (min_le_right c1 c2) (mul_nonneg hnn hprod)
        _ = c2 * (n : ℝ) * (∏ x14 ∈ d.primeFactors, (if x14 ∣ n then (x14 : ℝ) / ((x14 : ℝ) - 1) else 1)) := by ring
        _ ≤ (∑ x4 ∈ Finset.range (n + 1), (if Nat.Prime x4 then Real.log (x4 : ℝ) else 0) * (if Nat.Prime (n - x4) then Real.log ((n - x4 : ℕ) : ℝ) else 0)) + (∑ x4 ∈ Finset.range (n + d + 1), (if Nat.Prime x4 then Real.log (x4 : ℝ) else 0) * (if Nat.Prime (n + d - x4) then Real.log ((n + d - x4 : ℕ) : ℝ) else 0)) := hb
