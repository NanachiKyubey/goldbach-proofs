import Mathlib

-- child 1 zh: 中等大素因子：√X < q ≤ X^(3/5) 有素因子 p > X^(3/10)，但所有素因子都不超过 √X。此时 q = p·m 且 m ≤ X^(3/10)，素因子与余因子都落在中等范围。
-- child 1 en: Medium large prime factor: √X < q ≤ X^(3/5) has a prime factor p > X^(3/10) but every prime factor is at most √X. Then q = p·m with m ≤ X^(3/10), and both the prime and the cofactor lie in a medium range.
-- child 2 zh: 近素数模数：q 有素因子 p > √X，所以 q = p·m 且 m < X^(1/10)。这一段几乎是素数模数，可以按素数模数的方法估计同一误差和。
-- child 2 en: Nearly prime moduli: q has a prime factor p > √X, so q = p·m with m < X^(1/10). These moduli are almost prime, and the same error sum can be treated by prime-modulus methods.

theorem Conjectures.Cuts.Cut66cc4fd09719feaf5af761a2
    (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc (⌊(↑x1 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x1 : ℝ) ^ (3 / 5 : ℝ)⌋₊; have x2 : ℕ → ℕ → Bool := fun (x2 x3 : ℕ) => Decidable.decide ((0 : ℕ) < {x4 ∈ x3.primeFactors | x2 ^ (3 : ℕ) < x4 ^ (10 : ℕ)}.card); have x3 : ℕ → ℕ → ℕ → ℝ := fun (x3 x4 x5 : ℕ) => |∑ x6 ∈ Finset.Icc (1 : ℕ) x3 with x6 % x4 = x5 % x4, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x6 - (↑x3 : ℝ) / (↑x4.totient : ℝ)|; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ) (x7 : ℕ), (0 : ℝ) < x6 ∧ ∀ (x8 : ℕ), x7 ≤ x8 → ∃ (x10 : ℕ → ℝ), (∀ x11 ∈ {x12 ∈ x1 x8 | x2 x8 x12 = Bool.true ∧ (∀ x14 ∈ x12.primeFactors, x14 ^ (2 : ℕ) ≤ x8)}, ∀ (x13 : ℕ), x13.Coprime x11 → x3 x8 x11 x13 ≤ x10 x11) ∧ ∑ x11 ∈ x1 x8 with x2 x8 x11 = Bool.true ∧ (∀ x14 ∈ x11.primeFactors, x14 ^ (2 : ℕ) ≤ x8), x10 x11 ≤ x6 * (↑x8 : ℝ) / Real.log (↑x8 : ℝ) ^ x4)
    (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc (⌊(↑x1 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x1 : ℝ) ^ (3 / 5 : ℝ)⌋₊; have x2 : ℕ → ℕ → Bool := fun (x2 x3 : ℕ) => Decidable.decide ((0 : ℕ) < {x4 ∈ x3.primeFactors | x2 ^ (3 : ℕ) < x4 ^ (10 : ℕ)}.card); have x3 : ℕ → ℕ → ℕ → ℝ := fun (x3 x4 x5 : ℕ) => |∑ x6 ∈ Finset.Icc (1 : ℕ) x3 with x6 % x4 = x5 % x4, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x6 - (↑x3 : ℝ) / (↑x4.totient : ℝ)|; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ) (x7 : ℕ), (0 : ℝ) < x6 ∧ ∀ (x8 : ℕ), x7 ≤ x8 → ∃ (x10 : ℕ → ℝ), (∀ x11 ∈ {x12 ∈ x1 x8 | x2 x8 x12 = Bool.true ∧ ¬(∀ x14 ∈ x12.primeFactors, x14 ^ (2 : ℕ) ≤ x8)}, ∀ (x13 : ℕ), x13.Coprime x11 → x3 x8 x11 x13 ≤ x10 x11) ∧ ∑ x11 ∈ x1 x8 with x2 x8 x11 = Bool.true ∧ ¬(∀ x14 ∈ x11.primeFactors, x14 ^ (2 : ℕ) ≤ x8), x10 x11 ≤ x6 * (↑x8 : ℝ) / Real.log (↑x8 : ℝ) ^ x4) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc (⌊(↑x1 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x1 : ℝ) ^ (3 / 5 : ℝ)⌋₊; have x2 : ℕ → ℕ → Bool := fun (x2 x3 : ℕ) => Decidable.decide ((0 : ℕ) < {x4 ∈ x3.primeFactors | x2 ^ (3 : ℕ) < x4 ^ (10 : ℕ)}.card); have x3 : ℕ → ℕ → ℕ → ℝ := fun (x3 x4 x5 : ℕ) => |∑ x6 ∈ Finset.Icc (1 : ℕ) x3 with x6 % x4 = x5 % x4, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x6 - (↑x3 : ℝ) / (↑x4.totient : ℝ)|; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ) (x7 : ℕ), (0 : ℝ) < x6 ∧ ∀ (x8 : ℕ), x7 ≤ x8 → ∃ (x10 : ℕ → ℝ), (∀ x11 ∈ {x12 ∈ x1 x8 | x2 x8 x12 = Bool.true}, ∀ (x13 : ℕ), x13.Coprime x11 → x3 x8 x11 x13 ≤ x10 x11) ∧ ∑ x11 ∈ x1 x8 with x2 x8 x11 = Bool.true, x10 x11 ≤ x6 * (↑x8 : ℝ) / Real.log (↑x8 : ℝ) ^ x4) := by
  dsimp only at h₁ h₂ ⊢
  intro A hA
  obtain ⟨C₁, N₁, hC₁, k₁⟩ := h₁ A hA
  obtain ⟨C₂, N₂, hC₂, k₂⟩ := h₂ A hA
  refine ⟨C₁ + C₂, max N₁ N₂, by positivity, fun X hX => ?_⟩
  obtain ⟨B₁, hB₁, hS₁⟩ := k₁ X (le_trans (le_max_left _ _) hX)
  obtain ⟨B₂, hB₂, hS₂⟩ := k₂ X (le_trans (le_max_right _ _) hX)
  refine ⟨fun q => if (∀ p ∈ q.primeFactors, p ^ (2 : ℕ) ≤ X) then B₁ q else B₂ q, ?_, ?_⟩
  · intro q hq a ha
    have hq' := Finset.mem_filter.1 hq
    by_cases h : ∀ p ∈ q.primeFactors, p ^ (2 : ℕ) ≤ X
    · dsimp only
      rw [if_pos h]
      exact hB₁ q (Finset.mem_filter.2 ⟨hq'.1, hq'.2, h⟩) a ha
    · dsimp only
      rw [if_neg h]
      exact hB₂ q (Finset.mem_filter.2 ⟨hq'.1, hq'.2, h⟩) a ha
  · rw [← Finset.sum_filter_add_sum_filter_not _ (fun q => ∀ p ∈ q.primeFactors, p ^ (2 : ℕ) ≤ X),
      Finset.filter_filter, Finset.filter_filter]
    have e : (C₁ + C₂) * (X : ℝ) / Real.log (X : ℝ) ^ A
        = C₁ * (X : ℝ) / Real.log (X : ℝ) ^ A + C₂ * (X : ℝ) / Real.log (X : ℝ) ^ A := by ring
    refine le_trans (add_le_add (le_of_eq (Finset.sum_congr rfl (g := B₁) ?_))
      (le_of_eq (Finset.sum_congr rfl (g := B₂) ?_))) ?_
    · intro q hq
      exact if_pos (Finset.mem_filter.1 hq).2.2
    · intro q hq
      exact if_neg (Finset.mem_filter.1 hq).2.2
    · rw [e]
      exact add_le_add hS₁ hS₂
