import Mathlib

/-! Cut of `L-goldbach-cut-c5a66d65be2faf3e7350a95a` into initial segment (n <= 10^12) and tail. -/

theorem Conjectures.Cuts.Cut98b67f289f9c9a701b971b9e
    (h1 : have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (∑ x4 ∈ Finset.range x2 with ¬x3 ∣ x4, ArithmeticFunction.vonMangoldt x4) ^ (2 : ℕ) / ((2 : ℝ) * ↑x3 * (↑x3 - (1 : ℝ))); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x6 ≤ (10 : ℕ) ^ (12 : ℕ) → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x1 (fun (x15 : ℕ) => ArithmeticFunction.vonMangoldt x15) x13 (x7 ^ (2 : ℕ)) - x2 x13 x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ))
    (h2 : have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (∑ x4 ∈ Finset.range x2 with ¬x3 ∣ x4, ArithmeticFunction.vonMangoldt x4) ^ (2 : ℕ) / ((2 : ℝ) * ↑x3 * (↑x3 - (1 : ℝ))); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (10 : ℕ) ^ (12 : ℕ) < x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x1 (fun (x15 : ℕ) => ArithmeticFunction.vonMangoldt x15) x13 (x7 ^ (2 : ℕ)) - x2 x13 x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ)) :
    (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (∑ x4 ∈ Finset.range x2 with ¬x3 ∣ x4, ArithmeticFunction.vonMangoldt x4) ^ (2 : ℕ) / ((2 : ℝ) * ↑x3 * (↑x3 - (1 : ℝ))); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x1 (fun (x15 : ℕ) => ArithmeticFunction.vonMangoldt x15) x13 (x7 ^ (2 : ℕ)) - x2 x13 x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ)) := by
  dsimp only [] at h1 h2 ⊢
  intro e he
  obtain ⟨N1, H1⟩ := h1 e he
  obtain ⟨N2, H2⟩ := h2 e he
  refine ⟨max N1 N2, ?_⟩
  intro n m hN h2n hm hm4 hn4 k hk
  by_cases h : n ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact H1 n m (le_trans (le_max_left _ _) hN) h h2n hm hm4 hn4 k hk
  · exact H2 n m (le_trans (le_max_right _ _) hN) (lt_of_not_ge h) h2n hm hm4 hn4 k hk
