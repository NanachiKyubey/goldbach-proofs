import Mathlib

-- child 1 zh: 在 X⁴ ≤ N³ 的截断范围内控制细模相关和超过共同主项的部分。
-- child 1 en: Bound the fine-modulus correlation excess over the common main term for cutoffs with X⁴ ≤ N³.
-- child 2 zh: 在 N³ < X⁴ 且 X ≤ N 的截断范围内维持同一个相关和上界。
-- child 2 en: Establish the same upper bound on the correlation excess for longer cutoffs with N³ < X⁴ and X ≤ N.

theorem Conjectures.Cuts.Cut0e5d2de24cde5c70b1a3344e
    (hShort :
      let corr := fun (w : ℕ → ℝ) (X q : ℕ) =>
        ∑ d ∈ Finset.Icc 1 ((X - 1) / q),
          ∑ k ∈ Finset.range (X - q * d), w k * w (k + q * d)
      let main := fun (X p : ℕ) =>
        (∑ k ∈ Finset.range X with ¬ p ∣ k, ArithmeticFunction.vonMangoldt k) ^ 2 /
          (2 * (p : ℝ) * ((p : ℝ) - 1))
      ∀ (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ (N p : ℕ),
        N₀ ≤ N → 2 ≤ N → Nat.Prime p → (p ^ 2) ^ 2 ≤ N → N ≤ 4 * (p ^ 2) ^ 2 →
          ∀ X ≤ N, X ^ 4 ≤ N ^ 3 →
            corr (fun k => ArithmeticFunction.vonMangoldt k) X (p ^ 2) -
              main X p ≤ (N : ℝ) ^ (1 + ε) / 2)
    (hLong :
      let corr := fun (w : ℕ → ℝ) (X q : ℕ) =>
        ∑ d ∈ Finset.Icc 1 ((X - 1) / q),
          ∑ k ∈ Finset.range (X - q * d), w k * w (k + q * d)
      let main := fun (X p : ℕ) =>
        (∑ k ∈ Finset.range X with ¬ p ∣ k, ArithmeticFunction.vonMangoldt k) ^ 2 /
          (2 * (p : ℝ) * ((p : ℝ) - 1))
      ∀ (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ (N p : ℕ),
        N₀ ≤ N → 2 ≤ N → Nat.Prime p → (p ^ 2) ^ 2 ≤ N → N ≤ 4 * (p ^ 2) ^ 2 →
          ∀ X ≤ N, N ^ 3 < X ^ 4 →
            corr (fun k => ArithmeticFunction.vonMangoldt k) X (p ^ 2) -
              main X p ≤ (N : ℝ) ^ (1 + ε) / 2) :
    (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (∑ x4 ∈ Finset.range x2 with ¬x3 ∣ x4, ArithmeticFunction.vonMangoldt x4) ^ (2 : ℕ) / ((2 : ℝ) * ↑x3 * (↑x3 - (1 : ℝ))); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x1 (fun (x15 : ℕ) => ArithmeticFunction.vonMangoldt x15) x13 (x7 ^ (2 : ℕ)) - x2 x13 x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ)) := by
  intro corr main ε hε
  obtain ⟨NShort, short⟩ := hShort ε hε
  obtain ⟨NLong, long⟩ := hLong ε hε
  refine ⟨max NShort NLong, ?_⟩
  intro N p hN hN₂ hp hp₄ h₄p₄ X hX
  rcases le_or_gt (X ^ 4) (N ^ 3) with hX₄ | hX₄
  · exact short N p ((le_max_left _ _).trans hN) hN₂ hp hp₄ h₄p₄ X hX hX₄
  · exact long N p ((le_max_right _ _).trans hN) hN₂ hp hp₄ h₄p₄ X hX hX₄
