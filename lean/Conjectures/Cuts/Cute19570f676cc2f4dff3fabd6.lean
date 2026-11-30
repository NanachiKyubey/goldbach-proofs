import Mathlib

-- child 1 zh: 小分母且频率离有理数不超过截断长度倒数时，用 Vaughan 界控制素数指数和。
-- child 1 en: Bound the prime exponential sum in the central core where the denominator is at most the two-fifths power and the frequency error is at most the reciprocal of the length.
-- child 2 zh: 在较大分母或偏离中心超过截断长度倒数时，证明对有效分母的平方根节省。
-- child 2 en: Obtain the effective denominator saving in the complementary region of larger denominators or detuning beyond the reciprocal length.

theorem Conjectures.Cuts.Cute19570f676cc2f4dff3fabd6
    (core : let S := fun (N : ℕ) (t : ℝ) => ∑ m ∈ (Finset.range N).filter Nat.Prime,
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          Complex.exp (((2*Real.pi*(m : ℝ)*t : ℝ) : ℂ)*Complex.I)
      ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ N q : ℕ, T ≤ N → 2 ≤ N →
        ∀ (a : ℤ) (t : ℝ), 0 < q → q^2 ≤ N → a.natAbs.Coprime q →
        let e := |t - (a : ℝ)/(q : ℝ)|
        e ≤ 1/((q : ℝ)*Real.sqrt N) →
          q^5 ≤ N^2 → (N : ℝ)*e ≤ 1 →
          2 * ‖S N t‖ ≤ (N : ℝ)^η * N / Real.sqrt q)
    (rest : let S := fun (N : ℕ) (t : ℝ) => ∑ m ∈ (Finset.range N).filter Nat.Prime,
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          Complex.exp (((2*Real.pi*(m : ℝ)*t : ℝ) : ℂ)*Complex.I)
      ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ N q : ℕ, T ≤ N → 2 ≤ N →
        ∀ (a : ℤ) (t : ℝ), 0 < q → q^2 ≤ N → a.natAbs.Coprime q →
        let e := |t - (a : ℝ)/(q : ℝ)|
        e ≤ 1/((q : ℝ)*Real.sqrt N) →
          (N^2 < q^5 ∨ 1 < (N : ℝ)*e) →
          2 * ‖S N t‖ ≤ (N : ℝ)^η * N / Real.sqrt (max (q : ℝ) ((q : ℝ)*N*e))) : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 x6 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x9 : ℤ) (x10 : ℝ),               (0 : ℕ) < x6 →                 x6 ^ (2 : ℕ) ≤ x5 →                   x9.natAbs.Coprime x6 →                     have x14 : ℝ := |x10 - (↑x9 : ℝ) / (↑x6 : ℝ)|;                     x14 ≤ (1 : ℝ) / ((↑x6 : ℝ) * √(↑x5 : ℝ)) →                       have x16 : ℝ := Max.max (↑x6 : ℝ) ((↑x6 : ℝ) * (↑x5 : ℝ) * x14);                       (2 : ℝ) * ‖x1 x5 x10‖ ≤ (↑x5 : ℝ) ^ x2 * (↑x5 : ℝ) / √x16) := by
  intro S η hη
  obtain ⟨T, hT⟩ := core η hη
  obtain ⟨U, hU⟩ := rest η hη
  refine ⟨max T U, ?_⟩
  intro N q hN h₂ a t hq hsq hcop e he B
  by_cases hsmall : q^5 ≤ N^2 ∧ (N : ℝ)*e ≤ 1
  · have hB : B = (q : ℝ) := by
      apply max_eq_left
      rw [mul_assoc]
      simpa using mul_le_mul_of_nonneg_left hsmall.2 (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
    rw [hB]
    exact hT N q ((le_max_left _ _).trans hN) h₂ a t hq hsq hcop he hsmall.1 hsmall.2
  · have outside : N^2 < q^5 ∨ 1 < (N : ℝ)*e := by
      by_cases h : q^5 ≤ N^2
      · exact Or.inr (lt_of_not_ge fun hd => hsmall ⟨h, hd⟩)
      · exact Or.inl (lt_of_not_ge h)
    exact hU N q ((le_max_right _ _).trans hN) h₂ a t hq hsq hcop he outside
