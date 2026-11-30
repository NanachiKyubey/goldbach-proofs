import Mathlib

/- Cut of L-goldbach-cut-6e19167a14dd121b82e53b0f.

   The frozen target says that on every sufficiently late even-step square-root
   window more than half of the normalized deep-arc coefficients are within a
   given tolerance of the left-end coefficient.  The cut routes that comparison
   through the window mean M(n): one premise concentrates most of the window
   around the mean, the other puts the left end near the same mean, and the
   triangle inequality finishes.

   child 1 zh: 对每个容差，充分大的偶数起点上，窗内过半的点其归一化系数与窗均值的复范数差不超过容差的一半。
   child 1 en: For every tolerance, eventually more than half of the window points lie within half the tolerance of the window mean.

   child 2 zh: 对每个容差，充分大的偶数起点上，窗首的归一化系数与同一个窗均值相差不超过容差的一半。
   child 2 en: For every tolerance, eventually the left-end normalized coefficient lies within half the tolerance of the same window mean. -/

theorem Conjectures.Cuts.Cut360f875036728dbfc94be484
    (hp1 : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℂ := fun (x8 : ℕ) => x7 x8 / (↑x8 : ℂ); have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => Finset.range (x9.sqrt + (1 : ℕ)); have xM : ℕ → ℂ := fun (xM : ℕ) => (↑(xM.sqrt + (1 : ℕ)) : ℂ)⁻¹ * ∑ x16 ∈ x9 xM, x8 (xM + (2 : ℕ) * x16); ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → x13.sqrt + (1 : ℕ) < (2 : ℕ) * {x16 ∈ x9 x13 | ‖x8 (x13 + (2 : ℕ) * x16) - xM x13‖ ≤ x10 / 2}.card))
    (hp2 : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℂ := fun (x8 : ℕ) => x7 x8 / (↑x8 : ℂ); have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => Finset.range (x9.sqrt + (1 : ℕ)); have xM : ℕ → ℂ := fun (xM : ℕ) => (↑(xM.sqrt + (1 : ℕ)) : ℂ)⁻¹ * ∑ x16 ∈ x9 xM, x8 (xM + (2 : ℕ) * x16); ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → ‖x8 x13 - xM x13‖ ≤ x10 / 2))
    : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℂ := fun (x8 : ℕ) => x7 x8 / (↑x8 : ℂ); have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => Finset.range (x9.sqrt + (1 : ℕ)); ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → x13.sqrt + (1 : ℕ) < (2 : ℕ) * {x16 ∈ x9 x13 | ‖x8 (x13 + (2 : ℕ) * x16) - x8 x13‖ ≤ x10}.card) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 hx10
  obtain ⟨N1, hN1⟩ := hp1 x10 hx10
  obtain ⟨N2, hN2⟩ := hp2 x10 hx10
  refine ⟨max N1 N2, ?_⟩
  intro x13 hx13 hEven
  have h1 := hN1 x13 (le_trans (le_max_left _ _) hx13) hEven
  have h2 := hN2 x13 (le_trans (le_max_right _ _) hx13) hEven
  let M : ℂ := (↑(x13.sqrt + (1 : ℕ)) : ℂ)⁻¹ * ∑ x16 ∈ x9 x13, x8 (x13 + (2 : ℕ) * x16)
  have h2M : ‖x8 x13 - M‖ ≤ x10 / 2 := h2
  have h1M : x13.sqrt + (1 : ℕ) < (2 : ℕ) * {x16 ∈ x9 x13 | ‖x8 (x13 + (2 : ℕ) * x16) - M‖ ≤ x10 / 2}.card := h1
  have hcard : {x16 ∈ x9 x13 | ‖x8 (x13 + (2 : ℕ) * x16) - M‖ ≤ x10 / 2}.card
      ≤ {x16 ∈ x9 x13 | ‖x8 (x13 + (2 : ℕ) * x16) - x8 x13‖ ≤ x10}.card := by
    apply Finset.card_le_card
    intro h hh
    simp only [Finset.mem_filter] at hh ⊢
    refine ⟨hh.1, ?_⟩
    have hhM : ‖x8 (x13 + (2 : ℕ) * h) - M‖ ≤ x10 / 2 := hh.2
    have heq : x8 (x13 + (2 : ℕ) * h) - x8 x13
        = (x8 (x13 + (2 : ℕ) * h) - M) + (M - x8 x13) := by ring
    rw [heq]
    calc ‖(x8 (x13 + (2 : ℕ) * h) - M) + (M - x8 x13)‖
        ≤ ‖x8 (x13 + (2 : ℕ) * h) - M‖ + ‖M - x8 x13‖ := norm_add_le _ _
      _ = ‖x8 (x13 + (2 : ℕ) * h) - M‖ + ‖x8 x13 - M‖ := by
          have hsym : ‖M - x8 x13‖ = ‖x8 x13 - M‖ := norm_sub_rev M (x8 x13)
          rw [hsym]
      _ ≤ x10 / 2 + x10 / 2 := add_le_add hhM h2M
      _ = x10 := by ring
  omega
