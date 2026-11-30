import Mathlib

/-!
Cut of `L-goldbach-cut-06b70cb961b56615eafad36b` along the residue class of the even target.

child 1 zh: 对四的倍数 n，深次弧积分实部满足 |Re J| <= eps * n / 2。
child 1 en: For n divisible by four, the real part of the deep minor-arc integral is at most eps * n / 2.

child 2 zh: 对 n 同余 2 模 4，深次弧积分实部满足 |Re J| <= eps * n / 2。
child 2 en: For n congruent to two modulo four, the real part of the deep minor-arc integral is at most eps * n / 2.
-/

theorem Conjectures.Cuts.Cut2ef6a5d750fbff19ffce9489
    (h₁ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x3 x5) : ℂ) * x1 ((↑x5 : ℝ) * x4); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ); have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊(↑x9 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x10 : ℕ → ℕ := fun (x10 : ℕ) => ⌊(↑x10 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => ∑ x13 ∈ x12.divisors with x9 x11 < x13 ∧ x13 ≤ x10 x11 ∧ x9 x11 < x12 / x13, (∑ x14 ∈ x13.divisors with x9 x11 < x14, x8 x14) * (x7 : ℕ → ℝ) (x12 / x13); have x12 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x12 : ℕ) (x13 x14 : ℕ → ℝ) => ∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x12)ᶜ.indicator (fun (x16 : ℝ) => x2 x12 x13 x16 * x2 x12 x14 x16 * x1 (-(↑x12 : ℝ) * x16)) x15; ∀ (x13 : ℝ), (0 : ℝ) < x13 → ∃ (x15 : ℕ), ∀ (x16 : ℕ), x15 ≤ x16 → Even x16 → (∃ (x17 : ℕ), x16 = (4 : ℕ) * x17) → |(x12 x16 (x11 x16) (x11 x16)).re| ≤ x13 * (↑x16 : ℝ) / (2 : ℝ))
    (h₂ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x3 x5) : ℂ) * x1 ((↑x5 : ℝ) * x4); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ); have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊(↑x9 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x10 : ℕ → ℕ := fun (x10 : ℕ) => ⌊(↑x10 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => ∑ x13 ∈ x12.divisors with x9 x11 < x13 ∧ x13 ≤ x10 x11 ∧ x9 x11 < x12 / x13, (∑ x14 ∈ x13.divisors with x9 x11 < x14, x8 x14) * (x7 : ℕ → ℝ) (x12 / x13); have x12 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x12 : ℕ) (x13 x14 : ℕ → ℝ) => ∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x12)ᶜ.indicator (fun (x16 : ℝ) => x2 x12 x13 x16 * x2 x12 x14 x16 * x1 (-(↑x12 : ℝ) * x16)) x15; ∀ (x13 : ℝ), (0 : ℝ) < x13 → ∃ (x15 : ℕ), ∀ (x16 : ℕ), x15 ≤ x16 → Even x16 → (∃ (x17 : ℕ), x16 = (4 : ℕ) * x17 + (2 : ℕ)) → |(x12 x16 (x11 x16) (x11 x16)).re| ≤ x13 * (↑x16 : ℝ) / (2 : ℝ)) :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x3 x5) : ℂ) * x1 ((↑x5 : ℝ) * x4); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ); have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊(↑x9 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x10 : ℕ → ℕ := fun (x10 : ℕ) => ⌊(↑x10 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => ∑ x13 ∈ x12.divisors with x9 x11 < x13 ∧ x13 ≤ x10 x11 ∧ x9 x11 < x12 / x13, (∑ x14 ∈ x13.divisors with x9 x11 < x14, x8 x14) * (x7 : ℕ → ℝ) (x12 / x13); have x12 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x12 : ℕ) (x13 x14 : ℕ → ℝ) => ∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x12)ᶜ.indicator (fun (x16 : ℝ) => x2 x12 x13 x16 * x2 x12 x14 x16 * x1 (-(↑x12 : ℝ) * x16)) x15; ∀ (x13 : ℝ), (0 : ℝ) < x13 → ∃ (x15 : ℕ), ∀ (x16 : ℕ), x15 ≤ x16 → Even x16 → |(x12 x16 (x11 x16) (x11 x16)).re| ≤ x13 * (↑x16 : ℝ) / (2 : ℝ) := by
  classical
  dsimp only at h₁ h₂
  dsimp only
  intro eps heps
  obtain ⟨N1, hN1⟩ := h₁ eps heps
  obtain ⟨N2, hN2⟩ := h₂ eps heps
  refine ⟨max N1 N2, ?_⟩
  intro n hn hne
  obtain ⟨k, hk⟩ := hne
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact hN1 n (le_trans (le_max_left _ _) hn) ⟨k, hk⟩ ⟨m, by omega⟩
  · exact hN2 n (le_trans (le_max_right _ _) hn) ⟨k, hk⟩ ⟨m, by omega⟩
