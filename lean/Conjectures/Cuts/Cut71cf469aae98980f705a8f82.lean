import Mathlib

theorem Conjectures.Cuts.Cut71cf469aae98980f705a8f82
    (h₁ : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℂ := fun (x8 : ℕ) => x7 x8 / (↑x8 : ℂ); have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => Finset.range (x9.sqrt + (1 : ℕ)); have avg : ℕ → ℂ := fun (m : ℕ) => (↑(m.sqrt + (1 : ℕ)) : ℂ)⁻¹ * ∑ j ∈ x9 m, x8 (m + (2 : ℕ) * j); ∀ (e : ℝ), (0 : ℝ) < e → ∃ (N : ℕ), ∀ (n : ℕ), (1000000 : ℕ) < n → N ≤ n → Even n → n.sqrt + (1 : ℕ) < (2 : ℕ) * {j ∈ x9 n | ‖x8 (n + (2 : ℕ) * j) - avg n‖ ≤ e / (2 : ℝ)}.card))
    (h₂ : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℂ := fun (x8 : ℕ) => x7 x8 / (↑x8 : ℂ); have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => Finset.range (x9.sqrt + (1 : ℕ)); have avg : ℕ → ℂ := fun (m : ℕ) => (↑(m.sqrt + (1 : ℕ)) : ℂ)⁻¹ * ∑ j ∈ x9 m, x8 (m + (2 : ℕ) * j); ∀ (e : ℝ), (0 : ℝ) < e → ∃ (N : ℕ), ∀ (n : ℕ), (1000000 : ℕ) < n → N ≤ n → Even n → ‖x8 n - avg n‖ ≤ e / (2 : ℝ))) :
    (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℂ := fun (x8 : ℕ) => x7 x8 / (↑x8 : ℂ); have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => Finset.range (x9.sqrt + (1 : ℕ)); ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), (1000000 : ℕ) < x13 → x12 ≤ x13 → Even x13 → x13.sqrt + (1 : ℕ) < (2 : ℕ) * {x17 ∈ x9 x13 | ‖x8 (x13 + (2 : ℕ) * x17) - x8 x13‖ ≤ x10}.card) :=
by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9
  intro e he
  obtain ⟨N₁, hN₁⟩ := h₁ e he
  obtain ⟨N₂, hN₂⟩ := h₂ e he
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hN hev
  have h1n := hN₁ n hn (le_trans (le_max_left _ _) hN) hev
  have h2n := hN₂ n hn (le_trans (le_max_right _ _) hN) hev
  let avg : ℕ → ℂ := fun (m : ℕ) => (↑(m.sqrt + (1 : ℕ)) : ℂ)⁻¹ * ∑ j ∈ x9 m, x8 (m + (2 : ℕ) * j)
  have h1n' : n.sqrt + (1 : ℕ) < (2 : ℕ) * (Finset.filter (fun j => ‖x8 (n + (2 : ℕ) * j) - avg n‖ ≤ e / (2 : ℝ)) (x9 n)).card := h1n
  have h2n' : ‖x8 n - avg n‖ ≤ e / (2 : ℝ) := h2n
  have h2nb : ‖avg n - x8 n‖ ≤ e / (2 : ℝ) := by
    rw [show avg n - x8 n = -(x8 n - avg n) by ring, norm_neg]
    exact h2n'
  have hsub : Finset.filter (fun j => ‖x8 (n + (2 : ℕ) * j) - avg n‖ ≤ e / (2 : ℝ)) (x9 n) ⊆
      Finset.filter (fun j => ‖x8 (n + (2 : ℕ) * j) - x8 n‖ ≤ e) (x9 n) := by
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    obtain ⟨hjK, hj1⟩ := hj
    refine ⟨hjK, ?_⟩
    calc ‖x8 (n + (2 : ℕ) * j) - x8 n‖
        = ‖(x8 (n + (2 : ℕ) * j) - avg n) + (avg n - x8 n)‖ := by
          rw [show x8 (n + (2 : ℕ) * j) - x8 n = (x8 (n + (2 : ℕ) * j) - avg n) + (avg n - x8 n) by ring]
      _ ≤ ‖x8 (n + (2 : ℕ) * j) - avg n‖ + ‖avg n - x8 n‖ := norm_add_le _ _
      _ ≤ e / (2 : ℝ) + e / (2 : ℝ) := by
          exact add_le_add hj1 h2nb
      _ = e := by ring
  have hcard := Finset.card_le_card hsub
  calc n.sqrt + (1 : ℕ) < (2 : ℕ) * (Finset.filter (fun j => ‖x8 (n + (2 : ℕ) * j) - avg n‖ ≤ e / (2 : ℝ)) (x9 n)).card := h1n'
    _ ≤ (2 : ℕ) * (Finset.filter (fun j => ‖x8 (n + (2 : ℕ) * j) - x8 n‖ ≤ e) (x9 n)).card := by
        exact Nat.mul_le_mul_left 2 hcard
