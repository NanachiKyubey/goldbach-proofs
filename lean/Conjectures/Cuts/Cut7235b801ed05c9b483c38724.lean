import Mathlib

-- child 1 zh: 长度至多 p 的三次幂时，对任意实频率用逐项范数控制冯·曼戈尔特前缀和。
-- child 1 en: For lengths at most the cube of the prime, bound the Mangoldt sum uniformly over real frequencies.
-- child 2 zh: 长度超过 p 的三次幂且至多 p 的四次幂时，在分母为 p 的平方的既约有理频率控制前缀和。
-- child 2 en: For lengths above the cube and at most the fourth power of the prime, bound the sum at reduced rational frequencies of prime-square denominator.

theorem Conjectures.Cuts.Cut7235b801ed05c9b483c38724
    (hShort : let S : ℕ → ℝ → ℂ := fun m θ =>
        ∑ j ∈ Finset.range m, ↑(ArithmeticFunction.vonMangoldt j) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ↑j * θ) * Complex.I)
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ p : ℕ, p.Prime →
        T ≤ (p ^ 2) ^ 2 → ∀ (θ : ℝ) (m : ℕ), m ≤ p ^ 3 →
        ‖S m θ‖ ≤ (((p ^ 2) ^ 2 : ℕ) : ℝ) ^ (3 / 4 + ε))
    (hLong : let S : ℕ → ℝ → ℂ := fun m θ =>
        ∑ j ∈ Finset.range m, ↑(ArithmeticFunction.vonMangoldt j) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ↑j * θ) * Complex.I)
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ p : ℕ, p.Prime →
        let q : ℕ := p ^ 2
        T ≤ q ^ 2 → ∀ a : ℤ, a.natAbs.Coprime q →
        ∀ m : ℕ, p ^ 3 < m → m ≤ q ^ 2 →
        ‖S m ((a : ℝ) / (q : ℝ))‖ ≤ ((q ^ 2 : ℕ) : ℝ) ^ (3 / 4 + ε)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         Nat.Prime x5 →           have x7 : ℕ := x5 ^ (2 : ℕ);           x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 → ∀ x11 ≤ x7 ^ (2 : ℕ), ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  intro S ε hε
  obtain ⟨T₁, h₁⟩ := hShort ε hε
  obtain ⟨T₂, h₂⟩ := hLong ε hε
  refine ⟨max T₁ T₂, ?_⟩
  intro p hp q hT a ha m hm
  by_cases h : m ≤ p ^ 3
  · exact h₁ p hp ((le_max_left _ _).trans hT) ((a : ℝ) / (q : ℝ)) m h
  · exact h₂ p hp ((le_max_right _ _).trans hT) a ha m (lt_of_not_ge h) hm
