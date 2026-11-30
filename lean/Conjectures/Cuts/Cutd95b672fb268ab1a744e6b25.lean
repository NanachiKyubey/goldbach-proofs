import Mathlib

-- child 1 zh: 在截断长度的四次方不超过 p 的十五次幂时，用冯·曼戈尔特逐项界和已验证的 Vaughan 估计控制前缀。
-- child 1 en: Bound prefixes whose truncated length to the fourth power is at most the prime to the fifteenth power, using the trivial and verified Vaughan estimates.
-- child 2 zh: 控制在 Vaughan 三项界的中间项超过尺度后的剩余前缀，频率仍为分母 p 平方的既约有理数。
-- child 2 en: Control the remaining prefixes at reduced prime-square denominators beyond the range of the middle term in Vaughan's estimate.

theorem Conjectures.Cuts.Cutd95b672fb268ab1a744e6b25
    (hUpToCutoff : let S : ℕ → ℝ → ℂ := fun m θ =>
        ∑ j ∈ Finset.range m, ↑(ArithmeticFunction.vonMangoldt j) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ↑j * θ) * Complex.I)
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ p : ℕ, p.Prime →
        let q : ℕ := p ^ 2
        T ≤ q ^ 2 → ∀ a : ℤ, a.natAbs.Coprime q → ∀ m : ℕ,
        q < m → m ≤ q ^ 2 → (m - 1) ^ 4 ≤ p ^ 15 →
        ‖S m ((a : ℝ) / (q : ℝ))‖ ≤ ((q ^ 2 : ℕ) : ℝ) ^ (3 / 4 + ε))
    (hAfterCutoff : let S : ℕ → ℝ → ℂ := fun m θ =>
        ∑ j ∈ Finset.range m, ↑(ArithmeticFunction.vonMangoldt j) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ↑j * θ) * Complex.I)
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ p : ℕ, p.Prime →
        let q : ℕ := p ^ 2
        T ≤ q ^ 2 → ∀ a : ℤ, a.natAbs.Coprime q → ∀ m : ℕ,
        m ≤ q ^ 2 → p ^ 15 < (m - 1) ^ 4 →
        ‖S m ((a : ℝ) / (q : ℝ))‖ ≤ ((q ^ 2 : ℕ) : ℝ) ^ (3 / 4 + ε)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         Nat.Prime x5 →           have x7 : ℕ := x5 ^ (2 : ℕ);           x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 → ∀ (x11 : ℕ), x7 < x11 → x11 ≤ x7 ^ (2 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  intro S ε hε
  obtain ⟨T₁, h₁⟩ := hUpToCutoff ε hε
  obtain ⟨T₂, h₂⟩ := hAfterCutoff ε hε
  refine ⟨max T₁ T₂, ?_⟩
  intro p hp q hT a ha m hqm hm
  by_cases hCutoff : (m - 1) ^ 4 ≤ p ^ 15
  · exact h₁ p hp ((le_max_left _ _).trans hT) a ha m hqm hm hCutoff
  · exact h₂ p hp ((le_max_right _ _).trans hT) a ha m hm (lt_of_not_ge hCutoff)
