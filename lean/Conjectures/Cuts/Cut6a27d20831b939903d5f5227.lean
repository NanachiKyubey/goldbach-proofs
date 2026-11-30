import Mathlib

-- child 1 en: Unconditional bound for the diagonal self-correlation at power-of-two cutoffs.
-- child 1 zh: 二的幂次截断处对角自相关项的无条件上界。
-- child 2 en: RH bound for the off-diagonal centered correlation at power-of-two cutoffs.
-- child 2 zh: 黎曼猜想下二的幂次截断处非对角中心化相关项的上界。
theorem Conjectures.Cuts.Cut6a27d20831b939903d5f5227
    (h₁ : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      |∑ a ∈ Finset.Icc 1 (2 ^ k),
        ∑ b ∈ Finset.Icc 1 (2 ^ k - a) with b = a,
          (ArithmeticFunction.vonMangoldt a - (1 : ℝ)) *
            (ArithmeticFunction.vonMangoldt b - (1 : ℝ))|
        ≤ C * ((2 ^ k : ℕ) : ℝ) * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2)
    (h₂ : RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      |∑ a ∈ Finset.Icc 1 (2 ^ k),
        ∑ b ∈ Finset.Icc 1 (2 ^ k - a) with b ≠ a,
          (ArithmeticFunction.vonMangoldt a - (1 : ℝ)) *
            (ArithmeticFunction.vonMangoldt b - (1 : ℝ))|
        ≤ C * ((2 ^ k : ℕ) : ℝ) * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => ArithmeticFunction.vonMangoldt x1 - (1 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.Icc (1 : ℕ) x2, ∑ x4 ∈ Finset.Icc (1 : ℕ) (x2 - x3), x1 x3 * x1 x4; RiemannHypothesis → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∀ (x5 : ℕ), (1 : ℕ) ≤ x5 → |x2 ((2 : ℕ) ^ x5)| ≤ x4 * ↑((2 : ℕ) ^ x5) * Real.log ↑((2 : ℕ) ^ x5) ^ (2 : ℕ)) := by
  dsimp only
  intro hRH
  rcases h₁ with ⟨C₁, hC₁, hdiag⟩
  rcases h₂ hRH with ⟨C₂, hC₂, hoff⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro k hk
  let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
  let d : ℝ := ∑ a ∈ Finset.Icc 1 (2 ^ k), ∑ b ∈ Finset.Icc 1 (2 ^ k - a) with b = a, z a * z b
  let o : ℝ := ∑ a ∈ Finset.Icc 1 (2 ^ k), ∑ b ∈ Finset.Icc 1 (2 ^ k - a) with b ≠ a, z a * z b
  have hsplit :
      (∑ a ∈ Finset.Icc 1 (2 ^ k), ∑ b ∈ Finset.Icc 1 (2 ^ k - a), z a * z b) = d + o := by
    dsimp [d, o]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_filter_add_sum_filter_not]
  have hd := hdiag k hk
  have ho := hoff k hk
  rw [hsplit]
  calc
    |d + o| ≤ |d| + |o| := abs_add_le _ _
    _ ≤ C₁ * ((2 ^ k : ℕ) : ℝ) * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 +
        C₂ * ((2 ^ k : ℕ) : ℝ) * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 := add_le_add hd ho
    _ = (C₁ + C₂) * ((2 ^ k : ℕ) : ℝ) * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 := by ring
