import Mathlib

-- child 1 zh: 极光滑模数：所有素因子 p 满足 p⁸ ≤ X 的模数。这类 q 可以在 X^(1/8) 的精度内任意分解成 q = rs，适合用色散法、良可分解权重处理同一误差和。
-- child 1 en: Very smooth moduli: every prime factor p satisfies p⁸ ≤ X. Such q split as q = rs with r in any prescribed range up to a factor X^(1/8), which suits the dispersion method and well-factorable weights for the same error sum.
-- child 2 zh: 含中等素因子的模数：至少有一个素因子 p 满足 X^(1/8) < p ≤ X^(1/4)，即 q = p·m。这一段要利用这个素因子的结构单独估计同一误差和。
-- child 2 en: Moduli with a medium prime factor: some prime factor p has X^(1/8) < p ≤ X^(1/4), so q = p·m. This part needs a separate estimate of the same error sum that uses this prime factor.

theorem Conjectures.Cuts.Cut541f7a4bdbcb16a58a19d4fa
    (h₁ : ∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : ℕ → NNReal := fun (x9 : ℕ) => (Finset.range x9).sup fun (x10 : ℕ) => if x10.Coprime x9 then NNReal.mk |∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ)| (abs_nonneg (∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ))) else (0 : NNReal);               have x10 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊;               have x11 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊;               ∑ x12 ∈ Finset.Ioc x11 x10 with (∀ x13 ∈ x12.primeFactors, x13 ^ (4 : ℕ) ≤ x7) ∧ (∀ x13 ∈ x12.primeFactors, x13 ^ (8 : ℕ) ≤ x7), (↑(x9 x12) : ℝ) ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1)
    (h₂ : ∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : ℕ → NNReal := fun (x9 : ℕ) => (Finset.range x9).sup fun (x10 : ℕ) => if x10.Coprime x9 then NNReal.mk |∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ)| (abs_nonneg (∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ))) else (0 : NNReal);               have x10 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊;               have x11 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊;               ∑ x12 ∈ Finset.Ioc x11 x10 with (∀ x13 ∈ x12.primeFactors, x13 ^ (4 : ℕ) ≤ x7) ∧ ¬(∀ x13 ∈ x12.primeFactors, x13 ^ (8 : ℕ) ≤ x7), (↑(x9 x12) : ℝ) ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) :
    (∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : ℕ → NNReal := fun (x9 : ℕ) => (Finset.range x9).sup fun (x10 : ℕ) => if x10.Coprime x9 then NNReal.mk |∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ)| (abs_nonneg (∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11 % x9 = x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11 - (↑x7 : ℝ) / (↑x9.totient : ℝ))) else (0 : NNReal);               have x10 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊;               have x11 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊;               ∑ x12 ∈ Finset.Ioc x11 x10 with ∀ x13 ∈ x12.primeFactors, x13 ^ (4 : ℕ) ≤ x7, (↑(x9 x12) : ℝ) ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro A B hA hB
  obtain ⟨C₁, hC₁, N₁, k₁⟩ := h₁ A B hA hB
  obtain ⟨C₂, hC₂, N₂, k₂⟩ := h₂ A B hA hB
  refine ⟨C₁ + C₂, by positivity, max N₁ N₂, fun X hX => ?_⟩
  have b₁ := k₁ X (le_trans (le_max_left _ _) hX)
  have b₂ := k₂ X (le_trans (le_max_right _ _) hX)
  dsimp only at b₁ b₂ ⊢
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun q => ∀ p ∈ q.primeFactors, p ^ (8 : ℕ) ≤ X),
    Finset.filter_filter, Finset.filter_filter]
  have e : (C₁ + C₂) * (X : ℝ) / Real.log (X : ℝ) ^ A
      = C₁ * (X : ℝ) / Real.log (X : ℝ) ^ A + C₂ * (X : ℝ) / Real.log (X : ℝ) ^ A := by ring
  rw [e]
  exact add_le_add b₁ b₂
