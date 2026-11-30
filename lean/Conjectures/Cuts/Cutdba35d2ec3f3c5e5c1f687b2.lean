import Mathlib

-- child 1 zh: 偶指数情形：在 x3 为偶数时，中央窗指数和平方与 e(-N t) 的积分实部至少为 a*N，其中 N = 2^x3。
-- child 1 en: Even-exponent case: for even exponent x3 (N = 2^x3) the real part of the central-window squared exponential-sum Fourier integral is at least a*N.
-- child 2 zh: 非偶指数情形：在 x3 不为偶数时，同一积分实部同样至少为 a*N。
-- child 2 en: Non-even exponent case: for non-even x3 the same integral real part is at least a*N.
-- child 3 zh: 初等转移：x > exp 100 时 log x > 100。
-- child 3 en: Elementary transfer: x > exp 100 implies log x > 100.

theorem Conjectures.Cuts.Cutdba35d2ec3f3c5e5c1f687b2
    (h₁ : ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2, Even x3 →         have x5 : ℕ := (2 : ℕ) ^ x3;         have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};         have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);         have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ x6, ↑(ArithmeticFunction.vonMangoldt x9) * x7 (↑x9 * x8);         x1 * ↑x5 ≤ (∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), x8 x9 ^ (2 : ℕ) * x7 (-↑x5 * x9)).re)
    (h₂ : ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2, ¬Even x3 →         have x5 : ℕ := (2 : ℕ) ^ x3;         have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};         have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);         have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ x6, ↑(ArithmeticFunction.vonMangoldt x9) * x7 (↑x9 * x8);         x1 * ↑x5 ≤ (∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), x8 x9 ^ (2 : ℕ) * x7 (-↑x5 * x9)).re)
    (h₃ : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (100 : ℝ) < Real.log x1) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := (2 : ℕ) ^ x3;         have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};         have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);         have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ x6, ↑(ArithmeticFunction.vonMangoldt x9) * x7 (↑x9 * x8);         x1 * ↑x5 ≤ (∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), x8 x9 ^ (2 : ℕ) * x7 (-↑x5 * x9)).re) := by
  obtain ⟨a₁, ha₁, K₁, hK₁⟩ := h₁
  obtain ⟨a₂, ha₂, K₂, hK₂⟩ := h₂
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, max K₁ K₂, ?_⟩
  intro k hk
  by_cases hpar : Even k
  · have hb := hK₁ k (le_trans (le_max_left K₁ K₂) hk) hpar
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left a₁ a₂) (by positivity)) hb
  · have hb := hK₂ k (le_trans (le_max_right K₁ K₂) hk) hpar
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right a₁ a₂) (by positivity)) hb
