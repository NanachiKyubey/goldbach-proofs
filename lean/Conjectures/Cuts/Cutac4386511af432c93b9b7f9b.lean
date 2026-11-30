import Mathlib

-- child 1 zh: 对任意自然数 N，中央窗 [N/3, 2N/3] 上的双冯·曼戈尔特相关和等于对应指数和平方乘以 e(-N t) 在单位区间 [0, 1] 上积分的实部。
-- child 1 en: For every natural number N, the central-window von Mangoldt correlation equals the real part of the unit-interval Fourier integral of the squared central-window exponential sum against e(-N t).
-- child 2 zh: 存在正常数 a 与阈值 K，使对一切 k ≥ K 的二幂目标 N = 2^k，中央窗冯·曼戈尔特指数和平方与 e(-N t) 在 [0, 1] 上积分的实部至少为 a·N。
-- child 2 en: There exist a positive constant a and threshold K such that for every power-of-two target N = 2^k with k ≥ K, the real part of the unit-interval Fourier integral of the squared central-window von Mangoldt exponential sum against e(-N t) is at least a * N.

theorem Conjectures.Cuts.Cutac4386511af432c93b9b7f9b
    (hFourier : ∀ N : ℕ,
      let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
      (∑ p ∈ W, ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (N - p)) =
        (∫ t in (0 : ℝ)..1, S t ^ 2 * E (-(N : ℝ) * t)).re)
    (hCircle : ∃ a : ℝ, 0 < a ∧ ∃ K : ℕ, ∀ k ≥ K,
      let N : ℕ := 2 ^ k
      let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
      a * (N : ℝ) ≤ (∫ t in (0 : ℝ)..1, S t ^ 2 * E (-(N : ℝ) * t)).re) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := (2 : ℕ) ^ x3;         have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};         x1 * ↑x5 ≤ ∑ x7 ∈ x6, ArithmeticFunction.vonMangoldt x7 * ArithmeticFunction.vonMangoldt (x5 - x7)) := by
  obtain ⟨a, ha, K, hK⟩ := hCircle
  refine ⟨a, ha, K, fun k hk => ?_⟩
  have h1 := hFourier (2 ^ k)
  have h2 := hK k hk
  dsimp only at h1 h2 ⊢
  rw [h1]
  exact h2
