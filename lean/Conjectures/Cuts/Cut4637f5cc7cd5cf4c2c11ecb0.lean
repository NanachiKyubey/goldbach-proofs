import Mathlib

-- Hardy-Littlewood circle-method major/minor arc decomposition of the Fourier integral.
-- child 1 zh: 对任意自然数 N，将 [0, 1] 上的圆法傅里叶积分实部精确拆分为优弧 M 与劣弧 Mᶜ 上的勒贝格积分之和。
-- child 1 en: Exact measurable decomposition of the real part of the unit-interval Fourier integral into major-arc and minor-arc Lebesgue integrals for every natural number N.
-- child 2 zh: 优弧下界：存在正常数 c 与阈值 K，使对一切 k ≥ K 的 N = 2^k，优弧上的积分实部至少为 c·N（可由 Siegel-Walfisz 定理导出）。
-- child 2 en: Major-arc lower bound: there exist c > 0 and K such that for all k ≥ K and N = 2^k, the real part of the Fourier integral over the polylogarithmic major arcs is at least c * N.
-- child 3 zh: 劣弧抵消：对任意 ε > 0，存在阈值 K，使对一切 k ≥ K 的 N = 2^k，劣弧上积分实部的绝对值不超过 ε·N。
-- child 3 en: Minor-arc cancellation: for every ε > 0, there exists K such that for all k ≥ K and N = 2^k, the absolute value of the minor-arc Fourier integral real part is at most ε * N.

theorem Conjectures.Cuts.Cut4637f5cc7cd5cf4c2c11ecb0
    (h₁ : ∀ N : ℕ,
      let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
      let Q : ℕ := Nat.floor (Real.log (N : ℝ) ^ 2)
      let δ : ℝ := Real.log (N : ℝ) ^ 2 / (N : ℝ)
      let M : Set ℝ :=
        ⋃ q ∈ Finset.Icc 1 Q,
          ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ)
      (∫ t in (0 : ℝ)..1, S t ^ 2 * E (-(N : ℝ) * t)).re =
        (∫ t in Set.Ioc (0 : ℝ) 1 ∩ M, (S t ^ 2 * E (-(N : ℝ) * t)).re) +
        (∫ t in Set.Ioc (0 : ℝ) 1 ∩ Mᶜ, (S t ^ 2 * E (-(N : ℝ) * t)).re))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let N : ℕ := 2 ^ k
      let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
      let Q : ℕ := Nat.floor (Real.log (N : ℝ) ^ 2)
      let δ : ℝ := Real.log (N : ℝ) ^ 2 / (N : ℝ)
      let M : Set ℝ :=
        ⋃ q ∈ Finset.Icc 1 Q,
          ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ)
      c * (N : ℝ) ≤ ∫ t in Set.Ioc (0 : ℝ) 1 ∩ M, (S t ^ 2 * E (-(N : ℝ) * t)).re)
    (h₃ : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let N : ℕ := 2 ^ k
      let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
      let Q : ℕ := Nat.floor (Real.log (N : ℝ) ^ 2)
      let δ : ℝ := Real.log (N : ℝ) ^ 2 / (N : ℝ)
      let M : Set ℝ :=
        ⋃ q ∈ Finset.Icc 1 Q,
          ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ)
      |∫ t in Set.Ioc (0 : ℝ) 1 ∩ Mᶜ, (S t ^ 2 * E (-(N : ℝ) * t)).re| ≤ ε * (N : ℝ)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := (2 : ℕ) ^ x3;         have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};         have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);         have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ x6, ↑(ArithmeticFunction.vonMangoldt x9) * x7 (↑x9 * x8);         x1 * ↑x5 ≤ (∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), x8 x9 ^ (2 : ℕ) * x7 (-↑x5 * x9)).re) := by
  rcases h₂ with ⟨c, hc, K₁, hK₁⟩
  rcases h₃ (c / 2) (half_pos hc) with ⟨K₂, hK₂⟩
  refine ⟨c / 2, half_pos hc, max K₁ K₂, fun k hk => ?_⟩
  have h1 := h₁ (2 ^ k)
  have h2 := hK₁ k (le_trans (le_max_left K₁ K₂) hk)
  have h3 := hK₂ k (le_trans (le_max_right K₁ K₂) hk)
  have h3' := (abs_le.mp h3).1
  dsimp only at h1 h2 h3' ⊢
  linarith
