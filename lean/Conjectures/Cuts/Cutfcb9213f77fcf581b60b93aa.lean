import Mathlib

-- Pairwise disjointness and finite-sum decomposition of the polylogarithmic major arcs.
-- child 1 zh: 优弧两两不交与有限和分解：存在阈值 K₀，使对一切 k ≥ K₀ 的 N = 2^k，所有优弧两两不交，从而优弧并集上的勒贝格积分等于各条单个优弧上积分的有限二重和。
-- child 1 en: Pairwise disjointness and finite-sum decomposition of major arcs: there exists K₀ such that for all k ≥ K₀ and N = 2^k, the integral over the union of polylogarithmic major arcs equals the finite double sum of integrals over the individual major arcs.
-- child 2 zh: 单条优弧积分之和的线性下界：存在正常数 c 与阈值 K，使对一切 k ≥ K 的 N = 2^k，各条单个优弧上傅里叶积分实部之和至少为 c·N。
-- child 2 en: Linear lower bound for the sum of individual major-arc integrals: there exist c > 0 and K such that for all k ≥ K and N = 2^k, the finite double sum of the real parts of the individual major-arc Fourier integrals is at least c * N.

theorem Conjectures.Cuts.Cutfcb9213f77fcf581b60b93aa
    (h₁ : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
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
      (∫ t in Set.Ioc (0 : ℝ) 1 ∩ M, (S t ^ 2 * E (-(N : ℝ) * t)).re) =
        ∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            ∫ t in Set.Ioc (0 : ℝ) 1 ∩ Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ),
              (S t ^ 2 * E (-(N : ℝ) * t)).re)
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let N : ℕ := 2 ^ k
      let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
      let Q : ℕ := Nat.floor (Real.log (N : ℝ) ^ 2)
      let δ : ℝ := Real.log (N : ℝ) ^ 2 / (N : ℝ)
      c * (N : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            ∫ t in Set.Ioc (0 : ℝ) 1 ∩ Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ),
              (S t ^ 2 * E (-(N : ℝ) * t)).re) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ (x3 : ℕ),         x2 ≤ x3 →           have x5 : ℕ := (2 : ℕ) ^ x3;           have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};           have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);           have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ x6, ↑(ArithmeticFunction.vonMangoldt x9) * x7 (↑x9 * x8);           have x9 : ℕ := ⌊Real.log ↑x5 ^ (2 : ℕ)⌋₊;           have x10 : ℝ := Real.log ↑x5 ^ (2 : ℕ) / ↑x5;           have x11 : Set ℝ := ⋃ x11 ∈ Finset.Icc (1 : ℕ) x9, ⋃ x13 ∈ {x14 ∈ Finset.range (x11 + (1 : ℕ)) | x14.Coprime x11}, Set.Icc (↑x13 / ↑x11 - x10) (↑x13 / ↑x11 + x10);           x1 * ↑x5 ≤ ∫ (x12 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ x11, (x8 x12 ^ (2 : ℕ) * x7 (-↑x5 * x12)).re) := by
  rcases h₁ with ⟨K₀, hK₀⟩
  rcases h₂ with ⟨c, hc, K₁, hK₁⟩
  refine ⟨c, hc, max K₀ K₁, fun k hk => ?_⟩
  have h1 := hK₀ k (le_trans (le_max_left K₀ K₁) hk)
  have h2 := hK₁ k (le_trans (le_max_right K₀ K₁) hk)
  dsimp only at h1 h2 ⊢
  rw [h1]
  exact h2
