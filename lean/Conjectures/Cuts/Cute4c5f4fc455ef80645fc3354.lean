import Mathlib

-- Periodicity wraparound merge and local translation of individual major-arc integrals to [-δ, δ].
-- child 1 zh: 周期合并与局部平移恒等式：存在阈值 K₀，使对一切 k ≥ K₀ 的 N = 2^k，利用被积函数的 1-周期性将 q = 1 两端半弧合并，并将所有优弧积分换元平移至对称区间 [-δ, δ] 上的既约剩余系二重和。
-- child 1 en: Periodicity wraparound merge and local translation identity: there exists K₀ such that for all k ≥ K₀ and N = 2^k, using 1-periodicity to merge the q = 1 boundary half-arcs and shifting t = a/q + β turns the major-arc sum into the double sum over reduced residues 0 ≤ a < q of symmetric integrals over [-δ, δ].
-- child 2 zh: 对称区间优弧主项下界：存在正常数 c 与阈值 K，使对一切 k ≥ K 的 N = 2^k，既约剩余系下对称区间 [-δ, δ] 上优弧积分实部之和至少为 c·N。
-- child 2 en: Symmetric-interval major-arc main-term lower bound: there exist c > 0 and K such that for all k ≥ K and N = 2^k, the double sum over 1 ≤ q ≤ Q and reduced residues 0 ≤ a < q of the symmetric [-δ, δ] Fourier integral real parts is at least c * N.

theorem Conjectures.Cuts.Cute4c5f4fc455ef80645fc3354
    (h₁ : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let N : ℕ := 2 ^ k
      let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
      let Q : ℕ := Nat.floor (Real.log (N : ℝ) ^ 2)
      let δ : ℝ := Real.log (N : ℝ) ^ 2 / (N : ℝ)
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ t in Set.Ioc (0 : ℝ) 1 ∩ Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ),
            (S t ^ 2 * E (-(N : ℝ) * t)).re) =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ β in (-δ)..δ,
            (S ((a : ℝ) / (q : ℝ) + β) ^ 2 * E (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))).re)
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let N : ℕ := 2 ^ k
      let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
      let Q : ℕ := Nat.floor (Real.log (N : ℝ) ^ 2)
      let δ : ℝ := Real.log (N : ℝ) ^ 2 / (N : ℝ)
      c * (N : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ β in (-δ)..δ,
              (S ((a : ℝ) / (q : ℝ) + β) ^ 2 * E (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))).re) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ (x3 : ℕ),         x2 ≤ x3 →           have x5 : ℕ := (2 : ℕ) ^ x3;           have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};           have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);           have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ x6, ↑(ArithmeticFunction.vonMangoldt x9) * x7 (↑x9 * x8);           have x9 : ℕ := ⌊Real.log ↑x5 ^ (2 : ℕ)⌋₊;           have x10 : ℝ := Real.log ↑x5 ^ (2 : ℕ) / ↑x5;           x1 * ↑x5 ≤ ∑ x11 ∈ Finset.Icc (1 : ℕ) x9, ∑ x12 ∈ Finset.range (x11 + (1 : ℕ)) with x12.Coprime x11, ∫ (x13 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ Set.Icc (↑x12 / ↑x11 - x10) (↑x12 / ↑x11 + x10), (x8 x13 ^ (2 : ℕ) * x7 (-↑x5 * x13)).re) := by
  rcases h₁ with ⟨K₀, hK₀⟩
  rcases h₂ with ⟨c, hc, K₁, hK₁⟩
  refine ⟨c, hc, max K₀ K₁, fun k hk => ?_⟩
  have h1 := hK₀ k (le_trans (le_max_left K₀ K₁) hk)
  have h2 := hK₁ k (le_trans (le_max_right K₀ K₁) hk)
  dsimp only at h1 h2 ⊢
  rw [h1]
  exact h2
