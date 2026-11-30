import Mathlib

-- child 1 zh: 弧外的冯·曼戈尔特指数和满足折半指数的模界 n^(3/4+δ/2)。
-- child 1 en: Outside the arcs the von Mangoldt exponential sum satisfies the halved-exponent bound n^(3/4+δ/2).
-- child 2 zh: 对 n>=2 与 δ>0，有 n^(3/4+δ/2) <= n^(3/4+δ)。
-- child 2 en: For n >= 2 and δ > 0, n^(3/4+δ/2) <= n^(3/4+δ).

theorem Conjectures.Cuts.Cut3bdce2ce8fd7addf08b0607d
    (h₁ : ∀ (d : ℝ), 0 < d →
      let x1 : ℝ → ℂ := fun (s : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * s) : ℂ) * Complex.I)
      let x2 : ℕ → ℝ → ℂ := fun (n : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.range (n + (1 : ℕ)),
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) * x1 ((↑k : ℝ) * t)
      let x3 : ℕ → ℕ := fun (n : ℕ) => Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ)
      let x4 : ℕ → ℕ := fun (n : ℕ) => ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      let x5 : ℕ → ℕ := fun (n : ℕ) => (256 : ℕ) * x4 n * x3 n
      let x6 : ℕ → Set ℝ := fun (n : ℕ) => {s : ℝ | ∃ (q : ℕ) (a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ x4 n ∧
        a ≤ q ∧ a.Coprime q ∧ |s - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑(x5 n) : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}
      ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) (1 : ℝ) → t ∉ x6 n →
        ‖x2 n t‖ ≤ (↑n : ℝ) ^ ((3 / 4 : ℝ) + d / 2))
    (h₂ : ∀ (n : ℕ), (2 : ℕ) ≤ n → ∀ (d : ℝ), 0 < d →
      (↑n : ℝ) ^ ((3 / 4 : ℝ) + d / 2) ≤ (↑n : ℝ) ^ ((3 / 4 : ℝ) + d))
    : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∀ x12 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x12 ∉ x6 x10 → ‖x2 x10 x12‖ ≤ (↑x10 : ℝ) ^ ((3 / 4 : ℝ) + x7)) := by
  classical
  dsimp only
  intro d hd
  obtain ⟨N, hN⟩ := h₁ d hd
  refine ⟨max N 2, ?_⟩
  intro n hn t ht hnot
  have hb := hN n (le_trans (le_max_left N 2) hn) t ht hnot
  have hx := h₂ n (le_trans (le_max_right N 2) hn) d hd
  calc ‖∑ k ∈ Finset.range (n + (1 : ℕ)),
        (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) *
          Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑k : ℝ) * t)) : ℂ) * Complex.I)‖
      ≤ (↑n : ℝ) ^ ((3 / 4 : ℝ) + d / 2) := hb
    _ ≤ (↑n : ℝ) ^ ((3 / 4 : ℝ) + d) := hx
