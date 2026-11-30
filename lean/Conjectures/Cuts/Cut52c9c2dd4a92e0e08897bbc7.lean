import Mathlib

-- child 1 zh: 六幂加权二阶矩的尖锐常数上界：对每个充分大的 K 存在容许的 L 与 cutoff，使奇数点上的带符号二阶矩不超过 (241/128)*(2K)*L^6，不含冻结语句的 1/1024 余量。
-- child 1 en: Sharp-constant bound for the six-power weighted second moment: for every sufficiently large K there are admissible L and cutoff making the signed second moment over odd points at most (241/128)*(2K)*L^6, without the 1/1024 slack of the frozen statement.
-- child 2 zh: 同一二阶矩在对数损失下的上界（初等大筛与逐点估计可达的弱形式），作为走向尖锐常数的中间台阶。
-- child 2 en: The same second moment with a logarithmic loss (the weak form reachable from elementary large-sieve and pointwise estimates), as an intermediate step towards the sharp constant.

theorem Conjectures.Cuts.Cut52c9c2dd4a92e0e08897bbc7
    (h₁ : ∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       ∃ (x4 : ℕ) (x5 : ℕ),         (0 : ℕ) < x4 ∧           x5 + (3 : ℕ) * (2 : ℕ) ^ x4 ≤ x2 / (1000000 : ℕ) ∧             have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>               ∑ x8 : Fin x6 → Fin x4,                 have x9 : ℕ := x7 - ∑ x9 : Fin x6, (2 : ℕ) ^ (↑(x8 x9) + (1 : ℕ));                 if x5 < x9 ∧ Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ);             have x7 : Fin x2 → ℝ := fun (x7 : Fin x2) =>               have x8 : ℕ := (2 : ℕ) * ↑x7 + (1 : ℕ);               x6 (3 : ℕ) x8 - ↑x4 / (4 : ℝ) * x6 (2 : ℕ) x8 - ↑x4 ^ (2 : ℕ) / (16 : ℝ) * x6 (1 : ℕ) x8;             ∑ x8 : Fin x2, x7 x8 ^ (2 : ℕ) ≤ ((241 : ℝ) / 128) * ((2 : ℝ) * ↑x2) * ↑x4 ^ (6 : ℕ))
    (h₂ : ∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       ∃ (x4 : ℕ) (x5 : ℕ),         (0 : ℕ) < x4 ∧           x5 + (3 : ℕ) * (2 : ℕ) ^ x4 ≤ x2 / (1000000 : ℕ) ∧             have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>               ∑ x8 : Fin x6 → Fin x4,                 have x9 : ℕ := x7 - ∑ x9 : Fin x6, (2 : ℕ) ^ (↑(x8 x9) + (1 : ℕ));                 if x5 < x9 ∧ Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ);             have x7 : Fin x2 → ℝ := fun (x7 : Fin x2) =>               have x8 : ℕ := (2 : ℕ) * ↑x7 + (1 : ℕ);               x6 (3 : ℕ) x8 - ↑x4 / (4 : ℝ) * x6 (2 : ℕ) x8 - ↑x4 ^ (2 : ℕ) / (16 : ℝ) * x6 (1 : ℕ) x8;             ∑ x8 : Fin x2, x7 x8 ^ (2 : ℕ) ≤ ((241 / 128 : ℝ) + (1 / 1024 : ℝ)) * ((2 : ℝ) * ↑x2) * ↑x4 ^ (6 : ℕ) * Real.log ((2 : ℝ) * ↑x2 + 2)) :
    ∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       ∃ (x4 : ℕ) (x5 : ℕ),         (0 : ℕ) < x4 ∧           x5 + (3 : ℕ) * (2 : ℕ) ^ x4 ≤ x2 / (1000000 : ℕ) ∧             have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>               ∑ x8 : Fin x6 → Fin x4,                 have x9 : ℕ := x7 - ∑ x9 : Fin x6, (2 : ℕ) ^ (↑(x8 x9) + (1 : ℕ));                 if x5 < x9 ∧ Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ);             have x7 : Fin x2 → ℝ := fun (x7 : Fin x2) =>               have x8 : ℕ := (2 : ℕ) * ↑x7 + (1 : ℕ);               x6 (3 : ℕ) x8 - ↑x4 / (4 : ℝ) * x6 (2 : ℕ) x8 - ↑x4 ^ (2 : ℕ) / (16 : ℝ) * x6 (1 : ℕ) x8;             ∑ x8 : Fin x2, x7 x8 ^ (2 : ℕ) ≤ ((241 / 128 : ℝ) + (1 / 1024 : ℝ)) * ((2 : ℝ) * ↑x2) * ↑x4 ^ (6 : ℕ) := by
  obtain ⟨T, hT⟩ := h₁
  refine ⟨T, ?_⟩
  intro K hK
  obtain ⟨L, c, hL, hadm, hb⟩ := hT K hK
  refine ⟨L, c, hL, hadm, ?_⟩
  refine le_trans hb ?_
  have hc : ((241 : ℝ) / 128) ≤ ((241 : ℝ) / 128 + 1 / 1024) := by norm_num
  have hK0 : (0 : ℝ) ≤ (2 : ℝ) * ↑K := by positivity
  have hL0 : (0 : ℝ) ≤ (↑L : ℝ) ^ 6 := by positivity
  have hstep : ((241 : ℝ) / 128) * ((2 : ℝ) * ↑K) * ↑L ^ 6
      ≤ ((241 : ℝ) / 128 + 1 / 1024) * ((2 : ℝ) * ↑K) * ↑L ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right hc hK0
    exact mul_le_mul_of_nonneg_right h1 hL0
  exact hstep
