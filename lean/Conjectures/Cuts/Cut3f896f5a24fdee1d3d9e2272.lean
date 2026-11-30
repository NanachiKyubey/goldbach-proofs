import Mathlib

-- child 1 en: Express the norm of the two-frequency binary digit product Fourier pairing against any finite set on weight layer w as the exact count of w-subsets landing in that set.
-- child 1 zh: 将双频二值数位乘积在权重层 w 上与任意有限集的傅里叶配对范数精确化简为取值落入该集合的 w 元子集个数。
-- child 2 en: Bound the number of central-weight subsets whose base-b sum lands in any finite set of even Goldbach exceptions by a uniform power saving in the layer size.
-- child 2 zh: 对以 b 为底求和落入任意偶数哥德巴赫例外有限集中的中心权重层子集个数给出关于层大小的一致幂次节省上界。

theorem Conjectures.Cuts.Cut3f896f5a24fdee1d3d9e2272
    (h_fourier : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 x6 x7 : ℕ) (x10 : Finset ℕ), have x11 : Finset (Finset ℕ) := Finset.powersetCard x7 (Finset.range x6); ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ = (↑({u ∈ x11 | (∑ x14 ∈ u, x2 ^ x14) ∈ x10}.card) : ℝ))
    (h_comb : ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → have x11 : Finset (Finset ℕ) := Finset.powersetCard x7 (Finset.range x6); (↑({u ∈ x11 | (∑ x14 ∈ u, x2 ^ x14) ∈ x10}.card) : ℝ) ≤ x5 * ((1 : ℝ) + (↑(x6.choose x7) : ℝ)) ^ ((1 : ℝ) - x4)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4)) := by
  intro x1 x2 hx2
  obtain ⟨x4, x5, hx4_pos, hx4_lt1, hx5_pos, hbound⟩ := h_comb x2 hx2
  refine ⟨x4, x5, hx4_pos, hx4_lt1, hx5_pos, fun x6 x7 hx67_lo hx67_hi x10 hx10 => ?_⟩
  have hf := h_fourier x2 x6 x7 x10
  have hb := hbound x6 x7 hx67_lo hx67_hi x10 hx10
  dsimp only at hf hb
  rw [hf]
  exact hb
