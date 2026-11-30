import Mathlib

-- 拆题：把 [n, 2n] 上的平均拆成两段。
-- 前提一：短半段 [n, 3n/2] 的平均（分母仍取 n+1）减去四分之 epsilon 乘 n，不超过第 n 项实部的一半。
-- 前提二：长半段 (3n/2, 2n] 满足同样的估计。
-- 两段相加即得原命题：整段平均减去二分之 epsilon 乘 n，不超过第 n 项实部。
-- 说明：两段的解析工具不同（短半段接近主项，长半段远离），拆开后可以独立攻。

theorem Conjectures.Cuts.Cutdf52ecdd0e03a04711e959ae
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => (256 : ℕ) * x5 x6 * x4 x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x6 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x8)ᶜ.indicator (fun (x11 : ℝ) => x3 x8 x11 ^ (2 : ℕ) * x2 (-(↑x9 : ℝ) * x11)) x10).re; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → (1 : ℝ) / ((↑x12 : ℝ) + (1 : ℝ)) * ∑ x15 ∈ Finset.Icc x12 ((3 * x12) / 2), x8 x12 x15 - x9 / (4 : ℝ) * (↑x12 : ℝ) ≤ x8 x12 x12 / (2 : ℝ))
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => (256 : ℕ) * x5 x6 * x4 x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x6 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x8)ᶜ.indicator (fun (x11 : ℝ) => x3 x8 x11 ^ (2 : ℕ) * x2 (-(↑x9 : ℝ) * x11)) x10).re; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → (1 : ℝ) / ((↑x12 : ℝ) + (1 : ℝ)) * ∑ x15 ∈ Finset.Icc ((3 * x12) / 2 + (1 : ℕ)) ((2 : ℕ) * x12), x8 x12 x15 - x9 / (4 : ℝ) * (↑x12 : ℝ) ≤ x8 x12 x12 / (2 : ℝ)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => (256 : ℕ) * x5 x6 * x4 x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x6 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x8)ᶜ.indicator (fun (x11 : ℝ) => x3 x8 x11 ^ (2 : ℕ) * x2 (-(↑x9 : ℝ) * x11)) x10).re; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → (1 : ℝ) / ((↑x12 : ℝ) + (1 : ℝ)) * ∑ x15 ∈ Finset.Icc x12 ((2 : ℕ) * x12), x8 x12 x15 - x9 / (2 : ℝ) * (↑x12 : ℝ) ≤ x8 x12 x12) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 hx9
  obtain ⟨N₁, k₁⟩ := h₁ x9 hx9
  obtain ⟨N₂, k₂⟩ := h₂ x9 hx9
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hev
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have b₁ := k₁ n a₁ hev
  have b₂ := k₂ n a₂ hev
  have hU : Finset.Icc n ((2 : ℕ) * n) =
      Finset.Icc n ((3 * n) / 2) ∪ Finset.Icc ((3 * n) / 2 + (1 : ℕ)) ((2 : ℕ) * n) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hD : Disjoint (Finset.Icc n ((3 * n) / 2))
      (Finset.Icc ((3 * n) / 2 + (1 : ℕ)) ((2 : ℕ) * n)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hU, Finset.sum_union hD]
  linarith [b₁, b₂]
