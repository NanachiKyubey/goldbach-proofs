import Mathlib
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.FareyLatePrimeSquareLoss

-- 拆题：把终筛计数按配对中较小素因子的大小在 n^(9/20) 处二分。
-- 前提一：较小素因子不超过 n^(9/20) 的那部分配对，至多占终筛体积的 159/4000。
-- 前提二：较小素因子超过 n^(9/20) 的那部分配对，同样至多占 159/4000。
-- 两类按 minFac 的阈值互斥且覆盖全部被计数配对，基数相加即得原命题的 159/2000。
-- 说明：按素因子大小分段是筛法里的标准双线性分解，两段可用不同的筛估计。

theorem Conjectures.Cuts.Cut3e357ef5512cb21f0b6b7b7c
    (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ x17.minFac ≤ ⌊(↑x14 : ℝ) ^ (9 / 20 : ℝ)⌋₊}.card : ℝ) ≤ (159 / 4000 : ℝ) * x4 x14)
    (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ⌊(↑x14 : ℝ) ^ (9 / 20 : ℝ)⌋₊ < x17.minFac}.card : ℝ) ≤ (159 / 4000 : ℝ) * x4 x14) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac}.card : ℝ) ≤ (159 / 2000 : ℝ) * x4 x14) := by
  intro x1 x2 x3 x4 x5 x6 x7
  intro δ₁ δ₂ hδ₁ hδ₁' hδ₂
  obtain ⟨N₁, k₁⟩ := h₁ δ₁ δ₂ hδ₁ hδ₁' hδ₂
  obtain ⟨N₂, k₂⟩ := h₂ δ₁ δ₂ hδ₁ hδ₁' hδ₂
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hev
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have b₁ := k₁ n a₁ hev
  have b₂ := k₂ n a₂ hev
  have hsplit : {x17 ∈ x7 n δ₁ δ₂ | x6 n < (n - x17).minFac} = {x17 ∈ x7 n δ₁ δ₂ | x6 n < (n - x17).minFac ∧ x17.minFac ≤ ⌊(↑n : ℝ) ^ (9 / 20 : ℝ)⌋₊} ∪ {x17 ∈ x7 n δ₁ δ₂ | x6 n < (n - x17).minFac ∧ ⌊(↑n : ℝ) ^ (9 / 20 : ℝ)⌋₊ < x17.minFac} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hm, hQ⟩
      by_cases h : m.minFac ≤ ⌊(↑n : ℝ) ^ (9 / 20 : ℝ)⌋₊
      · exact Or.inl ⟨hm, hQ, h⟩
      · exact Or.inr ⟨hm, hQ, Nat.lt_of_not_le h⟩
    · rintro (⟨hm, hQ, _⟩ | ⟨hm, hQ, _⟩)
      · exact ⟨hm, hQ⟩
      · exact ⟨hm, hQ⟩
  have hdisj : Disjoint {x17 ∈ x7 n δ₁ δ₂ | x6 n < (n - x17).minFac ∧ x17.minFac ≤ ⌊(↑n : ℝ) ^ (9 / 20 : ℝ)⌋₊} {x17 ∈ x7 n δ₁ δ₂ | x6 n < (n - x17).minFac ∧ ⌊(↑n : ℝ) ^ (9 / 20 : ℝ)⌋₊ < x17.minFac} := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact absurd h1.2.2 (not_le.mpr h2.2.2)
  have b₁' : (↑{x17 ∈ x7 n δ₁ δ₂ | x6 n < (n - x17).minFac ∧ x17.minFac ≤ ⌊(↑n : ℝ) ^ (9 / 20 : ℝ)⌋₊}.card : ℝ) ≤ (159 / 4000 : ℝ) * x4 n := b₁
  have b₂' : (↑{x17 ∈ x7 n δ₁ δ₂ | x6 n < (n - x17).minFac ∧ ⌊(↑n : ℝ) ^ (9 / 20 : ℝ)⌋₊ < x17.minFac}.card : ℝ) ≤ (159 / 4000 : ℝ) * x4 n := b₂
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  push_cast
  linarith [b₁', b₂']
