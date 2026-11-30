import Mathlib
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.FareyLatePrimeSquareLoss

-- child 1 zh: 平方对角项。命中侧或另一侧写成 p^2 的素数平方情形；每个方向至多 sqrt n 个候选，相对终端筛体积可忽略，单独用预算 (1/1000) * V(n) 收口。
-- child 1 en: Square diagonal terms. The hit side or the opposite side is a prime square; each orientation has at most sqrt n candidates, negligible against the terminal sieve volume, so this case closes with budget (1/1000) * V(n).
-- child 2 zh: 两边都是两个不同素因子乘积的主力情形，已剥离平方对角项；这正是二维上界筛要处理的主体，预算为 (157/2000) * V(n)。
-- child 2 en: The bulk case where both sides have two distinct prime factors, with the square diagonal removed; this is what the two-dimensional upper-bound sieve must handle, budget (157/2000) * V(n).
-- 与已有拆法 Cutdc5d5a 按参数 x8 + x9 与 1/10 的大小体制切分不同，这里按命中对的平方对角项与不同素因子主体分离，两前提都非空、互相独立，且合成只用基数加法。
-- 合成：父题目标集合按平方判据分拆为两个互不相交的子集，两个前提分别给出 (1/1000) * V 与 (157/2000) * V，相加即得 (159/2000) * V。

theorem Conjectures.Cuts.Cutc678a01ce0fbbf6001b42b94
    (hsq : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ (x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac)}.card : ℝ) ≤ (1 / 1000 : ℝ) * x4 x14))
    (hdist : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ¬(x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac)}.card : ℝ) ≤ (157 / 2000 : ℝ) * x4 x14))
    : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac}.card : ℝ) ≤ (159 / 2000 : ℝ) * x4 x14) := by
  dsimp only at hsq hdist ⊢
  intro x8 x9 hx8 hx8lt hx9
  obtain ⟨N1, h1⟩ := hsq x8 x9 hx8 hx8lt hx9
  obtain ⟨N2, h2⟩ := hdist x8 x9 hx8 hx8lt hx9
  refine ⟨max N1 N2, ?_⟩
  intro x14 h14 hEven
  have hN1 : N1 ≤ x14 := le_trans (le_max_left N1 N2) h14
  have hN2 : N2 ≤ x14 := le_trans (le_max_right N1 N2) h14
  have b1 := h1 x14 hN1 hEven
  have b2 := h2 x14 hN2 hEven
  rw [← Finset.card_filter_add_card_filter_not
    (p := fun x : ℕ => x.minFac = x / x.minFac ∨
      (x14 - x).minFac = (x14 - x) / (x14 - x).minFac)]
  rw [Nat.cast_add]
  rw [← Finset.filter_filter] at b1 b2
  linarith
