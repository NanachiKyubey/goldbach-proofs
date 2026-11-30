import Mathlib

-- 拆分设计（本任务的首个切分）：按补数 n−u 的素性把靶集二分为两个不交半集，
-- 两半都保留同一最小素因子截点条件，使并集恒等式为纯逻辑改写。
-- child 1 zh: 中央粗半素数中补数为素数且补数最小素因子超过 n 的八分之三次幂者，
--            其个数至多占终筛体积的五分之二。
-- child 1 en: Among central rough semiprimes whose complement is prime with least prime
--            factor beyond the three-eighths power cutoff, at most two fifths of the
--            terminal sieve volume, eventually for even targets.
-- child 2 zh: 中央粗半素数中补数为合数且补数最小素因子超过 n 的八分之三次幂者，
--            至多占终筛体积的二分之一。
-- child 2 en: The composite-complement half of the same target set is at most half of
--            the terminal sieve volume, eventually for even targets.
-- 组合只用到：靶集谓词 Q = (P ∧ Q) ∨ (¬P ∧ Q)、Finset 不交并基数可加、预算 2/5+1/2=9/10，
-- 不需要任何未证分析输入。与既有拆法无重叠（本任务此前无切分记录）；补数素性二分把
-- 素补数角与合数补数角隔离，二者对应不同的筛维数结构。

theorem Conjectures.Cuts.Cutc9faae6a1605a713ceb83473 (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ x1 x2 | ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x3.minFac ∧ Nat.Prime x3.minFac ∧ Nat.Prime (x3 / x3.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑({x4 ∈ x2 x6 | Nat.Prime (x6 - x4) ∧ ⌊(↑x6 : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (x6 - x4).minFac}.card : ℝ) ≤ (2 / 5 : ℝ) * x4 x6)) (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ x1 x2 | ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x3.minFac ∧ Nat.Prime x3.minFac ∧ Nat.Prime (x3 / x3.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑({x4 ∈ x2 x6 | ¬ Nat.Prime (x6 - x4) ∧ ⌊(↑x6 : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (x6 - x4).minFac}.card : ℝ) ≤ (1 / 2 : ℝ) * x4 x6)) : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ x1 x2 | ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x3.minFac ∧ Nat.Prime x3.minFac ∧ Nat.Prime (x3 / x3.minFac)}; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x2 x3 | ⌊(↑x3 : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (x3 - x4).minFac}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑(x3 x6).card : ℝ) ≤ (9 / 10 : ℝ) * x4 x6) := by
  intro I rough tgt vol
  obtain ⟨N₁, k₁⟩ := h₁
  obtain ⟨N₂, k₂⟩ := h₂
  refine ⟨max N₁ N₂, fun m hm hme => ?_⟩
  have hN₁ : N₁ ≤ m := le_trans (le_max_left _ _) hm
  have hN₂ : N₂ ≤ m := le_trans (le_max_right _ _) hm
  -- 两半不交：素补数与合数补数互斥。
  have hd : Disjoint {u ∈ rough m | Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac}
      {u ∈ rough m | ¬ Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac} := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := Finset.mem_filter.mp hu₁
    have h2 := Finset.mem_filter.mp hu₂
    exact h2.2.1 h1.2.1
  -- 靶集谓词 Q = (P ∧ Q) ∨ (¬P ∧ Q)，纯逻辑改写，两半恰并成靶集。
  have hcard : (↑(tgt m).card : ℝ) =
      (↑({u ∈ rough m | Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac}.card : ℝ) +
        ↑({u ∈ rough m | ¬ Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac}.card : ℝ)) := by
    have hunion : tgt m =
        {u ∈ rough m | Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac} ∪
          {u ∈ rough m | ¬ Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac} := by
      ext u
      constructor
      · intro hu
        obtain ⟨hmem, hq⟩ := Finset.mem_filter.mp hu
        by_cases hP : Nat.Prime (m - u)
        · have huA : u ∈ {u ∈ rough m | Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac} :=
            Finset.mem_filter.mpr ⟨hmem, hP, hq⟩
          exact Finset.mem_union_left _ huA
        · have huB : u ∈ {u ∈ rough m | ¬ Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac} :=
            Finset.mem_filter.mpr ⟨hmem, hP, hq⟩
          exact Finset.mem_union_right _ huB
      · intro hu
        rcases Finset.mem_union.mp hu with hu | hu
        · have hcomp := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hcomp.1, hcomp.2.2⟩
        · have hcomp := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hcomp.1, hcomp.2.2⟩
    rw [hunion, Finset.card_union_of_disjoint hd]
    rw [Nat.cast_add]
  rw [hcard]
  have hA : (↑({u ∈ rough m | Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac}.card : ℝ)) ≤ (2 / 5 : ℝ) * vol m := k₁ m hN₁ hme
  have hB : (↑({u ∈ rough m | ¬ Nat.Prime (m - u) ∧ ⌊(↑m : ℝ) ^ (3 / 8 : ℝ)⌋₊ < (m - u).minFac}.card : ℝ)) ≤ (1 / 2 : ℝ) * vol m := k₂ m hN₂ hme
  linarith
