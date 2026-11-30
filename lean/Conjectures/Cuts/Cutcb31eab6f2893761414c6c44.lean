import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

-- child 1 zh: 实值平方块到滑动短窗的传递引理：对任意非负实序列，若每个相邻平方数区间 (k^2, (k+1)^2] 上的和不超过 B*(2k+1)/(log(k^2))^3，则对所有充分大的 X 及满足 √X ≤ H ≤ X 的短窗，(X, X+H] 上的和不超过 80*B*H/(log X)^3。
-- child 1 en: Real-valued square-block to sliding-window transfer: for any nonnegative sequence bounded on every consecutive square block (k^2, (k+1)^2] by B*(2k+1)/(log(k^2))^3, every sufficiently large sliding window (X, X+H] with sqrt(X) <= H <= X has sum at most 80*B*H/(log X)^3.
-- child 2 zh: 不相交平方块上的几乎必然指数权衰减：存在固定正强度，使几乎必然对所有充分大的 k，相邻平方数块 (k^2, (k+1)^2] 内偶目标的 exp(-r) 总和不超过常数倍 (2k+1)/(log(k^2))^3，从而将滑动双参数短窗族归约为可对单指标 k 施加 Borel-Cantelli 引理的可数不相交块序列。
-- child 2 en: Almost-sure exponential-weight decay on disjoint consecutive square blocks: at some fixed positive intensity, almost surely every sufficiently large block (k^2, (k+1)^2] has even-target sum of exp(-r) at most B*(2k+1)/(log(k^2))^3, reducing the two-parameter sliding window family to a countable disjoint block sequence suitable for Borel-Cantelli.

theorem Conjectures.Cuts.Cutcb31eab6f2893761414c6c44
    (hTransfer : ∀ (f : ℕ → ℝ) (B : ℝ) (K₀ : ℕ),
      (∀ n : ℕ, 0 ≤ f n) → (0 : ℝ) < B →
      (∀ k : ℕ, K₀ ≤ k →
        ∑ n ∈ Finset.Ioc (k ^ (2 : ℕ)) ((k + (1 : ℕ)) ^ (2 : ℕ)), f n ≤
          B * ((2 : ℝ) * (↑k : ℝ) + (1 : ℝ)) / Real.log (↑(k ^ (2 : ℕ)) : ℝ) ^ (3 : ℕ)) →
      ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H ^ (2 : ℕ) → H ≤ X →
        ∑ n ∈ Finset.Ioc X (X + H), f n ≤
          ((80 : ℝ) * B) * (↑H : ℝ) / Real.log (↑X : ℝ) ^ (3 : ℕ))
    (hBlocks : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧
      ∀ᵐ (x2 : ℕ → Bool) ∂MeasureTheory.Measure.infinitePi fun (x2 : ℕ) =>
        ProbabilityTheory.bernoulliMeasure Bool.true Bool.false
          (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one
            (x1 * Real.log (↑x2 : ℝ) * Real.log (Real.log (↑x2 : ℝ)) / (↑x2 : ℝ))),
      ∃ (B : ℝ), (0 : ℝ) < B ∧ ∃ (K₀ : ℕ),
        ∀ (k : ℕ), K₀ ≤ k →
          have r : ℕ → ℕ := fun n =>
            {p ∈ Finset.Icc (1 : ℕ) n | (Nat.Prime p ∧ x2 p = Bool.true) ∧ Nat.Prime (n - p)}.card;
          ∑ n ∈ Finset.Ioc (k ^ (2 : ℕ)) ((k + (1 : ℕ)) ^ (2 : ℕ)) with Even n,
            Real.exp (-(↑(r n) : ℝ)) ≤
            B * ((2 : ℝ) * (↑k : ℝ) + (1 : ℝ)) / Real.log (↑(k ^ (2 : ℕ)) : ℝ) ^ (3 : ℕ)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ᵐ (x2 : ℕ → Bool) ∂MeasureTheory.Measure.infinitePi fun (x2 : ℕ) => ProbabilityTheory.bernoulliMeasure Bool.true Bool.false (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (x1 * Real.log (↑x2 : ℝ) * Real.log (Real.log (↑x2 : ℝ)) / (↑x2 : ℝ))),       ∃ (x3 : ℝ),         (0 : ℝ) < x3 ∧           ∃ (x4 : ℕ),             ∀ (x5 : ℕ),               x4 ≤ x5 →                 ∀ (x7 : ℕ),                   x5 ≤ x7 ^ (2 : ℕ) →                     x7 ≤ x5 →                       have x10 : ℕ → ℕ := fun (x10 : ℕ) => {x11 ∈ Finset.Icc (1 : ℕ) x10 | (Nat.Prime x11 ∧ x2 x11 = Bool.true) ∧ Nat.Prime (x10 - x11)}.card;                       ∑ x11 ∈ Finset.Ioc x5 (x5 + x7) with Even x11, Real.exp (-(↑(x10 x11) : ℝ)) ≤ x3 * (↑x7 : ℝ) / Real.log (↑x5 : ℝ) ^ (3 : ℕ)) := by
  obtain ⟨x1, hx1, hae⟩ := hBlocks
  refine ⟨x1, hx1, ?_⟩
  filter_upwards [hae] with x2 hx2
  obtain ⟨B, hB, K₀, hK₀⟩ := hx2
  let r : ℕ → ℕ := fun n =>
    {p ∈ Finset.Icc (1 : ℕ) n | (Nat.Prime p ∧ x2 p = Bool.true) ∧ Nat.Prime (n - p)}.card
  let f : ℕ → ℝ := fun n => if Even n then Real.exp (-(↑(r n) : ℝ)) else (0 : ℝ)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    dsimp only [f]
    split_ifs
    · positivity
    · exact le_rfl
  have hf_blocks : ∀ k : ℕ, K₀ ≤ k →
      ∑ n ∈ Finset.Ioc (k ^ (2 : ℕ)) ((k + (1 : ℕ)) ^ (2 : ℕ)), f n ≤
        B * ((2 : ℝ) * (↑k : ℝ) + (1 : ℝ)) / Real.log (↑(k ^ (2 : ℕ)) : ℝ) ^ (3 : ℕ) := by
    intro k hk
    have hsum : ∑ n ∈ Finset.Ioc (k ^ (2 : ℕ)) ((k + (1 : ℕ)) ^ (2 : ℕ)), f n =
        ∑ n ∈ Finset.Ioc (k ^ (2 : ℕ)) ((k + (1 : ℕ)) ^ (2 : ℕ)) with Even n,
          Real.exp (-(↑(r n) : ℝ)) := by
      rw [Finset.sum_filter]
    rw [hsum]
    exact hK₀ k hk
  obtain ⟨T, hT⟩ := hTransfer f B K₀ hf_nonneg hB hf_blocks
  refine ⟨(80 : ℝ) * B, by positivity, T, ?_⟩
  intro X hXT H hXH hHX
  have hwin : ∑ n ∈ Finset.Ioc X (X + H) with Even n, Real.exp (-(↑(r n) : ℝ)) =
      ∑ n ∈ Finset.Ioc X (X + H), f n := by
    rw [Finset.sum_filter]
  dsimp only
  change ∑ n ∈ Finset.Ioc X (X + H) with Even n, Real.exp (-(↑(r n) : ℝ)) ≤ _
  rw [hwin]
  exact hT X hXT H hXH hHX
