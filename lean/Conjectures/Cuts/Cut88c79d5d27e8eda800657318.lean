import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith

-- child 1 zh: 对任意给定正比例，当 N 充分大、H 至少为 N 的 0.817 次方、筛限 z 的四次方大于 N 时，大平方因子的整数商上界至多为该比例乘 H 再除以 log N 的平方。
-- child 1 en: Uniformly in the sieve cutoff and the origin window, the integer quotient bounding the large-square loss is eventually at most any fixed positive multiple of H divided by the square of log N.
-- child 2 zh: 对充分大的偶数 N，粗筛补数候选数扣去没有大平方因子的三素因子项后，仍有固定正常数乘局部因子、再乘 H 除以 log N 平方的下界。
-- child 2 en: Obtain a positive normalized lower bound for the count of rough complements after subtracting triples without a large square factor in every admissible origin window.

theorem Conjectures.Cuts.Cut88c79d5d27e8eda800657318
    (hloss : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ N H z : ℕ, T ≤ N → 2 ≤ z → N < z^4 →
      (N:ℝ)^(817/1000:ℝ) ≤ (H:ℝ) → ((N/(z-1):ℕ):ℝ) ≤ ε*(H:ℝ)/(Real.log (N:ℝ))^2)
    (hmain : ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 : ℕ),         x3 ≤ x4 →           Even x4 →             x5 ≤ x4 →               (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x5 : ℝ) →                 ∃ (x10 : ℕ),                   (2 : ℕ) ≤ x10 ∧                     x4 < x10 ^ (4 : ℕ) ∧                       have x11 : Finset ℕ := {x11 ∈ Finset.Icc (0 : ℕ) x5 | Nat.Prime x11 ∧ (2 : ℕ) ≤ x4 - x11 ∧ x10 ≤ (x4 - x11).minFac};                       have x12 : Finset ℕ := (Finset.Icc x10 x4).biUnion fun (x12 : ℕ) => {x13 ∈ Finset.Icc (1 : ℕ) x4 | x12 ^ (2 : ℕ) ∣ x13};                       have x13 : Finset ℕ := {x13 ∈ x11 | (x4 - x13).primeFactorsList.length = (3 : ℕ)};                       have x14 : Finset ℕ := {x14 ∈ x13 | x4 - x14 ∉ x12};                       have x15 : ℝ := ∏ x15 ∈ x4.primeFactors with (2 : ℕ) < x15, ((↑x15 : ℝ) - (1 : ℝ)) / ((↑x15 : ℝ) - (2 : ℝ));                       x2 * x15 * (↑x5 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x11.card : ℝ) - (↑x14.card : ℝ)) :
    (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 : ℕ),         x3 ≤ x4 →           Even x4 →             x5 ≤ x4 →               (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x5 : ℝ) →                 ∃ (x10 : ℕ),                   (2 : ℕ) ≤ x10 ∧                     x4 < x10 ^ (4 : ℕ) ∧                       have x11 : Finset ℕ := {x11 ∈ Finset.Icc (0 : ℕ) x5 | Nat.Prime x11 ∧ (2 : ℕ) ≤ x4 - x11 ∧ x10 ≤ (x4 - x11).minFac};                       have x12 : Finset ℕ := (Finset.Icc x10 x4).biUnion fun (x12 : ℕ) => {x13 ∈ Finset.Icc (1 : ℕ) x4 | x12 ^ (2 : ℕ) ∣ x13};                       have x13 : Finset ℕ := {x13 ∈ x11 | (x4 - x13).primeFactorsList.length = (3 : ℕ)};                       have x14 : Finset ℕ := {x14 ∈ x13 | x4 - x14 ∉ x12};                       have x15 : ℝ := ∏ x15 ∈ x4.primeFactors with (2 : ℕ) < x15, ((↑x15 : ℝ) - (1 : ℝ)) / ((↑x15 : ℝ) - (2 : ℝ));                       x2 * x1 * x15 * (↑x5 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) + (↑(x4 / (x10 - (1 : ℕ))) : ℝ) ≤ (↑x11.card : ℝ) - (↑x14.card : ℝ)) := by
  classical
  intro C₀
  obtain ⟨c, hc, n₀, hraw⟩ := hmain
  have hden : 0 < 2*(1+|C₀|) := by positivity
  let c' := c / (2*(1+|C₀|))
  have hc' : 0 < c' := div_pos hc hden
  have hweight : c'*C₀ ≤ c/2 := by
    dsimp only [c']
    rw [div_mul_eq_mul_div,div_le_iff₀ hden]
    nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self C₀) hc.le, hc]
  obtain ⟨T, hsmall⟩ := hloss (c/2) (by positivity)
  refine ⟨c', hc', max n₀ T, ?_⟩
  intro N H hN hEven hH hscale
  obtain ⟨z,hz,hfour,hlower⟩ := hraw N H ((Nat.le_max_left ..).trans hN) hEven hH hscale
  refine ⟨z,hz,hfour,?_⟩
  let D : ℝ := ∏ p ∈ N.primeFactors with 2 < p, ((p:ℝ)-1)/((p:ℝ)-2)
  have hD : 1 ≤ D := by
    apply Finset.one_le_prod₀
    intro p hp
    have hp' : 2 < p := (Finset.mem_filter.mp hp).2
    have hreal : (2:ℝ) < p := by exact_mod_cast hp'
    exact (one_le_div (sub_pos.mpr hreal)).mpr (by linarith)
  let W : ℝ := (H:ℝ)/(Real.log (N:ℝ))^2
  have hW : 0 ≤ W := by positivity
  have hDW : 0 ≤ D*W := mul_nonneg (by linarith only [hD]) hW
  have hwiden : W ≤ D*W := by simpa using mul_le_mul_of_nonneg_right hD hW
  have hl := hsmall N H z ((Nat.le_max_right ..).trans hN) hz hfour hscale
  have hbudget : ((N/(z-1):ℕ):ℝ) ≤ (c/2)*(D*W) := calc
    _ ≤ (c/2)*W := by simpa only [W, mul_div_assoc] using hl
    _ ≤ _ := mul_le_mul_of_nonneg_left hwiden (by positivity)
  have hfirst := mul_le_mul_of_nonneg_right hweight hDW
  apply le_trans _ hlower
  change c'*C₀*D*(H:ℝ)/(Real.log (N:ℝ))^2 + ((N/(z-1):ℕ):ℝ) ≤ c*D*(H:ℝ)/(Real.log (N:ℝ))^2
  simp only [mul_div_assoc, mul_assoc] at hfirst ⊢
  dsimp only [W] at hfirst hbudget
  linarith only [hfirst, hbudget]
