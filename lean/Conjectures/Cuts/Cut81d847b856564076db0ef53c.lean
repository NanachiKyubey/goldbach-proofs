import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith

-- child 1 zh: 对任意 N 和至少为二的筛限 z，在 1 到 N 中有某个 a 至少为 z 且 a 的平方整除它的整数个数，至多为 N 除以 z 减一所得的整数商。
-- child 1 en: The number of positive integers up to N divisible by the square of some integer at least z is at most the integer quotient of N by z minus one, for each z at least two.
-- child 2 zh: 在起点为零的陈氏短窗口内，仅扣除没有大平方因子的三素因子补数后，剩余计数取得归一化下界并留出 N 除以 z 减一的误差预算。
-- child 2 en: In the origin Chen window subtract only triple-prime complements having no square divisor with base at least z, leaving the normalized main term and an additional floor of N divided by the difference of z and one.

theorem Conjectures.Cuts.Cut81d847b856564076db0ef53c
    (hlarge : ∀ N z : ℕ, 2 ≤ z → ((Finset.Icc z N).biUnion (fun a => (Finset.Icc 1 N).filter (fun m => a^2 ∣ m))).card ≤ N/(z-1))
    (hmain : let C₀ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → Even N → H ≤ N →
        (N:ℝ)^(817/1000 : ℝ) ≤ H → ∃ z : ℕ, 2 ≤ z ∧ N < z^4 ∧
        let R := (Finset.Icc 0 H).filter (fun p => p.Prime ∧ 2 ≤ N-p ∧ z ≤ (N-p).minFac)
        let E := (Finset.Icc z N).biUnion (fun a => (Finset.Icc 1 N).filter (fun m => a^2 ∣ m))
        let T := R.filter (fun p => (N-p).primeFactorsList.length = 3)
        let simple := T.filter (fun p => N-p ∉ E)
        let D : ℝ := ∏ p ∈ N.primeFactors with 2 < p, ((p:ℝ)-1)/((p:ℝ)-2)
        c*C₀*D*(H:ℝ)/(Real.log (N:ℝ))^2 + ((N/(z-1) : ℕ) : ℝ) ≤ (R.card : ℝ) - (simple.card : ℝ)) :
    (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 : ℕ),         x3 ≤ x4 →           Even x4 →             x5 ≤ x4 →               (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x5 : ℝ) →                 ∃ (x10 : ℕ),                   x4 < x10 ^ (4 : ℕ) ∧                     have x11 : Finset ℕ := {x11 ∈ Finset.Icc (0 : ℕ) x5 | Nat.Prime x11 ∧ (2 : ℕ) ≤ x4 - x11 ∧ x10 ≤ (x4 - x11).minFac};                     have x12 : Finset ℕ := {x12 ∈ x11 | (x4 - x12).primeFactorsList.length = (3 : ℕ)};                     have x13 : ℝ := ∏ x13 ∈ x4.primeFactors with (2 : ℕ) < x13, ((↑x13 : ℝ) - (1 : ℝ)) / ((↑x13 : ℝ) - (2 : ℝ));                     x2 * x1 * x13 * (↑x5 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x11.card : ℝ) - (↑x12.card : ℝ)) := by
  classical
  intro C₀
  obtain ⟨c, hc, N₀, hs⟩ := hmain
  refine ⟨c, hc, N₀, ?_⟩
  intro N H hN hev hH hscale
  obtain ⟨z, htwo, hpow, hlow⟩ := hs N H hN hev hH hscale
  refine ⟨z, hpow, ?_⟩
  let R := (Finset.Icc 0 H).filter (fun p => p.Prime ∧ 2 ≤ N-p ∧ z ≤ (N-p).minFac)
  let E := (Finset.Icc z N).biUnion (fun a => (Finset.Icc 1 N).filter (fun m => a^2 ∣ m))
  let T := R.filter (fun p => (N-p).primeFactorsList.length = 3)
  let D : ℝ := ∏ p ∈ N.primeFactors with 2 < p, ((p:ℝ)-1)/((p:ℝ)-2)
  let bad := T.filter (fun p => N-p ∈ E)
  let good := T.filter (fun p => N-p ∉ E)
  have hpBound (p : ℕ) (h : p ∈ bad) : p ≤ N := by
    have ht : p ∈ T := (Finset.mem_filter.mp h).1
    have hr : p ∈ R := (Finset.mem_filter.mp ht).1
    have hin : p ∈ Finset.Icc 0 H := (Finset.mem_filter.mp hr).1
    exact (Finset.mem_Icc.mp hin).2.trans hH
  have hb : bad.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq heq
      change N-p = N-q at heq
      have h₁ := hpBound p hp
      have h₂ := hpBound q hq
      omega
  have hsum : bad.card + good.card = T.card := T.card_filter_add_card_filter_not (fun p => N-p ∈ E)
  have hcount : bad.card ≤ N/(z-1) := hb.trans (hlarge N z htwo)
  change c*C₀*D*(H:ℝ)/(Real.log (N:ℝ))^2 + ((N/(z-1) : ℕ) : ℝ) ≤ (R.card : ℝ) - (good.card : ℝ) at hlow
  change c*C₀*D*(H:ℝ)/(Real.log (N:ℝ))^2 ≤ (R.card : ℝ) - (T.card : ℝ)
  have htotal : (bad.card : ℝ) + (good.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hsum
  have hloss : (bad.card : ℝ) ≤ ((N/(z-1) : ℕ) : ℝ) := by exact_mod_cast hcount
  linarith only [hlow, htotal, hloss]
