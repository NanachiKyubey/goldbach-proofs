import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

-- child 1 zh: 对每个 X，固定 n 时只有 p 等于 n 的平方加一才能贡献。原双重和恰等于通过严格截断且该值为区间素数的 n 的个数。
-- child 1 en: Count each admissible n once at its unique prime p equal to n squared plus one, keeping both the strict cutoff and the prime interval.
-- child 2 zh: 对任意给定尺度都有更大的 X，使 X 乘以上述一维计数不小于两个原集合的基数乘积的某个固定正倍数。
-- child 2 en: On arbitrarily large scales, bound X times this one-dimensional count below by a fixed positive multiple of the product of the two original set sizes.

theorem Conjectures.Cuts.Cutfb0e32bef800ed28504a2b04
    (recount :
      let primes (X : ℕ) : Finset ℕ := (Finset.Ioc X (2 * X)).filter Nat.Prime
      let candidates (X : ℕ) : Finset ℕ := (Finset.range (2 * X)).filter (fun n : ℕ => n ^ 2 + 1 < 2 * X)
      ∀ X : ℕ,
        (∑ p ∈ primes X, ∑ n ∈ candidates X, if n ^ 2 + 1 = p then (1 : ℝ) else 0) =
          (((candidates X).filter (fun n : ℕ => n ^ 2 + 1 ∈ primes X)).card : ℝ))
    (density :
      let primes (X : ℕ) : Finset ℕ := (Finset.Ioc X (2 * X)).filter Nat.Prime
      let candidates (X : ℕ) : Finset ℕ := (Finset.range (2 * X)).filter (fun n : ℕ => n ^ 2 + 1 < 2 * X)
      ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ X : ℕ, B < X ∧
        c * (((primes X).card : ℝ) * ((candidates X).card : ℝ)) ≤
          (X : ℝ) * (((candidates X).filter (fun n : ℕ => n ^ 2 + 1 ∈ primes X)).card : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * (↑(Finset.filter Nat.Prime (Finset.Ioc x3 ((2 : ℕ) * x3))).card * ↑{x4 ∈ Finset.range ((2 : ℕ) * x3) | x4 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3}.card) ≤ ↑x3 * ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) with Nat.Prime x4, ∑ x5 ∈ Finset.range ((2 : ℕ) * x3) with x5 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x3, if x5 ^ (2 : ℕ) + (1 : ℕ) = x4 then (1 : ℝ) else (0 : ℝ)) := by
  obtain ⟨c, hc, lower⟩ := density
  refine ⟨c, hc, ?_⟩
  intro B
  obtain ⟨X, hBX, hcount⟩ := lower B
  refine ⟨X, hBX, ?_⟩
  calc
    _ ≤ _ := hcount
    _ = _ := congrArg (fun t : ℝ => (X : ℝ) * t) (recount X).symm
