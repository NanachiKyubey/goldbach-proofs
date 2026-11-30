import Mathlib
import Conjectures.Cuts.Cut0d06a140b160c7f202179ef7
import Conjectures.Goldbach.RoughFifthBridge

-- child 1 zh: 在原题的中心候选集合中，对任意 ε > 0，充分大偶数 N 的非平方自由补数个数至多为 ε 乘以候选总数。
-- child 1 en: For every ε > 0 and all sufficiently large even N, at most ε times the size of the central candidate set have a complement divisible by a prime square.
-- child 2 zh: 存在固定 δ > 0，使充分大偶数 N 的中心候选中，补数平方自由且有三个素因子的个数至多为候选总数的 (3/10 − δ) 倍。
-- child 2 en: For some fixed δ > 0 and all sufficiently large even N, candidates whose complement is a product of three distinct primes number at most (3/10 − δ) times the size of the central candidate set.

theorem Conjectures.Cuts.Cuted5747d156caf68019f54861
    (hsquares :
      let C := fun N : ℕ => (Finset.range N).filter (fun p =>
        Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        (((C N).filter (fun p => ¬ Squarefree (N-p))).card : ℝ) ≤ ε * ((C N).card : ℝ))
    (htriples :
      let C := fun N : ℕ => (Finset.range N).filter (fun p =>
        Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
      ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        (((C N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 3 ∧
          Squarefree (N-p))).card : ℝ) ≤ (3/10 - δ) * ((C N).card : ℝ)) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (2 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card ≤ (5 : ℝ) * ∑ x5 ∈ Finset.range x2 with Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ), ↑(ArithmeticFunction.liouville (x2 - x5)) + (10 : ℝ) * ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | Nat.Prime (x2 - x5)}.card) := by
  obtain ⟨T, hb⟩ := Conjectures.Cuts.Cut0d06a140b160c7f202179ef7 hsquares htriples
  refine ⟨T, ?_⟩
  intro n hn he
  have hr := (Nat.cast_le (α := ℝ)).mpr (hb n hn he)
  push_cast at hr
  have hid := Conjectures.Goldbach.RoughFifthBridge n
  linarith only [hr, hid]
