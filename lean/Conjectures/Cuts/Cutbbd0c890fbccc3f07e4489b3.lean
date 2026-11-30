import Mathlib

/-!
# Cut of `L-goldbach-rough-fifth-triples`

The frozen task counts central rough candidates `p` (so `N - p` has no prime factor
`<= N^(1/5)`) whose complement has exactly three prime factors, and asks for a `3/10`
sieve bound relative to the actual candidate count.

The count is split at `p = N/2`.  Two independent inputs are isolated.

* `h1` (analytic): the lower half `p <= N/2` carries half the budget, `20 * count <= 3 * C`.
* `h2` (analytic): the upper half `p > N/2` carries the other half of the budget.

Each half gives a genuine sieve estimate for a restricted range of `p`; neither follows
from the other.  The bridge only splits the candidate count into the two disjoint halves
and adds the two budgets.  Every predicate here is decidable, so both children print and
read back as single terms.
-/

-- child 1 zh: 解析输入：中央粗糙候选中 p <= N/2 且补数恰为三个素因子之积的那部分，至多占实际候选数的 3/20（等价地 20*计数 <= 3*候选数）。
-- child 1 en: Analytic input: among the central rough candidates the part with p <= N/2 whose complement has exactly three prime factors is at most three twentieths of the actual candidate count (equivalently 20 * count <= 3 * candidate count).
-- child 2 zh: 解析输入：同一集合中 p > N/2 的那部分至多占实际候选数的 3/20。
-- child 2 en: Analytic input: the part of the same set with p > N/2 is at most three twentieths of the actual candidate count.

theorem Conjectures.Cuts.Cutbbd0c890fbccc3f07e4489b3
    (h1 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      20 * ((((Finset.range N).filter
          (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).filter
        (fun p => ArithmeticFunction.cardFactors (N - p) = 3 ∧ p ≤ N/2)).card
        ≤ 3 * (((Finset.range N).filter
          (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).card)
    (h2 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      20 * ((((Finset.range N).filter
          (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).filter
        (fun p => ArithmeticFunction.cardFactors (N - p) = 3 ∧ ¬ p ≤ N/2)).card
        ≤ 3 * (((Finset.range N).filter
          (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).card) :
    (let C := fun N : ℕ => (Finset.range N).filter
        (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5);
     ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
       10*((C N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 3)).card ≤ 3*(C N).card) := by
  classical
  change ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    10 * ((((Finset.range N).filter
        (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).filter
      (fun p => ArithmeticFunction.cardFactors (N - p) = 3)).card
    ≤ 3 * (((Finset.range N).filter
        (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).card
  obtain ⟨N₁, hN1⟩ := h1
  obtain ⟨N₂, hN2⟩ := h2
  refine ⟨max N₁ N₂, fun N hN' hEven => ?_⟩
  have ha := hN1 N (le_trans (le_max_left _ _) hN') hEven
  have hb := hN2 N (le_trans (le_max_right _ _) hN') hEven
  set Base := (Finset.range N).filter
    (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5) with hBase
  set S := Base.filter (fun p => ArithmeticFunction.cardFactors (N - p) = 3) with hS
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p ≤ N/2)
  have hA : S.filter (fun p => p ≤ N/2)
      = Base.filter (fun p => ArithmeticFunction.cardFactors (N - p) = 3 ∧ p ≤ N/2) := by
    rw [hS, Finset.filter_filter]
  have hB : S.filter (fun p => ¬ p ≤ N/2)
      = Base.filter (fun p => ArithmeticFunction.cardFactors (N - p) = 3 ∧ ¬ p ≤ N/2) := by
    rw [hS, Finset.filter_filter]
  rw [hA, hB] at hsplit
  rw [hS]
  rw [← hsplit]
  omega
