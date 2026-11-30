import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

-- child 1 en: The count of screened composite complements divisible by a prime square is eventually at most epsilon times n/log² n, for every positive epsilon.
-- child 1 zh: 对每个正的 ε，含素数平方因子的筛后合数互补项，最终至多有 ε·n/log² n 个。
-- child 2 en: The screened squarefree composite complements eventually number at most (21/20)n/log² n.
-- child 2 zh: 平方自由的筛后合数互补项，最终至多有 (21/20)n/log² n 个。

set_option maxHeartbeats 500000 in
theorem Conjectures.Cuts.Cut087b87934786b15f21d8dc39
    (hSquares : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let n : ℕ := 2^k
      let W := (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n)
      let A := W.filter (fun p => Nat.Prime p ∧ n < (n-p).minFac^6)
      let B := A.filter (fun p => ¬ Nat.Prime (n-p))
      ((B.filter (fun p => ¬ Squarefree (n-p))).card : ℝ) ≤ ε*n/(Real.log n)^2)
    (hSquarefree : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let n : ℕ := 2^k
      let W := (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n)
      let A := W.filter (fun p => Nat.Prime p ∧ n < (n-p).minFac^6)
      let B := A.filter (fun p => ¬ Nat.Prime (n-p))
      ((B.filter (fun p => Squarefree (n-p))).card : ℝ) ≤ (21/20 : ℝ)*n/(Real.log n)^2) :
(∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       have x4 : ℕ := (2 : ℕ) ^ x2;       have x5 : Finset ℕ := {x5 ∈ Finset.range (x4 + (1 : ℕ)) | x4 ≤ (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 ≤ (2 : ℕ) * x4};       have x6 : Finset ℕ := {x6 ∈ x5 | Nat.Prime x6 ∧ x4 < (x4 - x6).minFac ^ (6 : ℕ)};       ↑{x7 ∈ x6 | ¬Nat.Prime (x4 - x7)}.card ≤ (11 / 10 : ℝ) * ↑x4 / Real.log ↑x4 ^ (2 : ℕ)) := by
  obtain ⟨K, hK⟩ := hSquares (1/20) (by norm_num)
  obtain ⟨L, hL⟩ := hSquarefree
  refine ⟨max K L, ?_⟩
  intro k hk
  let n : ℕ := 2^k
  let W := (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n)
  let A := W.filter (fun p => Nat.Prime p ∧ n < (n-p).minFac^6)
  let B := A.filter (fun p => ¬ Nat.Prime (n-p))
  let squarefree := B.filter (fun p => Squarefree (n-p))
  let withSquare := B.filter (fun p => ¬ Squarefree (n-p))
  have hPartition : squarefree.card + withSquare.card = B.card :=
    Finset.card_filter_add_card_filter_not (s := B) (fun p => Squarefree (n-p))
  have hPartitionReal : (squarefree.card : ℝ) + (withSquare.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast hPartition
  have h1 : (withSquare.card : ℝ) ≤ (1/20 : ℝ)*n/(Real.log n)^2 :=
    hK k ((le_max_left _ _).trans hk)
  have h2 : (squarefree.card : ℝ) ≤ (21/20 : ℝ)*n/(Real.log n)^2 :=
    hL k ((le_max_right _ _).trans hk)
  have hBudget (x y : ℝ) : (21/20 : ℝ)*x/y + (1/20 : ℝ)*x/y = (11/10 : ℝ)*x/y := by
    ring
  change (B.card : ℝ) ≤ (11/10 : ℝ)*n/(Real.log n)^2
  rw [← hPartitionReal, ← hBudget]
  exact add_le_add h2 h1
