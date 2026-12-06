import Goldbach.ThirdSummand
import Goldbach.Main2Corollaries
import Goldbach.Main2Pointwise
import Goldbach.Main9
import Goldbach.DualFamily
import Goldbach.Parity

/-! Additional representation theorems and the unit-group and parity formulations. -/

namespace Goldbach.Canonical

open Finset
open scoped BigOperators Classical

theorem three_primes_of_large_odd (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N :=
  Goldbach.three_primes_of_large_odd H

theorem goldbach_third_summand (H : DirichletLZerosOnLine) (θ : ℝ)
    (hθ : (11 / 84 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (B : Finset ℕ),
      (∀ b ∈ B, 2 * b ≤ N ∧ Even (N - b) ∧ 6 ≤ N - b) →
      C * (N : ℝ) ^ θ < (B.card : ℝ) →
      ∃ b ∈ B, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q + b = N :=
  Goldbach.goldbach_third_summand H θ hθ

theorem two_primes_and_kth_power (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ m ∧ p + q + m ^ k = N :=
  Goldbach.two_primes_and_kth_power H

theorem goldbach_three_primes (H : DirichletLZerosOnLine) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Odd n →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n :=
  Goldbach.goldbach_three_primes H

theorem goldbach_four_primes (H : DirichletLZerosOnLine) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p + q + r + s = n :=
  Goldbach.goldbach_four_primes H

theorem goldbach_progression_contains_sum (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (∀ j, j < L → Even (n₀ + d * j) ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X) →
      C * (Real.log (2 * X)) ^ B < (L : ℝ) →
      ∃ j, j < L ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n₀ + d * j :=
  Goldbach.goldbach_progression_contains_sum H

theorem goldbach_progression_contains_diff (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (∀ j, j < L → Even (n₀ + d * j) ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X) →
      C * (Real.log (2 * X)) ^ B < (L : ℝ) →
      ∃ j, j < L ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + (n₀ + d * j) = q :=
  Goldbach.goldbach_progression_contains_diff H

theorem goldbach_nearby_both (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n d J : ℕ), Even n → 0 < d →
      C * (Real.log (2 * n)) ^ B < (J : ℝ) → 4 * d * J ≤ n →
      ∃ j, 1 ≤ j ∧ j ≤ J ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * d * j) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * d * j) = q) :=
  Goldbach.goldbach_nearby_both H

theorem goldbach_plus_two_squares (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2 :=
  Goldbach.goldbach_plus_two_squares H

theorem goldbach_plus_two_squares_diff (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q :=
  Goldbach.goldbach_plus_two_squares_diff H

theorem goldbach_plus_two_squares_both (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q) :=
  Goldbach.goldbach_plus_two_squares_both H

theorem goldbach_progression_sum (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (((range L).filter (fun j =>
        let n := n₀ + d * j
        (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) ≤
        C * (L : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * X) ^ B := by
  simpa only [Goldbach.ProgressionSumBound, Goldbach.sumFailures, mem_filter, mem_Icc] using
    Goldbach.goldbach_progression_sum H

theorem goldbach_progression_diff (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (((range L).filter (fun j =>
        let n := n₀ + d * j
        (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q)).card : ℝ) ≤
        C * (L : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * X) ^ B := by
  simpa only [Goldbach.ProgressionDiffBound, Goldbach.diffFailuresAt, mem_filter, mem_Icc] using
    Goldbach.goldbach_progression_diff H

theorem goldbach_progression_sum_sqrt (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (((range L).filter (fun j =>
        let n := n₀ + d * j
        (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) ≤
        C * Real.sqrt L * Real.log (2 * X) ^ B := by
  simpa only [Goldbach.ProgressionSumBoundSqrt, Goldbach.sumFailures, mem_filter, mem_Icc] using
    Goldbach.goldbach_progression_sum_sqrt H

theorem goldbach_progression_diff_sqrt (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d L : ℕ), 3 ≤ X → 0 < d →
      (((range L).filter (fun j =>
        let n := n₀ + d * j
        (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q)).card : ℝ) ≤
        C * Real.sqrt L * Real.log (2 * X) ^ B := by
  simpa only [Goldbach.ProgressionDiffBoundSqrt, Goldbach.diffFailuresAt, mem_filter, mem_Icc] using
    Goldbach.goldbach_progression_diff_sqrt H

theorem goldbach_iff_neg_one_mem_or_double (N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) ↔
      (let P : Finset (ZMod N)ˣ := univ.filter (fun x : (ZMod N)ˣ => ((x : ZMod N).val).Prime)
       (-1 : (ZMod N)ˣ) ∈ (P ×ˢ P).image (fun pq : (ZMod N)ˣ × (ZMod N)ˣ => pq.1 * pq.2⁻¹) ∨
         ∃ p : ℕ, p.Prime ∧ N = 2 * p) := by
  simpa only [Goldbach.DualFamily.ratioSet, Goldbach.DualFamily.primeUnits] using
    Goldbach.DualFamily.goldbach_iff_neg_one_mem_or_double N hN

theorem dual_family_exceptional (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      let P : Finset (ZMod N)ˣ := univ.filter (fun x : (ZMod N)ˣ => ((x : ZMod N).val).Prime)
      (((univ : Finset (ZMod N)ˣ) \ (P ×ˢ P).image (fun pq : (ZMod N)ˣ × (ZMod N)ˣ => pq.1 * pq.2⁻¹)).card : ℝ) ≤
        C * Real.log N ^ 5 := by
  obtain ⟨C, hC, hbound⟩ := Goldbach.DualFamily.dual_family_exceptional H
  refine ⟨C, hC, fun N _ hN => ?_⟩
  convert hbound N hN using 3
  ext c
  simp only [mem_sdiff, mem_filter]
  rfl

theorem parity_pair_count_of :
    ∀ N : ℕ, N % 16 = 14 →
      let ρ := fun n : ℕ => ((range (n + 1) ×ˢ range (n + 1)).filter
        (fun (x, y) => x % 2 = 1 ∧ y % 2 = 1 ∧ y ^ 2 + 2 * x ^ 2 = n)).card
      8 * (∑ a ∈ (range N).filter (fun a => a % 16 = 3), ρ a * ρ (N - a)) =
        ArithmeticFunction.sigma 1 (N / 2) := by
  simpa only [Goldbach.Parity.parity_pair_count, Goldbach.Parity.pairCount, Goldbach.Parity.rho] using
    Goldbach.Parity.parity_pair_count_of

theorem parity_tower_of :
    ∀ N : ℕ, N % 16 = 14 →
      let ρ := fun n : ℕ => ((range (n + 1) ×ˢ range (n + 1)).filter
        (fun (x, y) => x % 2 = 1 ∧ y % 2 = 1 ∧ y ^ 2 + 2 * x ^ 2 = n)).card
      let W := fun n : ℕ => ∑ q ∈ n.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3),
        padicValNat 2 (n.factorization q + 1)
      ∃ a : ℕ, a < N ∧ a % 16 = 3 ∧ 0 < ρ a ∧ 0 < ρ (N - a) ∧
        W a + W (N - a) + 1 ≤ padicValNat 2 (ArithmeticFunction.sigma 1 (N / 2)) := by
  simpa only [Goldbach.Parity.parity_tower, Goldbach.Parity.rho, Goldbach.Parity.W] using
    Goldbach.Parity.parity_tower_of

end Goldbach.Canonical
