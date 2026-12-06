import Goldbach.ClassicalForm225
import Goldbach.FewPairsDS4
import Goldbach.GeneralCounts

/-! Exceptional sets, energy, and representation counts with the definitions expanded. -/

namespace Goldbach.Canonical

open Finset
open scoped BigOperators Classical

theorem goldbach_exceptional_classical_29_225 (H : DirichletLZerosOnLine) :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Icc 4 X).filter (fun n =>
          Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  simpa only [Goldbach.classicalFailures] using Goldbach.goldbach_exceptional_classical_29_225 H

theorem goldbach_exceptional_double_sieve6 (H : DirichletLZerosOnLine) :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Icc X (2 * X)).filter (fun n =>
          Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  simpa only [Goldbach.sumFailures] using Goldbach.goldbach_exceptional_double_sieve6 H

theorem goldbach_energy_twenty_nine_225ths (H : DirichletLZerosOnLine)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ (Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n),
      (((Fintype.piFinset (fun _ : Fin k => A) ×ˢ Fintype.piFinset (fun _ : Fin k => A)).filter
        (fun t => ∑ i, t.1 i = ∑ i, t.2 i)).card : ℝ) ≥
        (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) := by
  simpa only [Goldbach.sumFailures, Goldbach.energy] using
    Goldbach.goldbach_energy_twenty_nine_225ths H k hk ε hε

theorem goldbach_energy_two_twenty_nine_225ths (H : DirichletLZerosOnLine)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ (Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n),
      (((Fintype.piFinset (fun _ : Fin 2 => A) ×ˢ Fintype.piFinset (fun _ : Fin 2 => A)).filter
        (fun t => ∑ i, t.1 i = ∑ i, t.2 i)).card : ℝ) ≥
        (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) := by
  simpa only [Goldbach.sumFailures, Goldbach.energy] using
    Goldbach.goldbach_energy_two_twenty_nine_225ths H ε hε

theorem goldbach_small_energy_twenty_nine_225ths (H : DirichletLZerosOnLine)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ (Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n),
      ∀ κ : ℝ, 0 ≤ κ →
        (((Fintype.piFinset (fun _ : Fin k => A) ×ˢ Fintype.piFinset (fun _ : Fin k => A)).filter
          (fun t => ∑ i, t.1 i = ∑ i, t.2 i)).card : ℝ) ≤ κ * (A.card : ℝ) ^ k →
        (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((29 / 225 : ℝ) + ε) := by
  simpa only [Goldbach.sumFailures, Goldbach.energy] using
    Goldbach.goldbach_small_energy_twenty_nine_225ths H k hk ε hε

theorem goldbach_few_pairs_eighty_three_641sts (H : DirichletLZerosOnLine)
    (θ : ℝ) (hθ : (83 / 641 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter (fun n => Even n ∧
        (((Icc 1 n).filter (fun p : ℕ => p.Prime ∧ Nat.Prime (n - p))).card : ℝ) <
          (1 / 768000 : ℝ) * (n : ℝ) / Real.log n ^ 2)).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨C, hC, hbound⟩ := Goldbach.goldbach_few_pairs_eighty_three_641sts H θ hθ
  refine ⟨C, hC, fun X hX => ?_⟩
  convert hbound X hX using 3
  ext n
  simp only [mem_filter]
  rfl

theorem goldbach_many_representations_third (H : DirichletLZerosOnLine)
    (θ : ℝ) (hθ : (1 / 3 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter (fun n => Even n ∧
        (((Icc 1 n).filter (fun p : ℕ => p.Prime ∧ Nat.Prime (n - p))).card : ℝ) <
          (n : ℝ) / (4 * Real.log n ^ 2))).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨C, hC, hbound⟩ := Goldbach.goldbach_many_representations_third H θ hθ
  refine ⟨C, hC, fun X hX => ?_⟩
  convert hbound X hX using 3
  ext n
  simp only [mem_filter]
  rfl

theorem goldbach_asymptotic_third (H : DirichletLZerosOnLine)
    (θ : ℝ) (hθ : (1 / 3 : ℝ) < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter (fun n =>
        (X : ℝ) ^ (1 - δ) <
          |(∑ k ∈ Icc 1 (n - 1),
              ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k)) -
            (n : ℝ) * ∑ q ∈ Icc 1 ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊,
              ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
                ((∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) /
                (Nat.totient q : ℝ) ^ 2|)).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨δ, hδ, C, hC, hbound⟩ := Goldbach.goldbach_asymptotic_third H θ hθ
  refine ⟨δ, hδ, C, hC, fun X hX => ?_⟩
  convert hbound X hX using 3
  ext n
  simp only [mem_filter]
  rfl

end Goldbach.Canonical
