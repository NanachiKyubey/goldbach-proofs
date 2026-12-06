import Goldbach.ClassicalForm
import Goldbach.EnergyKDefs
import Goldbach.LinnikDefs
import Goldbach.ParityDefs

namespace Goldbach.Canonical

open Finset Linnik
open scoped BigOperators Classical

theorem dirichletZerosOnLine_unfold :
    DirichletLZerosOnLine =
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :=
  rfl

private theorem small_goldbach_witnesses :
    ∀ k : Fin 49, ∃ p : Fin 20,
      p.val.Prime ∧ (4 + 2 * k.val - p.val).Prime := by
  decide

theorem classicalFailures_100 : Goldbach.classicalFailures 100 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hrange, ⟨k, hk⟩, hfail⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn₄, hn₁₀₀⟩ := Finset.mem_Icc.mp hrange
  let i : Fin 49 := ⟨k - 2, by omega⟩
  obtain ⟨p, hp, hq⟩ := small_goldbach_witnesses i
  have heq : 4 + 2 * i.val = n := by dsimp [i]; omega
  rw [heq] at hq
  have hle : p.val ≤ n := by
    by_contra! h
    have hzero : n - p.val = 0 := by omega
    exact Nat.not_prime_zero (hzero ▸ hq)
  exact hfail ⟨p.val, n - p.val, hp, hq, by omega⟩

theorem mem_sumFailures_spec (X n : ℕ) :
    n ∈ Goldbach.sumFailures X ↔
      (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  simp only [Goldbach.sumFailures, Finset.mem_filter, Finset.mem_Icc]

theorem two_point_energy : Goldbach.energy 2 {1, 3} = 6 := by
  decide

theorem primePairs_10 : Goldbach.primePairs 10 = 3 := by
  decide

theorem four_powers_at_14 :
    ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ, p.Prime ∧ q.Prime ∧
      1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
      p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ = 14 := by
  exact ⟨3, 3, 1, 1, 1, 1, by decide⟩

theorem linnik_power_tuple_at_14 :
    Linnik.powSum (fun _ : Fin 4 => (0 : Fin 1)) = 8 := by
  decide

theorem parity_pair_count_14 : Goldbach.Parity.pairCount 14 = 1 := by
  decide

end Goldbach.Canonical
