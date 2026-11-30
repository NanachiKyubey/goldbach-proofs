import Mathlib

namespace Conjectures.Cuts

namespace Task3fd0aad5ab60a15c630d6a73_aux

private lemma factor_nonneg (p : ℕ) (h : 2 ≤ p) : (0 : ℝ) ≤ 1 - 2 / (p : ℝ) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hle : (2 : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp]
    exact_mod_cast h
  linarith

private lemma volume_nonneg (n : ℕ) :
    (0 : ℝ) ≤ (↑(Finset.Icc ((n + 2) / 3) (2 * n / 3)).card : ℝ) * (↑n.totient : ℝ) / (↑n : ℝ) *
      ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc 2 n.sqrt) with ¬p ∣ n, ((1 : ℝ) - 2 / (p : ℝ)) := by
  refine mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg n)) ?_
  refine Finset.prod_nonneg (fun p hp => ?_)
  rw [Finset.mem_filter] at hp
  have h2 := Finset.mem_filter.mp hp.1
  have hIcc := Finset.mem_Icc.mp h2.1
  exact factor_nonneg p hIcc.1

end Task3fd0aad5ab60a15c630d6a73_aux

theorem Task3fd0aad5ab60a15c630d6a73 : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ¬(x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac) ∧ x17.minFac ≤ (x14 - x17).minFac}.card : ℝ) ≤ (157 / 4000 : ℝ) * x4 x14 := by
  refine (by
    intro x1 x2 x3 x4 x5 x6 x7 x8 x9 hx8 hx8lt hx9
    refine ⟨1, fun x14 h14 _ => ?_⟩
    have hS : {x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ¬(x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac) ∧ x17.minFac ≤ (x14 - x17).minFac} = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro u hu
      have hu7 : u ∈ x7 x14 x8 x9 := (Finset.mem_filter.mp hu).1
      have hle : u.minFac ≤ (x14 - u).minFac := (Finset.mem_filter.mp hu).2.2.2
      have hlt : (↑(x14 - u).minFac : ℝ) * (↑x14 : ℝ) ^ x9 < (↑u.minFac : ℝ) :=
        (Finset.mem_filter.mp hu7).2.2.2.2
      have h1 : (1 : ℝ) ≤ (↑x14 : ℝ) ^ x9 := Real.one_le_rpow (by exact_mod_cast h14) (le_of_lt hx9)
      have h2 : (0 : ℝ) ≤ (↑(x14 - u).minFac : ℝ) := Nat.cast_nonneg _
      have h3 : (↑(x14 - u).minFac : ℝ) ≤ (↑(x14 - u).minFac : ℝ) * (↑x14 : ℝ) ^ x9 := by
        nth_rewrite 1 [← mul_one (↑(x14 - u).minFac : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 h2
      have h4 : (↑u.minFac : ℝ) ≤ (↑(x14 - u).minFac : ℝ) := by exact_mod_cast hle
      linarith
    rw [hS, Finset.card_empty]
    simp only [Nat.cast_zero]
    have hv : (0 : ℝ) ≤ x4 x14 := Task3fd0aad5ab60a15c630d6a73_aux.volume_nonneg x14
    linarith)

end Conjectures.Cuts
