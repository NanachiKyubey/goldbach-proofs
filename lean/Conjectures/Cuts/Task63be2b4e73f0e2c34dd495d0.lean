import Mathlib

/-!
# Cut `L-goldbach-cut-63be2b4e73f0e2c34dd495d0` (large-epsilon range, `1/2 < ε ≤ 1`)

Here the exponent `5/8 + ε` exceeds `9/8 > 1`, so the counting bound is trivial: the counted set
is contained in `Icc 1 x9`, whose cardinality is at most `x9`, and for `x9 ≥ 2` and any
exponent `e ≥ 1` we have `x9 ≤ x9 ^ e`.  Hence the witness `x8 = 1` works uniformly in `x9`
(and no property of the cubic polynomial `x1` is needed beyond the unused hypotheses).
-/

namespace Conjectures.Cuts.Task63be2b4e73f0e2c34dd495d0_aux

private lemma ncard_le_of_subset_Icc {x9 : ℕ} (hx9 : 1 ≤ x9) (s : Set ℕ)
    (hsub : s ⊆ Set.Icc (1 : ℕ) x9) : s.ncard ≤ x9 := by
  have h1 := Set.ncard_le_ncard hsub (Set.finite_Icc 1 x9)
  rw [Set.ncard_Icc_nat] at h1
  omega

end Conjectures.Cuts.Task63be2b4e73f0e2c34dd495d0_aux

theorem Conjectures.Cuts.Task63be2b4e73f0e2c34dd495d0 :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (1 : ℝ) →             ¬x4 ≤ (1 / 2 : ℝ) →               ∃ (x8 : ℝ),                 (0 : ℝ) < x8 ∧                   ∀ (x9 : ℕ),                     (2 : ℕ) ≤ x9 →                       have x11 : ℕ → Prop := fun (x11 : ℕ) =>                         have x12 : ℤ := (2 : ℤ) * Polynomial.eval (↑x11 : ℤ) x1;                         ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ (↑x13 : ℤ) + (↑x14 : ℤ) = x12 ∧ |(↑x13 : ℤ) - (↑x14 : ℤ)| ^ (3 : ℕ) ≤ x12 ^ (2 : ℕ);                       (↑{x12 : ℕ | x12 ∈ Finset.Icc (1 : ℕ) x9 ∧ x11 x12}.ncard : ℝ) ≤ x8 * (↑x9 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by
  intro x1 _ _ x4 _ _ hx4
  refine ⟨1, by norm_num, ?_⟩
  intro x9 hx9
  dsimp only
  have hexp : (1 : ℝ) ≤ (5 / 8 : ℝ) + x4 := by linarith
  have hpow : (x9 : ℝ) ≤ (x9 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by
    have hbase : (1 : ℝ) ≤ (x9 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x9)
    simpa using Real.rpow_le_rpow_of_exponent_le hbase hexp
  refine le_trans (b := (x9 : ℝ)) ?_ ?_
  · refine Nat.cast_le.mpr ?_
    exact Conjectures.Cuts.Task63be2b4e73f0e2c34dd495d0_aux.ncard_le_of_subset_Icc (by omega) _
      (fun x12 hx12 => Finset.mem_Icc.mp hx12.1)
  · linarith
