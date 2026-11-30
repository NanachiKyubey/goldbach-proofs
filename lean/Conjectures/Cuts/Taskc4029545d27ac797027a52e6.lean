import Mathlib

-- Task: the range 3/8 <= eps <= 1, where the frozen bound is trivial:
-- the exceptional set has at most N elements, and N <= N^(5/8+eps) once eps >= 3/8.

set_option maxHeartbeats 400000 in
theorem Conjectures.Cuts.Taskc4029545d27ac797027a52e6 :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           (3 / 8 : ℝ) ≤ x4 →             x4 ≤ (1 : ℝ) →               ∃ (x8 : ℝ),                 (0 : ℝ) < x8 ∧                   ∀ (x9 : ℕ),                     (2 : ℕ) ≤ x9 →                       have x11 : ℕ → Prop := fun (x11 : ℕ) =>                         have x12 : ℤ := (2 : ℤ) * Polynomial.eval (↑x11 : ℤ) x1;                         ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ (↑x13 : ℤ) + (↑x14 : ℤ) = x12 ∧ |(↑x13 : ℤ) - (↑x14 : ℤ)| ^ (3 : ℕ) ≤ x12 ^ (2 : ℕ);                       (↑{x12 : ℕ | x12 ∈ Finset.Icc (1 : ℕ) x9 ∧ x11 x12}.ncard : ℝ) ≤ x8 * (↑x9 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by
  intro P hdeg hlead ε hε hεlo hεhi
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro N hN
  have hbound : ∀ (p : ℕ → Prop), Set.ncard {n : ℕ | n ∈ Finset.Icc 1 N ∧ p n} ≤ N := by
    intro p
    have hsub : {n : ℕ | n ∈ Finset.Icc 1 N ∧ p n} ⊆ (↑(Finset.Icc 1 N) : Set ℕ) :=
      fun n hn => hn.1
    calc Set.ncard {n : ℕ | n ∈ Finset.Icc 1 N ∧ p n}
        ≤ Set.ncard (↑(Finset.Icc 1 N) : Set ℕ) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc 1 N).card := Set.ncard_coe_finset _
      _ = N := by simp
  have hcard : Set.ncard {n : ℕ | n ∈ Finset.Icc 1 N ∧
      (fun n : ℕ => let m := 2 * P.eval (n : ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ m ^ 2) n} ≤ N :=
    hbound (fun n : ℕ => let m := 2 * P.eval (n : ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ m ^ 2)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 1 ≤ N by omega)
  have hexp : (1 : ℝ) ≤ (5 : ℝ) / 8 + ε := by
    linarith
  calc (↑(Set.ncard {n : ℕ | n ∈ Finset.Icc 1 N ∧
        (fun n : ℕ => let m := 2 * P.eval (n : ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ m ^ 2) n}) : ℝ)
      ≤ (N : ℝ) := by exact_mod_cast hcard
    _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (N : ℝ) ^ ((5 : ℝ) / 8 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hexp
    _ = (1 : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 8 + ε) := (one_mul _).symm
