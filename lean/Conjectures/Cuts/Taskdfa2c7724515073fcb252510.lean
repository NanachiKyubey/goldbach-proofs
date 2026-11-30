import Mathlib

-- Initial segment of the core cubic balanced exceptional bound: here 2 <= N <= 10^12,
-- so card <= N and N <= 10^12 <= 10^12 * N^(5/8+eps) give the frozen bound.

set_option maxHeartbeats 400000 in
theorem Conjectures.Cuts.Taskdfa2c7724515073fcb252510 :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           x4 ≤ (3 / 8 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     x8 ≤ (10 : ℕ) ^ (12 : ℕ) →                       have x11 : ℕ → Prop := fun (x11 : ℕ) =>                         have x12 : ℤ := (2 : ℤ) * Polynomial.eval (↑x11 : ℤ) x1;                         ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ (↑x13 : ℤ) + (↑x14 : ℤ) = x12 ∧ |(↑x13 : ℤ) - (↑x14 : ℤ)| ^ (3 : ℕ) ≤ x12 ^ (2 : ℕ);                       (↑{x12 : ℕ | x12 ∈ Finset.Icc (1 : ℕ) x8 ∧ x11 x12}.ncard : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((5 / 8 : ℝ) + x4) := by
  intro P hdeg hlead eps heps heps38
  refine ⟨(10 : ℝ) ^ (12 : ℕ), by positivity, ?_⟩
  intro N hN hNle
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
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 1 ≤ N by omega)
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 8 + eps) :=
    Real.one_le_rpow h1N (by linarith)
  have hNleR : (N : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) := by
    exact_mod_cast hNle
  calc (↑(Set.ncard {n : ℕ | n ∈ Finset.Icc 1 N ∧
        (fun n : ℕ => let m := 2 * P.eval (n : ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ m ^ 2) n}) : ℝ)
      ≤ (N : ℝ) := by exact_mod_cast hcard
    _ ≤ (10 : ℝ) ^ (12 : ℕ) * (N : ℝ) ^ ((5 : ℝ) / 8 + eps) := by
        calc (N : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * 1 := by
              rw [mul_one]
              exact hNleR
          _ ≤ (10 : ℝ) ^ (12 : ℕ) * (N : ℝ) ^ ((5 : ℝ) / 8 + eps) :=
              mul_le_mul_of_nonneg_left hone (by positivity)
