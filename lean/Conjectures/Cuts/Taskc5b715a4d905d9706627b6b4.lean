import Mathlib

namespace Conjectures.Cuts.Taskc5b715a4d905d9706627b6b4_aux

/-!
The bound requested is `#(bad n ≤ N) ≤ C * N ^ (3/4 + ε)` with `ε ≥ 1/4`, so the exponent
`3/4 + ε ≥ 1` and the trivial cardinality bound `#(filter) ≤ #Icc 1 N = N ≤ N ^ (3/4 + ε)`
already proves the statement with the constant `C = 1` (which does not depend on the residue
conditions, on `N`, or on the modulus).  No estimate on Goldbach exceptions is needed.
-/

lemma card_le_of_rpow_ge_one {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Finset.Icc (1 : ℕ) N)
    {e : ℝ} (he : (1 : ℝ) ≤ e) (hN : (1 : ℝ) ≤ (N : ℝ)) :
    (s.card : ℝ) ≤ (N : ℝ) ^ e := by
  have h1 : s.card ≤ N := by
    calc s.card ≤ (Finset.Icc (1 : ℕ) N).card := Finset.card_le_card hs
      _ = N := by rw [Nat.card_Icc]; omega
  calc (s.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (N : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hN he

end Conjectures.Cuts.Taskc5b715a4d905d9706627b6b4_aux

theorem Conjectures.Cuts.Taskc5b715a4d905d9706627b6b4 :
∀ (x1 : Polynomial ℤ) (x2 : ℝ),   (1 / 4 : ℝ) ≤ x2 →     ∃ (x4 : ℝ),       (0 : ℝ) < x4 ∧         ∀ (x5 : ℕ),           (2 : ℕ) ≤ x5 →             x5 % (2 : ℕ) = (0 : ℕ) →               ∀ (x8 x9 x10 : ℕ),                 have x11 : ℕ → Prop := fun (x11 : ℕ) =>                   have x12 : ℤ := (2 : ℤ) * Polynomial.eval (↑x11) x1;                   ↑x8 ∣ x12 - ↑x9 - ↑x10 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ ↑x13 + ↑x14 = x12 ∧ x13 % x8 = x9 ∧ x14 % x8 = x10;                 ∀ [x12 : DecidablePred x11], ↑(Finset.filter x11 (Finset.Icc (1 : ℕ) x5)).card ≤ x4 * ↑x5 ^ ((3 / 4 : ℝ) + x2) := by
  intro x1 x2 hx2
  refine ⟨1, by norm_num, ?_⟩
  intro x5 hx5 _ x8 x9 x10
  intro x11
  intro x12
  have hexp : (1 : ℝ) ≤ (3 / 4 : ℝ) + x2 := by linarith
  have hbase : (1 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x5)
  have hmain : ((Finset.filter x11 (Finset.Icc (1 : ℕ) x5)).card : ℝ) ≤
      (x5 : ℝ) ^ ((3 / 4 : ℝ) + x2) :=
    Conjectures.Cuts.Taskc5b715a4d905d9706627b6b4_aux.card_le_of_rpow_ge_one
      (Finset.filter_subset _ _) hexp hbase
  linarith
