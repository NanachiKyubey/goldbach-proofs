import Conjectures.Cuts.Taskaeaa283e3e34589695c81ce9
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

private theorem remaining_pair_eq (f g : Fin 3 → ℤ) (i j : Fin 3)
    (hcommon : f i = g j) (htotal : (∑ k, f k) = ∑ k, g k) :
    f (i.succAbove 0) + f (i.succAbove 1) = g (j.succAbove 0) + g (j.succAbove 1) := by
  rw [Fin.sum_univ_succAbove f i, Fin.sum_univ_succAbove g j, hcommon] at htotal
  simpa only [Fin.sum_univ_two] using add_left_cancel htotal

theorem Conjectures.Cuts.Task73875f792e741eb0d86259ec : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12);                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x13 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2};                   ↑{x14 ∈ x13 | ∃ (x15 : Fin (3 : ℕ)) (x16 : Fin (3 : ℕ)), x14.1 x15 = x14.2 x16}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  classical
  intro P hdegree ε hε
  obtain ⟨C, hC, hbound⟩ := GoldbachTriplePairProof.triple_pair_match_bound P hdegree ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA evalSum ordinarySum pairs collisions
  let embed : (Fin 3 → ↥A) × (Fin 3 → ↥A) → (Fin 3 → ℕ) × (Fin 3 → ℕ) :=
    fun z => (fun i => (z.1 i : ℕ), fun i => (z.2 i : ℕ))
  refine le_trans ?_ (hbound M hM A hA)
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn embed ?_ ?_
  · intro z hz
    obtain ⟨hz, i, j, hshared⟩ := Finset.mem_filter.mp hz
    have htotal := (Finset.mem_filter.mp hz).2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr (fun k => (z.1 k).2),
        Fintype.mem_piFinset.mpr (fun k => (z.2 k).2)⟩, htotal, ?_⟩
    refine ⟨(i.succAbove 0, i.succAbove 1), (j.succAbove 0, j.succAbove 1), ?_, ?_, ?_⟩
    · exact fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)
    · exact fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)
    · -- Cancel the common value from the equal sums of all three polynomial evaluations.
      have hc := congrArg (fun x : ↥A => P.eval ((x : ℕ) : ℤ)) hshared
      exact Or.inr (Or.inr (Or.inr (Or.inr (remaining_pair_eq
        (fun k => P.eval ((z.1 k : ℕ) : ℤ)) (fun k => P.eval ((z.2 k : ℕ) : ℤ))
        i j hc htotal))))
  · intro x _ y _ hxy
    exact Prod.ext
      (funext fun k => Subtype.val_injective (congrFun (congrArg Prod.fst hxy) k))
      (funext fun k => Subtype.val_injective (congrFun (congrArg Prod.snd hxy) k))
