import Mathlib

namespace Conjectures.Cuts.Taskba08b6dca0a142e1c1cb3d6e_aux

/-- A map from `Fin 4` into a finset of at most three values cannot be injective. -/
lemma not_injective_of_card_le_three {s : Finset ℕ} (hs : s.card ≤ 3) {f : Fin 4 → ℕ}
    (hf : ∀ i, f i ∈ s) : ¬ Function.Injective f := by
  intro hinj
  have hle : (Finset.univ : Finset (Fin 4)).card ≤ s.card := by
    calc (Finset.univ : Finset (Fin 4)).card
        = (Finset.univ.image f).card :=
            (Finset.card_image_of_injective Finset.univ hinj).symm
      _ ≤ s.card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hf i))
  have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  omega

end Conjectures.Cuts.Taskba08b6dca0a142e1c1cb3d6e_aux

theorem Conjectures.Cuts.Taskba08b6dca0a142e1c1cb3d6e :
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∀ (x5 : ℝ),           (0 : ℝ) < x5 →             ∀ (x7 : ℕ),               (2 : ℕ) ≤ x7 →                 x7 < (4 : ℕ) →                   ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7,                     have x12 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (4 : ℕ)) => x10;                     have x13 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (4 : ℕ) → ℕ) => ∑ x14 : Fin (4 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                     have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 x15.1 ≠ x14.2 x15.2};                     have x15 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x15 ∈ x14 | ∀ (x16 x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x16.1 ≠ x16.2 → x17.1 ≠ x17.2 → x15.1 x16.1 + x15.1 x16.2 ≠ x15.2 x17.1 + x15.2 x17.2 ∧ x15.1 x16.1 ^ (2 : ℕ) + x15.1 x16.2 ^ (2 : ℕ) ≠ x15.2 x17.1 ^ (2 : ℕ) + x15.2 x17.2 ^ (2 : ℕ)};                     let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => if x1.natDegree = (3 : ℕ) then ¬Function.Injective x16.1 ∨ ¬Function.Injective x16.2 else ¬Function.Injective x16.1 ∧ ¬Function.Injective x16.2;                     ↑{x17 ∈ x15 | ¬x16 x17}.card ≤ x5 * ↑x7 ^ x3 * ↑x10.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  intro x1 _ x3 _ x5 hx5 x7 hx7 hx7' x10 hx10
  dsimp only
  have hcard : x10.card ≤ 3 := by
    calc x10.card ≤ (Finset.Icc (1 : ℕ) x7).card := Finset.card_le_card hx10
      _ = x7 := by rw [Nat.card_Icc]; omega
      _ ≤ 3 := by omega
  have hx7pos : (0 : ℝ) < (x7 : ℝ) := by exact_mod_cast (by omega : 0 < x7)
  refine le_trans (b := ((0 : ℕ) : ℝ)) ?_ ?_
  · refine Nat.cast_le.mpr ?_
    refine Nat.le_zero.mpr ?_
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp15, hnot⟩ := hp
    rw [Finset.mem_filter] at hp15
    obtain ⟨hp14, -⟩ := hp15
    rw [Finset.mem_filter] at hp14
    obtain ⟨hp12, -⟩ := hp14
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp12
    have hm1 : ∀ i, p.1 i ∈ x10 := Fintype.mem_piFinset.mp h1
    have hm2 : ∀ i, p.2 i ∈ x10 := Fintype.mem_piFinset.mp h2
    have n1 : ¬ Function.Injective p.1 :=
      Conjectures.Cuts.Taskba08b6dca0a142e1c1cb3d6e_aux.not_injective_of_card_le_three hcard hm1
    have n2 : ¬ Function.Injective p.2 :=
      Conjectures.Cuts.Taskba08b6dca0a142e1c1cb3d6e_aux.not_injective_of_card_le_three hcard hm2
    by_cases h : x1.natDegree = 3
    · simp only [h, reduceIte] at hnot
      exact hnot (Or.inl n1)
    · simp only [h, reduceIte] at hnot
      exact hnot ⟨n1, n2⟩
  · simp only [Nat.cast_zero]
    positivity
