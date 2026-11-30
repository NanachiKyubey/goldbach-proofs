import Mathlib

theorem Conjectures.Cuts.Taskf1c1536ba53f2289ad256c6a : (have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∀ (x2 : ℕ),   Even x2 →     have x4 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x2);     {x5 : ℕ | x5 ∈ x4 ∧ x1 (2 : ℕ) x5}.ncard ≤ {x5 : ℕ | x5 ∈ x4 ∧ x1 (3 : ℕ) x5}.ncard + (1 : ℕ)) := by
  classical
  intro W N hN U
  let A := U.filter (W 2)
  let B := U.filter (W 3)
  have card_eq (P : ℕ → Prop) :
      ({n : ℕ | n ∈ U ∧ P n} : Set ℕ).ncard = (U.filter P).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp
  rw [card_eq, card_eq]
  change A.card ≤ B.card + 1
  have hshift : (A.erase (N-1)).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n+2)
    · intro n hn
      obtain ⟨hboundary, hA⟩ := Finset.mem_erase.mp hn
      obtain ⟨hU, p, e, hp, hrep⟩ := Finset.mem_filter.mp hA
      obtain ⟨hi, hodd⟩ := Finset.mem_filter.mp hU
      obtain ⟨hpos, hlt⟩ := Finset.mem_Ioo.mp hi
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        change n + 2 ∈ Finset.Ioo 0 N ∧ Odd (n + 2)
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨m, hm⟩ := hN
        exact ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, k+1, by omega⟩
      · refine ⟨p, Fin.cons 0 e, hp, ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Nat.zero_add, pow_one]
        omega
    · intro a _ b _ hab
      exact Nat.add_right_cancel hab
  have hbound := Finset.pred_card_le_card_erase (s := A) (a := N-1)
  omega
