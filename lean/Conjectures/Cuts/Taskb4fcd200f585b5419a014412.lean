import Mathlib

/-- Multi-layer weighted-point counting: pairwise disjoint interiors charge every
site at most once, so `17 * q` is at most the total weight.
Adapted from Conjectures.SquarePacking.SeventeenWeightedBridge4661. -/
theorem Conjectures.Cuts.Taskb4fcd200f585b5419a014412 :
    let x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 : ℕ) (x3 : Fin x2 → ℕ) (x4 x5 : (x5 : Fin x2) → Fin (x3 x5) → ℚ) (x6 : (x6 : Fin x2) → Fin (x3 x6) → ℕ) (x7 : ℕ) (x8 x9 x10 x11 : Fin (17 : ℕ) → ℝ), (∀ (x12 : Fin (17 : ℕ)), x10 x12 ^ (2 : ℕ) + x11 x12 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10 x12| + |x11 x12| ≤ (2 : ℝ) * x8 x12 ∧ |x10 x12| + |x11 x12| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x8 x12) ∧ |x10 x12| + |x11 x12| ≤ (2 : ℝ) * x9 x12 ∧ |x10 x12| + |x11 x12| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x9 x12)) → (∀ (x13 x14 : Fin (17 : ℕ)), x13 ≠ x14 → ∀ (x16 x17 : ℝ), x1 (x8 x13) (x9 x13) (x10 x13) (x11 x13) x16 x17 → ¬x1 (x8 x14) (x9 x14) (x10 x14) (x11 x14) x16 x17) → (∀ (x14 : Fin (17 : ℕ)), x7 ≤ ∑ x15 : Fin x2, ∑ x16 : Fin (x3 x15), if x1 (x8 x14) (x9 x14) (x10 x14) (x11 x14) ↑(x4 x15 x16) ↑(x5 x15 x16) then x6 x15 x16 else (0 : ℕ)) → (17 : ℕ) * x7 ≤ ∑ x15 : Fin x2, ∑ x16 : Fin (x3 x15), x6 x15 x16 := by
  dsimp only
  intro x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 _hbox hdisj hq
  let ins : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (a b c d e f : ℝ) =>
    |c * (e - a) + d * (f - b)| < (1 / 2 : ℝ) ∧ |-d * (e - a) + c * (f - b)| < (1 / 2 : ℝ)
  have hq' : ∀ (i : Fin 17), x7 ≤ ∑ j : Fin x2, ∑ l : Fin (x3 j),
      (if ins (x8 i) (x9 i) (x10 i) (x11 i) ((x4 j l : ℚ) : ℝ) ((x5 j l : ℚ) : ℝ) then x6 j l else 0) := hq
  have hdisj' : ∀ (i i' : Fin 17), i ≠ i' → ∀ (X Y : ℝ),
      ins (x8 i) (x9 i) (x10 i) (x11 i) X Y → ¬ ins (x8 i') (x9 i') (x10 i') (x11 i') X Y := hdisj
  -- each site is charged by at most one of the 17 squares
  have key : ∀ (j : Fin x2) (l : Fin (x3 j)),
      (∑ i : Fin 17, (if ins (x8 i) (x9 i) (x10 i) (x11 i) ((x4 j l : ℚ) : ℝ) ((x5 j l : ℚ) : ℝ) then x6 j l else 0)) ≤ x6 j l := by
    intro j l
    by_cases hex : ∃ i : Fin 17, ins (x8 i) (x9 i) (x10 i) (x11 i) ((x4 j l : ℚ) : ℝ) ((x5 j l : ℚ) : ℝ)
    · obtain ⟨i0, h0⟩ := hex
      rw [Finset.sum_eq_single i0]
      · simp [h0]
      · intro i _ hne
        have hCi : ¬ ins (x8 i) (x9 i) (x10 i) (x11 i) ((x4 j l : ℚ) : ℝ) ((x5 j l : ℚ) : ℝ) :=
          fun h => hdisj' i i0 hne _ _ h h0
        simp [hCi]
      · intro hmem
        exact absurd (Finset.mem_univ i0) hmem
    · have hex' : ∀ i : Fin 17, ¬ ins (x8 i) (x9 i) (x10 i) (x11 i) ((x4 j l : ℚ) : ℝ) ((x5 j l : ℚ) : ℝ) :=
        fun i h => hex ⟨i, h⟩
      rw [Finset.sum_eq_zero (fun i _ => by simp [hex' i])]
      exact Nat.zero_le _
  calc (17 : ℕ) * x7 = ∑ _i : Fin 17, x7 := by simp
    _ ≤ ∑ i : Fin 17, ∑ j : Fin x2, ∑ l : Fin (x3 j),
          (if ins (x8 i) (x9 i) (x10 i) (x11 i) ((x4 j l : ℚ) : ℝ) ((x5 j l : ℚ) : ℝ) then x6 j l else 0) :=
        Finset.sum_le_sum fun i _ => hq' i
    _ = ∑ j : Fin x2, ∑ i : Fin 17, ∑ l : Fin (x3 j),
          (if ins (x8 i) (x9 i) (x10 i) (x11 i) ((x4 j l : ℚ) : ℝ) ((x5 j l : ℚ) : ℝ) then x6 j l else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ j : Fin x2, ∑ l : Fin (x3 j), ∑ i : Fin 17,
          (if ins (x8 i) (x9 i) (x10 i) (x11 i) ((x4 j l : ℚ) : ℝ) ((x5 j l : ℚ) : ℝ) then x6 j l else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ j : Fin x2, ∑ l : Fin (x3 j), x6 j l :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => key j l
