import Mathlib

theorem Conjectures.Cuts.Task7e65374e3ce59b949871c03f : (∀ (x1 x2 x3 x4 : ℕ) (x5 : Matrix (Fin x1) (Fin x2) ℝ) (x6 : Finset (Fin x1)) (x7 : Finset (Fin x2)) (x8 : Fin x3 → Fin x2 → ℝ) (x9 : Fin x1 → Fin x3), (0 : ℕ) < x3 → (∀ (x11 : Fin x3), ∀ x12 ∈ x7, x8 x11 x12 = (0 : ℝ) ∨ x8 x11 x12 = (1 : ℝ)) → (∀ x12 ∈ x6, (2 : ℕ) * x4 * {x14 ∈ x7 | x5 x12 x14 ≠ x8 (x9 x12) x14}.card ≤ x7.card) → ∃ (x13 : Finset (Fin x1)) (x14 : Finset (Fin x2)) (x15 : ℝ), x13 ⊆ x6 ∧ x14 ⊆ x7 ∧ (x15 = (0 : ℝ) ∨ x15 = (1 : ℝ)) ∧ x4 * {x16 ∈ x13.product x14 | x5 x16.1 x16.2 ≠ x15}.card ≤ x13.card * x14.card ∧ x6.card * x7.card ≤ (2 : ℕ) * x3 * (x13.card * x14.card)) := by
  classical
  intro m n k d M R D centre label hk hCentre hError
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, hmax⟩ := (Finset.univ : Finset (Fin k)).exists_max_image
    (fun a => (R.filter (fun i => label i = a)).card) hne
  let A := R.filter (fun i => label i = a)
  have hAR : A ⊆ R := Finset.filter_subset _ _
  have hA : R.card ≤ k * A.card := by
    calc
      R.card = ∑ a : Fin k, (R.filter (fun i => label i = a)).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro i _
        exact Finset.mem_univ _
      _ ≤ ∑ _a : Fin k, A.card := Finset.sum_le_sum hmax
      _ = k * A.card := by simp
  let B₀ := D.filter (fun j => centre a j = 0)
  let B₁ := D.filter (fun j => centre a j ≠ 0)
  have hsum : B₀.card + B₁.card = D.card := by
    exact Finset.card_filter_add_card_filter_not (s := D) (fun j => centre a j = 0)
  obtain ⟨B, v, hBD, hv, hSame, hHalf⟩ :
      ∃ (B : Finset (Fin n)) (v : ℝ), B ⊆ D ∧ (v = 0 ∨ v = 1) ∧
        (∀ j ∈ B, centre a j = v) ∧ D.card ≤ 2 * B.card := by
    by_cases hzero : D.card ≤ 2 * B₀.card
    · refine ⟨B₀, 0, Finset.filter_subset _ _, Or.inl rfl, ?_, hzero⟩
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    · refine ⟨B₁, 1, Finset.filter_subset _ _, Or.inr rfl, ?_, by omega⟩
      intro j hj
      obtain ⟨hjD, hjne⟩ := Finset.mem_filter.mp hj
      exact (hCentre a j hjD).resolve_left hjne
  let errors := ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)).card
  have hEsum : errors = ∑ i ∈ A, (B.filter (fun j => M i j ≠ v)).card := by
    dsimp only [errors]
    rw [Finset.product_eq_sprod, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.card_filter]
  have hRow : ∀ i ∈ A, 2 * d * (B.filter (fun j => M i j ≠ v)).card ≤ D.card := by
    intro i hi
    have hlabel : label i = a := (Finset.mem_filter.mp hi).2
    have hsub : B.filter (fun j => M i j ≠ v) ⊆
        D.filter (fun j => M i j ≠ centre (label i) j) := by
      intro j hj
      obtain ⟨hjB, hjne⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hBD hjB, ?_⟩
      rwa [hlabel, hSame j hjB]
    exact (Nat.mul_le_mul_left (2 * d) (Finset.card_le_card hsub)).trans (hError i (hAR hi))
  have hTotal : 2 * d * errors ≤ A.card * D.card := by
    rw [hEsum, Finset.mul_sum]
    calc
      (∑ i ∈ A, 2 * d * (B.filter (fun j => M i j ≠ v)).card)
          ≤ ∑ _i ∈ A, D.card := Finset.sum_le_sum hRow
      _ = A.card * D.card := by simp
  refine ⟨A, B, v, hAR, hBD, hv, ?_, ?_⟩
  · change d * errors ≤ A.card * B.card
    have hTwice := Nat.mul_le_mul_left A.card hHalf
    nlinarith only [hTotal, hTwice]
  · calc
      R.card * D.card ≤ (k * A.card) * (2 * B.card) := Nat.mul_le_mul hA hHalf
      _ = 2 * k * (A.card * B.card) := by ring
