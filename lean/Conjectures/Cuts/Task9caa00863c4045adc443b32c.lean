import Mathlib

theorem Conjectures.Cuts.Task9caa00863c4045adc443b32c : (∀ (x1 x2 x3 : ℕ) (x4 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x1 → (Set.range x4.row).ncard ≤ x3 → ∃ (x7 : Fin x1) (x8 : Finset (Fin x1)), (∀ (x9 : Fin x1), x9 ∈ x8 ↔ x4.row x9 = x4.row x7) ∧ (∀ (x9 : Fin x1), {x10 : Fin x1 | x4.row x10 = x4.row x9}.ncard ≤ x8.card) ∧ x1 ≤ x8.card * x3) := by
  intro m n K M hm hK
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨(⟨0, hm⟩ : Fin m), Finset.mem_univ _⟩
  set fiber : Fin m → Finset (Fin m) :=
    fun i => Finset.univ.filter (fun j => M.row j = M.row i) with hfiber
  obtain ⟨x7, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => (fiber i).card) hne
  refine ⟨x7, fiber x7, ?_, ?_, ?_⟩
  · intro i
    simp [hfiber]
  · intro i
    have hcoe : {j : Fin m | M.row j = M.row i} = ↑(fiber i) := by
      ext j
      simp [hfiber]
    rw [hcoe, Set.ncard_coe_finset]
    exact hmax i (Finset.mem_univ i)
  · have hsum := Finset.card_eq_sum_card_image M.row Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hle : ∀ v ∈ Finset.univ.image M.row,
        (Finset.univ.filter (fun j => M.row j = v)).card ≤ (fiber x7).card := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨i, -, rfl⟩ := hv
      exact hmax i (Finset.mem_univ i)
    have hK' : (Finset.univ.image M.row).card ≤ K := by
      have hrange : (Set.range M.row).ncard = (Finset.univ.image M.row).card := by
        rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      omega
    calc m = ∑ v ∈ Finset.univ.image M.row,
          (Finset.univ.filter (fun j => M.row j = v)).card := hsum
      _ ≤ (Finset.univ.image M.row).card • (fiber x7).card :=
          Finset.sum_le_card_nsmul _ _ _ hle
      _ = (Finset.univ.image M.row).card * (fiber x7).card := nsmul_eq_mul _ _
      _ ≤ K * (fiber x7).card := Nat.mul_le_mul_right _ hK'
      _ = (fiber x7).card * K := Nat.mul_comm _ _
