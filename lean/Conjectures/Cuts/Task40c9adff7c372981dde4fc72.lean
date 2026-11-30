import Mathlib

theorem Conjectures.Cuts.Task40c9adff7c372981dde4fc72 : (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),   (∀ (x4 : Fin x1) (x5 : Fin x2), x3 x4 x5 = (0 : ℝ) ∨ x3 x4 x5 = (1 : ℝ)) →     ∀ (x5 : ℝ),       x5 = (0 : ℝ) ∨ x5 = (1 : ℝ) →         ∀ (x7 : ℕ),           have x8 : Finset (Fin x1) → Finset (Fin x2) := fun (x8 : Finset (Fin x1)) => {x9 : Fin x2 | ∀ x10 ∈ x8, x3 x10 x9 = x5};           have x9 : Fin x2 → Finset (Fin x1) := fun (x9 : Fin x2) => {x10 : Fin x1 | x3 x10 x9 = x5};           ∑ x10 ∈ Finset.powersetCard x7 Finset.univ, (x8 x10).card = ∑ x10 : Fin x2, (x9 x10).card.choose x7) := by
  intro x1 x2 M hM x5 hx5 x7
  set R : Fin x2 → Finset (Fin x1) := fun j => Finset.univ.filter (fun i => M i j = x5) with hR
  have hstep : ∀ S : Finset (Fin x1),
      (Finset.univ.filter (fun j => ∀ i ∈ S, M i j = x5)).card
        = ∑ j : Fin x2, (if (∀ i ∈ S, M i j = x5) then (1 : ℕ) else 0) := by
    intro S
    rw [Finset.card_filter]
  calc
    (∑ S ∈ Finset.powersetCard x7 (Finset.univ : Finset (Fin x1)),
        (Finset.univ.filter (fun j => ∀ i ∈ S, M i j = x5)).card)
        = ∑ S ∈ Finset.powersetCard x7 (Finset.univ : Finset (Fin x1)),
            ∑ j : Fin x2, (if (∀ i ∈ S, M i j = x5) then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro S _
          exact hstep S
    _ = ∑ j : Fin x2, ∑ S ∈ Finset.powersetCard x7 (Finset.univ : Finset (Fin x1)),
            (if (∀ i ∈ S, M i j = x5) then (1 : ℕ) else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin x2, (R j).card.choose x7 := by
          apply Finset.sum_congr rfl
          intro j _
          have hfilter : (Finset.powersetCard x7 (Finset.univ : Finset (Fin x1))).filter
                (fun S => ∀ i ∈ S, M i j = x5) = Finset.powersetCard x7 (R j) := by
            ext S
            constructor
            · intro hS
              rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
              obtain ⟨⟨-, hcard⟩, hall⟩ := hS
              rw [Finset.mem_powersetCard]
              refine ⟨?_, hcard⟩
              intro i hi
              rw [hR, Finset.mem_filter]
              exact ⟨Finset.mem_univ i, hall i hi⟩
            · intro hS
              rw [Finset.mem_powersetCard] at hS
              obtain ⟨hsub, hcard⟩ := hS
              rw [Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨Finset.subset_univ S, hcard⟩, ?_⟩
              intro i hi
              have h1 := hsub hi
              rw [hR] at h1
              simpa using h1
          rw [← Finset.card_filter]
          rw [hfilter, Finset.card_powersetCard]
