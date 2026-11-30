import Mathlib

theorem Conjectures.Cuts.Taske8d93887a37b49f2f1b70bf4 :
∀ (x1 x2 : ℕ) (x3 : Finset ((Fin x1 × Fin (4 : ℕ)) × Fin x1 × Fin (4 : ℕ))), (∀ x4 ⊆ x3, (∀ x6 ∈ x4, ∀ x8 ∈ x4, x6.1 = x8.1 ∨ x6.2 = x8.2 → x6 = x8) → x4.card ≤ x2) → ∃ (x5 : Finset (Fin x1 × Fin (4 : ℕ))) (x6 : Finset (Fin x1 × Fin (4 : ℕ))), x5.card + x6.card ≤ x2 ∧ ∀ x7 ∈ x3, x7.1 ∈ x5 ∨ x7.2 ∈ x6 := by
  classical
  intro p k E bound
  let V := Fin p × Fin 4
  let U : Finset V := Finset.univ
  let N (x : V) := U.filter (fun y => (x,y) ∈ E)
  by_contra noCover
  have tooLarge (s : Finset V) : k < (U \ s).card + (s.biUnion N).card := by
    by_contra! small
    apply noCover
    refine ⟨U \ s, s.biUnion N, small, ?_⟩
    intro e he
    by_cases hx : e.1 ∈ s
    · right
      apply Finset.mem_biUnion.mpr
      exact ⟨e.1, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
  have hk : k < U.card := by simpa using tooLarge ∅
  let d := U.card - (k+1)
  let F (x : V) : Finset (V ⊕ Fin d) := (N x).disjSum Finset.univ
  have hall (s : Finset V) : s.card ≤ (s.biUnion F).card := by
    by_cases hs : s.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hs
      have sub : (s.biUnion N).disjSum (Finset.univ : Finset (Fin d)) ⊆ s.biUnion F := by
        intro y hy
        cases y with
        | inl z =>
          obtain ⟨x, hxs, hz⟩ := Finset.mem_biUnion.mp (Finset.inl_mem_disjSum.mp hy)
          exact Finset.mem_biUnion.mpr ⟨x, hxs, Finset.inl_mem_disjSum.mpr hz⟩
        | inr z =>
          exact Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩
      have hc := Finset.card_le_card sub
      simp only [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at hc
      have inc : s ⊆ U := Finset.subset_univ _
      have sz := Finset.card_le_card inc
      have t := tooLarge s
      rw [Finset.card_sdiff_of_subset inc] at t
      dsimp [d] at hc
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  let M := E.filter (fun e => f e.1 = Sum.inl e.2)
  have hm : M.card ≤ k := by
    apply bound M (Finset.filter_subset _ _)
    intro e he a ha h
    have h₁ := (Finset.mem_filter.mp he).2
    have h₂ := (Finset.mem_filter.mp ha).2
    change f e.1 = Sum.inl e.2 at h₁
    change f a.1 = Sum.inl a.2 at h₂
    rcases h with hx | hy
    · exact Prod.ext hx (Sum.inl.inj (h₁.symm.trans ((congrArg f hx).trans h₂)))
    · exact Prod.ext (hf (h₁.trans ((congrArg Sum.inl hy).trans h₂.symm))) hy
  have sub : U.image f ⊆ (M.image Prod.snd).disjSum (Finset.univ : Finset (Fin d)) := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    cases hfx : f x with
    | inr z => exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
    | inl y =>
      have hchoice := hmem x
      rw [hfx] at hchoice
      have hy : y ∈ N x := Finset.inl_mem_disjSum.mp hchoice
      apply Finset.inl_mem_disjSum.mpr
      apply Finset.mem_image.mpr
      exact ⟨(x,y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, hfx⟩, rfl⟩
  have hsize := Finset.card_le_card sub
  rw [Finset.card_image_of_injective U hf, Finset.card_disjSum] at hsize
  simp only [Finset.card_univ, Fintype.card_fin] at hsize
  have hproj : (M.image Prod.snd).card ≤ M.card := Finset.card_image_le
  dsimp [d] at hsize
  omega
