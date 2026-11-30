import Mathlib

-- Split each sample into its points inside the prescribed set and its points outside.
theorem Conjectures.Cuts.Taske183315f67a99acbf611d2ca :
    ∀ (x1 x2 : Finset (ℕ × ℕ)) (x3 x4 : ℕ), x2 ⊆ x1 → x4 ≤ x3 → {x7 ∈ Finset.powersetCard x3 x1 | (x7 ∩ x2).card = x4}.card = x2.card.choose x4 * (x1.card - x2.card).choose (x3 - x4) := by
  intro T F r j hF hjr
  classical
  let P := (F.powersetCard j).product ((T \ F).powersetCard (r-j))
  have split {A B : Finset (ℕ × ℕ)} (hA : A ⊆ F) (hB : B ⊆ T \ F) :
      (A ∪ B) ∩ F = A ∧ (A ∪ B) \ F = B := by
    have hn {x} (h : x ∈ B) := (Finset.mem_sdiff.mp (hB h)).2
    constructor <;> ext x <;> simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    · exact ⟨fun ⟨ab, f⟩ => ab.elim id (fun b => (hn b f).elim), fun a => ⟨Or.inl a,hA a⟩⟩
    · exact ⟨fun ⟨ab, f⟩ => ab.elim (fun a => (f (hA a)).elim) id, fun b => ⟨Or.inr b,hn b⟩⟩
  calc
    _ = P.card := by
      apply Finset.card_bij (fun U _ => (U ∩ F, U \ F))
      · intro U hU
        obtain ⟨hU, hcard⟩ := Finset.mem_filter.mp hU
        obtain ⟨hUT, hr⟩ := Finset.mem_powersetCard.mp hU
        have hsum := Finset.card_sdiff_add_card_inter U F
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left F hUT, by change (U \ F).card = r-j; omega⟩⟩
      · intro U _ V _ heq
        injection heq with hi hd
        calc
          U = (U \ F) ∪ (U ∩ F) := (Finset.sdiff_union_inter U F).symm
          _ = (V \ F) ∪ (V ∩ F) := by rw [hi, hd]
          _ = V := Finset.sdiff_union_inter V F
      · rintro ⟨A,B⟩ h
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
        obtain ⟨hA, hAj⟩ := Finset.mem_powersetCard.mp ha
        obtain ⟨hB, hBr⟩ := Finset.mem_powersetCard.mp hb
        obtain ⟨hinter,hdiff⟩ := split hA hB
        have hdis : Disjoint A B := Finset.disjoint_left.mpr
          (fun _ a b => (Finset.mem_sdiff.mp (hB b)).2 (hA a))
        refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩, by rw [hinter,hAj]⟩, ?_⟩
        · exact Finset.union_subset (hA.trans hF) (hB.trans Finset.sdiff_subset)
        · rw [Finset.card_union_of_disjoint hdis, hAj, hBr]
          omega
        · simp only [hinter,hdiff]
    _ = _ := by simp [P, Finset.card_sdiff_of_subset hF]
