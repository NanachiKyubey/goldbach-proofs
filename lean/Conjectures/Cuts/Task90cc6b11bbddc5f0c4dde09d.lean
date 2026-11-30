import Mathlib

open scoped BigOperators

namespace GridTrimming

theorem trim_fibres {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (n k : ℕ) (hf : ∀ x ∈ S, f x < n) :
    ∃ T ⊆ S, (∀ i : ℕ, (T.filter (fun x => f x = i)).card ≤ k) ∧
      S.card = T.card + ∑ i ∈ Finset.range n, ((S.filter (fun x => f x = i)).card - k) := by
  classical
  choose A hAs hAc using (fun i : ℕ => Finset.exists_subset_card_eq
    (s := S.filter (fun x => f x = i))
    (min_le_left (S.filter (fun x => f x = i)).card k))
  let T := (Finset.range n).biUnion A
  have hTS : T ⊆ S := by
    intro x hx
    obtain ⟨i, _hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp (hAs i hxi)).1
  have hdis : (Finset.range n : Set ℕ).PairwiseDisjoint A := by
    intro i _hi j _hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hfi := (Finset.mem_filter.mp (hAs i hxi)).2
    have hfj := (Finset.mem_filter.mp (hAs j hxj)).2
    exact hij (hfi.symm.trans hfj)
  have hTcard : T.card = ∑ i ∈ Finset.range n, (A i).card := Finset.card_biUnion hdis
  have hcap : ∀ i : ℕ, (T.filter (fun x => f x = i)).card ≤ k := by
    intro i
    have hsub : T.filter (fun x => f x = i) ⊆ A i := by
      intro x hx
      obtain ⟨hxT, hfi⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, _hj, hxj⟩ := Finset.mem_biUnion.mp hxT
      have hfj := (Finset.mem_filter.mp (hAs j hxj)).2
      have hji : j = i := hfj.symm.trans hfi
      simpa only [hji] using hxj
    exact (Finset.card_le_card hsub).trans ((hAc i).trans_le (min_le_right _ _))
  refine ⟨T, hTS, hcap, ?_⟩
  calc
    S.card = ∑ i ∈ Finset.range n, (S.filter (fun x => f x = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_range.mpr (hf x hx))
    _ = ∑ i ∈ Finset.range n,
        ((A i).card + ((S.filter (fun x => f x = i)).card - k)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [hAc i]
      omega
    _ = T.card + ∑ i ∈ Finset.range n, ((S.filter (fun x => f x = i)).card - k) := by
      rw [Finset.sum_add_distrib, hTcard]

end GridTrimming

theorem Conjectures.Cuts.Task90cc6b11bbddc5f0c4dde09d : (∀ (x1 : ℕ) (x2 : Finset (ℕ × ℕ)), (∀ x3 ∈ x2, x3.1 < x1 ∧ x3.2 < x1) → ∃ x4 ⊆ x2, (∀ (x5 : ℕ), {x6 ∈ x4 | x6.1 = x5}.card ≤ (2 : ℕ)) ∧ (∀ (x5 : ℕ), {x6 ∈ x4 | x6.2 = x5}.card ≤ (2 : ℕ)) ∧ x2.card ≤ x4.card + ∑ x5 ∈ Finset.range x1, ({x6 ∈ x2 | x6.1 = x5}.card - (2 : ℕ)) + ∑ x5 ∈ Finset.range x1, ({x6 ∈ x2 | x6.2 = x5}.card - (2 : ℕ))) := by
  classical
  intro n S hbox
  obtain ⟨U, hUS, hrows, hScard⟩ := GridTrimming.trim_fibres S Prod.fst n 2
    (fun p hp => (hbox p hp).1)
  obtain ⟨T, hTU, hcols, hUcard⟩ := GridTrimming.trim_fibres U Prod.snd n 2
    (fun p hp => (hbox p (hUS hp)).2)
  refine ⟨T, hTU.trans hUS, ?_, hcols, ?_⟩
  · intro i
    exact (Finset.card_le_card (Finset.filter_subset_filter (fun p => p.1 = i) hTU)).trans
      (hrows i)
  · have hcolsum :
        (∑ i ∈ Finset.range n, ((U.filter (fun p => p.2 = i)).card - 2)) ≤
        ∑ i ∈ Finset.range n, ((S.filter (fun p => p.2 = i)).card - 2) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact Nat.sub_le_sub_right
        (Finset.card_le_card (Finset.filter_subset_filter (fun p => p.2 = i) hUS)) 2
    omega
