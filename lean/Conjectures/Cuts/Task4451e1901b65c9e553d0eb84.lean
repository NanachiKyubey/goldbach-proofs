import Mathlib

theorem Conjectures.Cuts.Task4451e1901b65c9e553d0eb84 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → (∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (0 : ℕ) < x4 → (∀ (x8 : Fin x3) (x9 : Fin x4), x5 x8 x9 = (0 : ℝ) ∨ x5 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → x5.rank ^ (2 : ℕ) < (Set.range x5).ncard → x5.rank ^ (2 : ℕ) < (Set.range x5.transpose).ncard → x3 ≤ x4 → ∃ (x13 : Finset (Fin x3)) (x14 : Finset (Fin x4)) (x15 : ℝ), (x15 = (0 : ℝ) ∨ x15 = (1 : ℝ)) ∧ (4 : ℕ) * (x5.rank + (1 : ℕ)) * {x16 ∈ x13.product x14 | x5 x16.1 x16.2 ≠ x15}.card ≤ x13.card * x14.card ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x13.card : ℝ) * (↑x14.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ))) → ∀ (x4 x5 : ℕ) (x6 : Matrix (Fin x4) (Fin x5) ℝ), (0 : ℕ) < x4 → (0 : ℕ) < x5 → (∀ (x9 : Fin x4) (x10 : Fin x5), x6 x9 x10 = (0 : ℝ) ∨ x6 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x6.rank → x6.rank ^ (2 : ℕ) < (Set.range x6).ncard → x6.rank ^ (2 : ℕ) < (Set.range x6.transpose).ncard → ∃ (x13 : Finset (Fin x4)) (x14 : Finset (Fin x5)) (x15 : ℝ), (x15 = (0 : ℝ) ∨ x15 = (1 : ℝ)) ∧ (4 : ℕ) * (x6.rank + (1 : ℕ)) * {x16 ∈ x13.product x14 | x6 x16.1 x16.2 ≠ x15}.card ≤ x13.card * x14.card ∧ (↑x4 : ℝ) * (↑x5 : ℝ) ≤ (↑x13.card : ℝ) * (↑x14.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x6.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  intro x1 _ hpre x4 x5 x6 hx4 hx5 hb hr hrg htr
  classical
  rcases le_total x4 x5 with hle | hle
  · exact hpre x4 x5 x6 hx4 hx5 hb hr hrg htr hle
  · have hrank : x6.transpose.rank = x6.rank := Matrix.rank_transpose x6
    have hb' : ∀ (i : Fin x5) (j : Fin x4), x6.transpose i j = (0 : ℝ) ∨ x6.transpose i j = (1 : ℝ) := by
      intro i j
      simpa using hb j i
    have hrg' : x6.transpose.rank ^ (2 : ℕ) < (Set.range x6.transpose).ncard := by
      rw [hrank]; exact htr
    have htr' : x6.transpose.rank ^ (2 : ℕ) < (Set.range x6.transpose.transpose).ncard := by
      rw [hrank, Matrix.transpose_transpose]; exact hrg
    obtain ⟨A, B, c, hc, hcard, hsize⟩ :=
      hpre x5 x4 x6.transpose hx5 hx4 hb' (by rw [hrank]; exact hr) hrg' htr' hle
    refine ⟨B, A, c, hc, ?_, ?_⟩
    · have hset : {p ∈ B.product A | x6 p.1 p.2 ≠ c} =
          ({p ∈ A.product B | x6.transpose p.1 p.2 ≠ c}).image (fun p => (p.2, p.1)) := by
        ext p
        constructor
        · intro hp
          obtain ⟨hpm, hne⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpm
          refine Finset.mem_image.mpr ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, ?_⟩
          simpa using hne
        · intro hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hqm, hne⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqm
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, ?_⟩
          simpa using hne
      have hinj : Function.Injective (fun p : Fin x5 × Fin x4 => (p.2, p.1)) := by
        intro a b h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      rw [hset, Finset.card_image_of_injective _ hinj]
      calc (4 : ℕ) * (x6.rank + 1) * {p ∈ A.product B | x6.transpose p.1 p.2 ≠ c}.card
          = (4 : ℕ) * (x6.transpose.rank + 1) * {p ∈ A.product B | x6.transpose p.1 p.2 ≠ c}.card := by
            rw [hrank]
        _ ≤ A.card * B.card := hcard
        _ = B.card * A.card := Nat.mul_comm _ _
    · calc (↑x4 : ℝ) * (↑x5 : ℝ) = (↑x5 : ℝ) * (↑x4 : ℝ) := mul_comm _ _
        _ ≤ (↑A.card : ℝ) * (↑B.card : ℝ) *
            Real.rpow (2 : ℝ) (x1 * (↑x6.transpose.rank : ℝ).rpow (49999 / 100000 : ℝ)) := hsize
        _ = (↑B.card : ℝ) * (↑A.card : ℝ) *
            Real.rpow (2 : ℝ) (x1 * (↑x6.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
            rw [hrank]; ring
