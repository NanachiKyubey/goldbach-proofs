import Mathlib

-- child 1 en: Count r-point samples meeting a specified fiber in exactly j points by choosing j points inside it and r-j outside it.
-- child 1 zh: 在有限候选点集中，分别从指定纤维内外选点，精确计数与纤维交于 j 点的 r 点子集。
-- child 2 en: On unbounded grids find a candidate set and a proper sample size whose binomially weighted row, column and oblique losses leave a fixed gain above three halves of the side length on average.
-- child 2 zh: 在无界边长上构造候选集和严格小于候选点数的抽样数，使按二项式系数加权的行、列与斜线损失在平均后仍留下相对边长 3/2 倍的固定线性增益。

theorem Conjectures.Cuts.Cut0057886b46d962317a25b2bd
    (hCount : ∀ (T F : Finset (ℕ × ℕ)) (r j : ℕ), F ⊆ T → j ≤ r →
      ((T.powersetCard r).filter (fun U => (U ∩ F).card = j)).card =
        F.card.choose j * (T.card - F.card).choose (r-j))
    (hGrid :
      let fiberCost (m r s : ℕ) :=
        ∑ j ∈ Finset.range (r+1), (j-2) * (s.choose j * (m-s).choose (r-j))
      let gbTriples (T : Finset (ℕ × ℕ)) :=
        (((T ×ˢ T) ×ˢ T).filter fun t =>
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
            ((t.1.2.1 : ℤ) - t.1.1.1) * ((t.2.2 : ℤ) - t.1.1.2) =
              ((t.1.2.2 : ℤ) - t.1.1.2) * ((t.2.1 : ℤ) - t.1.1.1))
      ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ (T : Finset (ℕ × ℕ)) (r : ℕ),
        (∀ z ∈ T, z.1 < n ∧ z.2 < n) ∧ 3 ≤ r ∧ r < T.card ∧
        ((3 / 2 : ℝ) + δ) * (n : ℝ) * (T.card.choose r : ℝ) +
          (↑((∑ i ∈ Finset.range n, fiberCost T.card r (T.filter (fun z => z.1 = i)).card) +
             (∑ i ∈ Finset.range n, fiberCost T.card r (T.filter (fun z => z.2 = i)).card) +
             (gbTriples T).card * (T.card-3).choose (r-3)) : ℝ) ≤
          (r : ℝ) * (T.card.choose r : ℝ)) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.1 = x5}.card - (2 : ℕ))) : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.2 = x5}.card - (2 : ℕ))) : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)) := by
  classical
  let fiberCost (m r s : ℕ) :=
    ∑ j ∈ Finset.range (r+1), (j-2) * (s.choose j * (m-s).choose (r-j))
  have gb_marginal
      (H : ∀ (T F : Finset (ℕ × ℕ)) (r j : ℕ), F ⊆ T → j ≤ r →
        ((T.powersetCard r).filter (fun U => (U ∩ F).card = j)).card =
          F.card.choose j * (T.card - F.card).choose (r-j))
      (T F : Finset (ℕ × ℕ)) (r : ℕ) (hFT : F ⊆ T) :
      (∑ U ∈ T.powersetCard r, ((U ∩ F).card - 2)) =
      ∑ j ∈ Finset.range (r+1), (j-2) * (F.card.choose j * (T.card-F.card).choose (r-j)) := by
    have hmaps : ∀ U ∈ T.powersetCard r, (U ∩ F).card ∈ Finset.range (r+1) := by
      intro U hU
      apply Finset.mem_range.mpr
      have hs : (U ∩ F).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
      have hcard := (Finset.mem_powersetCard.mp hU).2
      omega
    trans ∑ j ∈ Finset.range (r+1), ∑ U ∈ (T.powersetCard r).filter (fun U => (U ∩ F).card = j), (j-2)
    · exact (Finset.sum_fiberwise_of_maps_to' (g := fun U => (U ∩ F).card) hmaps (fun j => j-2)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_const, nsmul_eq_mul, H T F r j hFT (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), Nat.mul_comm]
      simp

  have gb_fixed_subset_count {α : Type} [DecidableEq α]
      (T U : Finset α) (k r : ℕ) (hu : U ⊆ T) (hsize : U.card = k) (hkr : k ≤ r) :
      ((T.powersetCard r).filter (fun V => U ⊆ V)).card =
        (T.card - k).choose (r-k) := by
    subst k
    exact Finset.card_filter_powersetCard_subset U T r hu hkr

  have gb_uniform_incidence {α ι : Type} [DecidableEq α]
      (T : Finset α) (E : Finset ι) (support : ι → Finset α)
      (k r : ℕ) (hkr : k ≤ r)
      (inside : ∀ e ∈ E, support e ⊆ T)
      (uniform : ∀ e ∈ E, (support e).card = k) :
      (∑ V ∈ T.powersetCard r, (E.filter (fun e => support e ⊆ V)).card) =
        E.card * (T.card - k).choose (r-k) := by
    classical
    calc
      _ = ∑ V ∈ T.powersetCard r, ∑ e ∈ E, (if support e ⊆ V then 1 else 0 : ℕ) := by
        simp
      _ = ∑ e ∈ E, ∑ V ∈ T.powersetCard r, (if support e ⊆ V then 1 else 0 : ℕ) :=
        Finset.sum_comm
      _ = ∑ e ∈ E, (T.card - k).choose (r-k) := by
        apply Finset.sum_congr rfl
        intro e he
        simpa using gb_fixed_subset_count T (support e) k r (inside e he) (uniform e he) hkr
      _ = _ := by simp

  let gbTriples (T : Finset (ℕ × ℕ)) :=
    (((T ×ˢ T) ×ˢ T).filter fun t =>
      t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
        ((t.1.2.1 : ℤ) - t.1.1.1) * ((t.2.2 : ℤ) - t.1.1.2) =
          ((t.1.2.2 : ℤ) - t.1.1.2) * ((t.2.1 : ℤ) - t.1.1.1))

  have gb_triple_count (T : Finset (ℕ × ℕ)) (r : ℕ) (hr : 3 ≤ r) :
      (∑ U ∈ T.powersetCard r, (gbTriples U).card) =
        (gbTriples T).card * (T.card - 3).choose (r - 3) := by
    classical
    let s (t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
      {t.1.1, t.1.2, t.2}
    calc
      _ = ∑ U ∈ T.powersetCard r, ((gbTriples T).filter fun t => s t ⊆ U).card := by
        apply Finset.sum_congr rfl
        intro U hU
        have hUT := (Finset.mem_powersetCard.mp hU).1
        congr 1
        ext t
        simp only [gbTriples, Finset.mem_filter, Finset.mem_product, s,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hp⟩
          exact ⟨⟨⟨⟨hUT ha, hUT hb⟩, hUT hc⟩, hp⟩, ha, hb, hc⟩
        · rintro ⟨⟨_, hp⟩, ha, hb, hc⟩
          exact ⟨⟨⟨ha, hb⟩, hc⟩, hp⟩
      _ = _ := by
        apply gb_uniform_incidence T (gbTriples T) s 3 r hr
        · intro t ht
          have hm := (Finset.mem_filter.mp ht).1
          simpa only [s, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
            And.intro (Finset.mem_product.mp (Finset.mem_product.mp hm).1).1
              (And.intro (Finset.mem_product.mp (Finset.mem_product.mp hm).1).2
                (Finset.mem_product.mp hm).2)
        · intro t ht
          have hp := (Finset.mem_filter.mp ht).2
          have hab : t.1.1 ≠ t.1.2 := fun h => hp.1.ne (congrArg Prod.fst h)
          have hac : t.1.1 ≠ t.2 := fun h => (hp.1.trans hp.2.1).ne (congrArg Prod.fst h)
          have hbc : t.1.2 ≠ t.2 := fun h => hp.2.1.ne (congrArg Prod.fst h)
          simp [s, hab, hac, hbc]

  have gb_avg_witness {ι : Type} (D : Finset ι) (hD : D.Nonempty)
      (a b c : ι → ℕ) (base r : ℝ)
      (h : (∑ d ∈ D, ((a d + b d + c d : ℕ) : ℝ)) + base * D.card ≤ r * D.card) :
      ∃ d ∈ D, base + (a d : ℝ) + b d + c d ≤ r := by
    have hs : (∑ d ∈ D, (base + (a d : ℝ) + b d + c d)) ≤ ∑ _d ∈ D, r := by
      simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h ⊢
      linarith only [h, mul_comm base (D.card : ℝ), mul_comm r (D.card : ℝ)]
    exact Finset.exists_le_of_sum_le hD hs


  obtain ⟨δ, hδ, large⟩ := hGrid
  refine ⟨δ, hδ, ?_⟩
  intro B
  obtain ⟨n, hn, T, r, inGrid, hr, hm, budget⟩ := large B
  let axis (f : (ℕ × ℕ) → ℕ) (U : Finset (ℕ × ℕ)) :=
    ∑ i ∈ Finset.range n, ((U.filter (fun z => f z = i)).card - 2)
  have axisSum (f : (ℕ × ℕ) → ℕ) :
      (∑ U ∈ T.powersetCard r, axis f U) =
        ∑ i ∈ Finset.range n, fiberCost T.card r (T.filter (fun z => f z = i)).card := by
    unfold axis
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    let F := T.filter (fun z => f z = i)
    calc
      _ = ∑ U ∈ T.powersetCard r, ((U ∩ F).card - 2) := by
        refine Finset.sum_congr rfl fun U hU => ?_
        have sub := (Finset.mem_powersetCard.mp hU).1
        have eqF : U.filter (fun z => f z = i) = U ∩ F := by
          ext z
          simp only [F, Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun h => ⟨h.1, sub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
        rw [eqF]
      _ = _ := gb_marginal hCount T F r (Finset.filter_subset _ _)
  have allCosts :
      (∑ U ∈ T.powersetCard r, (axis Prod.fst U + axis Prod.snd U + (gbTriples U).card)) =
        (∑ i ∈ Finset.range n, fiberCost T.card r (T.filter (fun z => z.1 = i)).card) +
        (∑ i ∈ Finset.range n, fiberCost T.card r (T.filter (fun z => z.2 = i)).card) +
        (gbTriples T).card * (T.card - 3).choose (r - 3) := by
    simp only [Finset.sum_add_distrib, axisSum, gb_triple_count T r hr]
  have nonempty : (T.powersetCard r).Nonempty := Finset.powersetCard_nonempty.mpr hm.le
  obtain ⟨U, hU, good⟩ := gb_avg_witness (T.powersetCard r) nonempty
    (axis Prod.fst) (axis Prod.snd) (fun U => (gbTriples U).card)
    (((3/2 : ℝ) + δ) * n) (r : ℝ) (by
      rw [← Nat.cast_sum, allCosts, Finset.card_powersetCard, add_comm]
      exact budget)
  obtain ⟨sub, size⟩ := Finset.mem_powersetCard.mp hU
  refine ⟨n, hn, U, fun z hz => inGrid z (sub hz), ?_⟩
  rw [size]
  exact good
