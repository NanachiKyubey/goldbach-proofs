import Mathlib

-- child 1 zh: 若网格点集 U 的所有共线三元组均可被一族 3 元子集 L 覆盖，且 U 中每个点至多属于 L 中的 2 个集合，则存在无三点共线子集 V ⊆ U 满足 4|U| ≤ 4|V| + 3|L| + |I|，其中 I 为与 L 中其余集合均不相交的孤立集个数。
-- child 1 en: If every collinear triple of a grid set U is covered by a family L of 3-element subsets of U with each point of U in at most 2 members of L, then U has a no-three-in-line subset V with 4|U| ≤ 4|V| + 3|L| + |I|, where I is the number of members of L disjoint from all others.
-- child 2 zh: 存在固定 d > 0，使对任意下界 B 存在边长 n > B、网格点集 U ⊆ [0, n)² 与覆盖其全部共线三元组的 3 元子集族 L（每点至多属于 2 个成员），满足 4(3/2 + d)n + 3|L| + |I| ≤ 4|U|。
-- child 2 en: There exists a fixed d > 0 such that for every B there are n > B, a grid set U ⊆ [0, n)², and a family L of 3-element subsets of U covering all collinear triples with each point in at most 2 members, satisfying 4(3/2 + d)n + 3|L| + |I| ≤ 4|U|.

theorem Conjectures.Cuts.Cutbe0d6a690ce580c3c732d1ea
    (h₁ : ∀ (n : ℕ) (U : Finset (ℕ × ℕ)) (L : Finset (Finset (ℕ × ℕ))),
      (∀ z ∈ U, z.1 < n ∧ z.2 < n) →
      (∀ ℓ ∈ L, ℓ ⊆ U ∧ ℓ.card = 3) →
      (∀ p ∈ U, {ℓ ∈ L | p ∈ ℓ}.card ≤ 2) →
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
        ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
          ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
        ∃ ℓ ∈ L, a ∈ ℓ ∧ b ∈ ℓ ∧ c ∈ ℓ) →
      ∃ V : Finset (ℕ × ℕ),
        V ⊆ U ∧
        (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) ∧
        4 * U.card ≤ 4 * V.card + 3 * L.card +
          {ℓ ∈ L | ∀ ℓ' ∈ L, ℓ' ≠ ℓ → ℓ ∩ ℓ' = ∅}.card)
    (h₂ : ∃ d : ℝ, (0 : ℝ) < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧
      ∃ U : Finset (ℕ × ℕ), ∃ L : Finset (Finset (ℕ × ℕ)),
        (∀ z ∈ U, z.1 < n ∧ z.2 < n) ∧
        (∀ ℓ ∈ L, ℓ ⊆ U ∧ ℓ.card = 3) ∧
        (∀ p ∈ U, {ℓ ∈ L | p ∈ ℓ}.card ≤ 2) ∧
        (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
          ∃ ℓ ∈ L, a ∈ ℓ ∧ b ∈ ℓ ∧ c ∈ ℓ) ∧
        (4 : ℝ) * (((3 / 2 : ℝ) + d) * (n : ℝ)) + 3 * (L.card : ℝ) +
          ({ℓ ∈ L | ∀ ℓ' ∈ L, ℓ' ≠ ℓ → ℓ ∩ ℓ' = ∅}.card : ℝ) ≤
          4 * (U.card : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ (∀ (x5 : ℕ), {x6 ∈ x4 | x6.1 = x5}.card ≤ (2 : ℕ)) ∧ (∀ (x5 : ℕ), {x6 ∈ x4 | x6.2 = x5}.card ≤ (2 : ℕ)) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)) := by
  obtain ⟨d, hd, hB⟩ := h₂
  refine ⟨d, hd, fun B => ?_⟩
  obtain ⟨n, hn, U, L, hBounds, hLcard, hDeg, hCov, hIneq⟩ := hB B
  obtain ⟨V, hVU, hNo3, hCard⟩ := h₁ n U L hBounds hLcard hDeg hCov
  refine ⟨n, hn, V, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hBounds z (hVU hz)
  · intro x
    by_contra hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (Nat.lt_of_not_ge hgt)
    simp only [Finset.mem_filter] at ha hb hc
    have hdet : ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
        ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) := by
      rw [ha.2, hb.2, hc.2]
      ring
    exact hNo3 a ha.1 b hb.1 c hc.1 hab hac hbc hdet
  · intro y
    by_contra hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (Nat.lt_of_not_ge hgt)
    simp only [Finset.mem_filter] at ha hb hc
    have hdet : ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
        ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) := by
      rw [ha.2, hb.2, hc.2]
      ring
    exact hNo3 a ha.1 b hb.1 c hc.1 hab hac hbc hdet
  · have hEmpty :
        {x5 ∈ (V ×ˢ V) ×ˢ V |
          x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧
          ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) =
          ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht
      rcases ht with ⟨⟨⟨ha, hb⟩, hc⟩, h12, h23, _, hdet⟩
      have hab : t.1.1 ≠ t.1.2 := fun h => by rw [h] at h12; exact lt_irrefl _ h12
      have hbc : t.1.2 ≠ t.2 := fun h => by rw [h] at h23; exact lt_irrefl _ h23
      have h13 : t.1.1.1 < t.2.1 := lt_trans h12 h23
      have hac : t.1.1 ≠ t.2 := fun h => by rw [h] at h13; exact lt_irrefl _ h13
      exact hNo3 t.1.1 ha t.1.2 hb t.2 hc hab hac hbc hdet
    rw [hEmpty, Finset.card_empty]
    simp only [Nat.cast_zero, add_zero]
    have hCardR : ((4 * U.card : ℕ) : ℝ) ≤
        ((4 * V.card + 3 * L.card +
          {ℓ ∈ L | ∀ ℓ' ∈ L, ℓ' ≠ ℓ → ℓ ∩ ℓ' = ∅}.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hCard
    push_cast at hCardR
    linarith
