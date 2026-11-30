import Mathlib

-- child 1 zh: 在半偏移至少为六且二进制至多六位为一的小偏移中，找到使素数幂配对数超过显式门槛的偏移。
-- child 1 en: Find a shift with half at least six and at most six set bits in that half, below the subpower budget, whose prime-power pair count exceeds the stated threshold.
-- child 2 zh: 给出区间内非素数的素数幂个数的平方根乘对数上界。
-- child 2 en: Bound the number of proper prime powers up to an arbitrary endpoint by a square-root times logarithmic factor.

theorem Conjectures.Cuts.Cutd27122ef8ba4490cfb468f62
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ t : ℕ, 6 ≤ t ∧ t.bitIndices.length ≤ 6 ∧ 2 * t ≤ N ∧
        ((2 * t : ℕ) : ℝ) ≤ (N : ℝ) ^ ε ∧
        let m := N - 2 * t
        2 * ((Nat.sqrt m + 1) * (Nat.log 2 (m + 1) + 1)) <
          ((Finset.range (m + 1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (m - p))).card)
    (h₂ : ∀ m : ℕ, ((Finset.range (m + 1)).filter (fun p => IsPrimePow p ∧ ¬ p.Prime)).card ≤
      (Nat.sqrt m + 1) * (Nat.log 2 (m + 1) + 1)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (0 : ℕ) < {x7 ∈ (Finset.range (x4 + (1 : ℕ))).product (Fintype.piFinset fun (x7 : Fin (6 : ℕ)) => Finset.range (x4 + (1 : ℕ))) | Nat.Prime x7.1 ∧ Nat.Prime (x4 - (x7.1 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ)))) ∧ (↑(∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1}.card) := by
  classical
  let powerSum (l : List ℕ) : ℕ :=
    (l.map (fun j => 2 ^ j)).sum

  have split_one_power (l : List ℕ) (h : l.length < powerSum l) :
      ∃ u : List ℕ, u.length = l.length + 1 ∧ powerSum u = powerSum l := by
    induction l with
    | nil => simp [powerSum] at h
    | cons j l ih =>
      cases j with
      | zero =>
        have hs : l.length < powerSum l := by
          change l.length + 1 < 1 + powerSum l at h
          omega
        obtain ⟨u, hu, he⟩ := ih hs
        refine ⟨0 :: u, by simp [hu], ?_⟩
        change 1 + powerSum u = 1 + powerSum l
        rw [he]
      | succ j =>
        refine ⟨j :: j :: l, by simp, ?_⟩
        change 2 ^ j + (2 ^ j + powerSum l) = 2 ^ (j + 1) + powerSum l
        rw [pow_succ]
        omega

  have pad_powers (k : ℕ) (l : List ℕ) (hk : l.length ≤ k) (ht : k ≤ powerSum l) :
      ∃ u : List ℕ, u.length = k ∧ powerSum u = powerSum l := by
    induction k generalizing l with
    | zero => exact ⟨l, by omega, rfl⟩
    | succ k ih =>
      by_cases h : l.length = k + 1
      · exact ⟨l, h, rfl⟩
      obtain ⟨u, hu, he⟩ := ih l (by omega) (by omega)
      obtain ⟨v, hv, hvu⟩ := split_one_power u (by omega)
      exact ⟨v, by omega, hvu.trans he⟩

  have index_powers (l : List ℕ) (k : ℕ) (h : l.length = k) :
      ∃ a : Fin k → ℕ, (∑ i, (2 : ℕ) ^ a i) = powerSum l := by
    subst k
    refine ⟨fun i => l[i.val], ?_⟩
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map l (fun j => (2 : ℕ) ^ j)]

  have six_powers_of_bits (t : ℕ) (hmin : 6 ≤ t) (hbits : t.bitIndices.length ≤ 6) :
      ∃ a : Fin 6 → ℕ, (∑ i, (2 : ℕ) ^ (a i + 1)) = 2 * t := by
    have hb : powerSum t.bitIndices = t := Nat.sum_map_two_pow_bitIndices t
    obtain ⟨l, hl, hs⟩ := pad_powers 6 t.bitIndices hbits (by omega)
    obtain ⟨a, ha⟩ := index_powers l 6 hl
    refine ⟨a, ?_⟩
    calc
      (∑ i, (2 : ℕ) ^ (a i + 1)) = (∑ i, (2 : ℕ) ^ a i) * 2 := by
        simp only [pow_succ, Finset.sum_mul]
      _ = 2 * t := by omega

  have remove_proper_powers (m b : ℕ)
      (hsmall : ((Finset.range (m + 1)).filter (fun p => IsPrimePow p ∧ ¬ p.Prime)).card ≤ b)
      (hmass : 2 * b <
        ((Finset.range (m + 1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (m - p))).card) :
      ∃ p ≤ m, p.Prime ∧ (m - p).Prime := by
    classical
    let bad := (Finset.range (m + 1)).filter (fun p => IsPrimePow p ∧ ¬ p.Prime)
    let pairs := (Finset.range (m + 1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (m - p))
    let reflected := bad.image (fun p => m - p)
    by_contra hnone
    have cover : pairs ⊆ bad ∪ reflected := by
      intro p hp
      obtain ⟨hpm, hpow, hqpow⟩ := Finset.mem_filter.mp hp
      have hle : p ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hpm)
      by_cases hprime : p.Prime
      · have hq : ¬ (m - p).Prime := fun hq => hnone ⟨p, hle, hprime, hq⟩
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨m - p, Finset.mem_filter.mpr ⟨?_, hqpow, hq⟩, by omega⟩
        exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpm, hpow, hprime⟩)
    have hle : pairs.card ≤ 2 * b := calc
      pairs.card ≤ (bad ∪ reflected).card := Finset.card_le_card cover
      _ ≤ bad.card + reflected.card := Finset.card_union_le _ _
      _ ≤ b + b := Nat.add_le_add hsmall (Finset.card_image_le.trans hsmall)
      _ = _ := by omega
    exact (not_lt.mpr hle) hmass

  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h₁ ε hε
  refine ⟨N₀, ?_⟩
  intro N hN hEven
  obtain ⟨t, hmin, hbits, htN, hbudget, hmass⟩ := hN₀ N hN hEven
  obtain ⟨a, ha⟩ := six_powers_of_bits t hmin hbits
  obtain ⟨p, hpm, hp, hq⟩ := remove_proper_powers (N - 2 * t) _ (h₂ _) hmass
  refine Finset.card_pos.mpr ⟨(p, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Fintype.mem_piFinset.mpr ?_⟩, hp, ?_, ?_⟩⟩
  · intro i
    apply Finset.mem_range.mpr
    change a i < N + 1
    have hi := Finset.single_le_sum (f := fun j : Fin 6 => (2 : ℕ) ^ (a j + 1))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hexp : a i + 1 < 2 ^ (a i + 1) := Nat.lt_two_pow_self
    omega
  · change Nat.Prime (N - (p + ∑ i, (2 : ℕ) ^ (a i + 1)))
    rw [ha, show N - (p + 2 * t) = N - 2 * t - p by omega]
    exact hq
  · change ((∑ i, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε
    rwa [ha]
