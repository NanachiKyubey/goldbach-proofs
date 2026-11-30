import Mathlib

theorem Conjectures.Cuts.Task8749c018722085a6b3c5c6e5 : (∀ (x1 : ℝ), (11 : ℝ) ≤ x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (0 : ℕ) < x4 → x4 ≤ (1000 : ℕ) → (∀ (x9 : Fin x3) (x10 : Fin x4), x5 x9 x10 = (0 : ℝ) ∨ x5 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → ∃ (x11 : Finset (Fin x3)) (x12 : Finset (Fin x4)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x5.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x5 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro x1 hx1 m n M hm hn hn1000 h01 hrank
  have hmr : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hnr : (n : ℝ) ≤ 1000 := by exact_mod_cast hn1000
  obtain ⟨j0⟩ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hpow : (2048 : ℝ) ≤ Real.rpow 2 (x1 * (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    have hr1 : (1 : ℝ) ≤ (↑M.rank : ℝ) := by exact_mod_cast hrank
    have h1 : (1 : ℝ) ≤ (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      Real.one_le_rpow hr1 (by norm_num)
    have hexp : (11 : ℝ) ≤ x1 * (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
      nlinarith [hx1, h1]
    have h2048 : (2048 : ℝ) ≤ (2 : ℝ) ^ (11 : ℝ) := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact le_trans h2048 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hp0 : (0 : ℝ) ≤ Real.rpow 2 (x1 * (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
    Real.rpow_nonneg (by norm_num) _
  set A0 := Finset.univ.filter (fun i => M i j0 = 0) with hA0
  set A1 := Finset.univ.filter (fun i => ¬ M i j0 = 0) with hA1
  have hpart : (A0.card : ℝ) + (A1.card : ℝ) = (m : ℝ) := by
    have h : (Finset.univ.filter fun i => M i j0 = 0).card +
        (Finset.univ.filter fun i => ¬ M i j0 = 0).card = Finset.univ.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : A0.card + A1.card = m := by
      rw [hA0, hA1, h]
      simp
    exact_mod_cast h2
  by_cases hmaj : (m : ℝ) / 2 ≤ (A0.card : ℝ)
  · refine ⟨A0, {j0}, 0, Or.inl rfl, ?_, ?_⟩
    · have hempty : ({x ∈ A0.product {j0} | M x.1 x.2 ≠ 0}) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hne
        rw [Finset.product_eq_sprod, Finset.mem_product] at hx
        obtain ⟨hxA, hxj⟩ := hx
        rw [Finset.mem_singleton] at hxj
        rw [hA0, Finset.mem_filter] at hxA
        rw [hxj] at hne
        exact hne hxA.2
      rw [hempty]
      simp
    · simp only [Finset.card_singleton, Nat.cast_one, mul_one]
      have hs1 : (m : ℝ) * n ≤ 1000 * m := by nlinarith
      have hs2 : (m : ℝ) / 2 * 2048 ≤ (A0.card : ℝ) *
          Real.rpow 2 (x1 * (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
        have h2a := mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ (m : ℝ) / 2)
        have h2b := mul_le_mul_of_nonneg_right hmaj hp0
        linarith [h2a, h2b]
      linarith [hs1, hs2]
  · have hmaj1 : (m : ℝ) / 2 ≤ (A1.card : ℝ) := by linarith [hpart]
    have h1mem : ∀ i ∈ A1, M i j0 = 1 := by
      intro i hi
      rw [hA1, Finset.mem_filter] at hi
      rcases h01 i j0 with h | h
      · exact absurd h hi.2
      · exact h
    refine ⟨A1, {j0}, 1, Or.inr rfl, ?_, ?_⟩
    · have hempty : ({x ∈ A1.product {j0} | M x.1 x.2 ≠ 1}) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hne
        rw [Finset.product_eq_sprod, Finset.mem_product] at hx
        obtain ⟨hxA, hxj⟩ := hx
        rw [Finset.mem_singleton] at hxj
        rw [hxj] at hne
        exact hne (h1mem x.1 hxA)
      rw [hempty]
      simp
    · simp only [Finset.card_singleton, Nat.cast_one, mul_one]
      have hs1 : (m : ℝ) * n ≤ 1000 * m := by nlinarith
      have hs2 : (m : ℝ) / 2 * 2048 ≤ (A1.card : ℝ) *
          Real.rpow 2 (x1 * (↑M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
        have h2a := mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ (m : ℝ) / 2)
        have h2b := mul_le_mul_of_nonneg_right hmaj1 hp0
        linarith [h2a, h2b]
      linarith [hs1, hs2]
