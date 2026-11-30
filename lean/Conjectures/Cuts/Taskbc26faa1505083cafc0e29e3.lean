import Mathlib

theorem Conjectures.Cuts.Taskbc26faa1505083cafc0e29e3 : (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),   (0 : ℕ) < x1 →     (0 : ℕ) < x2 →       (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) →         (1 : ℕ) ≤ x3.rank →           x3.rank ^ (2 : ℕ) < (Set.range x3).ncard →             x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard →               Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) →                 (have x11 : ℝ := (∑ x11 : Fin x1, ∑ x12 : Fin x2, x3 x11 x12) / ((↑x1 : ℝ) * (↑x2 : ℝ));                   (1 : ℝ) / ((4 : ℝ) * ((↑x3.rank : ℝ) + (1 : ℝ))) < x11) →                   (have x12 : ℝ := (∑ x12 : Fin x1, ∑ x13 : Fin x2, x3 x12 x13) / ((↑x1 : ℝ) * (↑x2 : ℝ));                     x12 ≤ (1 / 2 : ℝ)) →                     (↑x2 : ℝ) ≤ Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x14 : Finset (Fin x1)) (x15 : Finset (Fin x2)) (x16 : ℝ), (x16 = (0 : ℝ) ∨ x16 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x17 ∈ x14.product x15 | x3 x17.1 x17.2 ≠ x16}.card ≤ x14.card * x15.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro m n M hm hn hb hr hrows hcols hbig hlo hmid hsmall
  classical
  let j0 : Fin n := ⟨0, hn⟩
  set A0 : Finset (Fin m) := Finset.univ.filter (fun i => M i j0 = (0 : ℝ)) with hA0
  set A1 : Finset (Fin m) := Finset.univ.filter (fun i => M i j0 = (1 : ℝ)) with hA1
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    rw [hA0] at hi0
    rw [hA1] at hi1
    have h0 : M i j0 = (0 : ℝ) := (Finset.mem_filter.mp hi0).2
    have h1 : M i j0 = (1 : ℝ) := (Finset.mem_filter.mp hi1).2
    rw [h0] at h1
    norm_num at h1
  have hunion : A0 ∪ A1 = Finset.univ := by
    rw [hA0, hA1]
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      rcases hb i j0 with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hcard : A0.card + A1.card = m := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h
    simpa using h.symm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hExp : (300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) + 1 ≤
      (301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hr) (by norm_num)
    nlinarith
  have h2K : (2 : ℝ) * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) =
      Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) + 1) := by
    have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2)
      ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) (1 : ℝ)
    rw [Real.rpow_one] at h
    change (2 : ℝ) * (2 : ℝ) ^ ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) =
      (2 : ℝ) ^ ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) + 1)
    rw [h]
    ring
  have hpow : (2 : ℝ) * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) ≤
      Real.rpow (2 : ℝ) ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
    rw [h2K]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
  rcases lt_or_ge A1.card A0.card with hlt | hge
  · refine ⟨A0, {j0}, 0, Or.inl rfl, ?_, ?_⟩
    · have herr : (A0.product {j0}).filter
          (fun p : Fin m × Fin n => M p.1 p.2 ≠ (0 : ℝ)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro p hp
        obtain ⟨hpA, hpj⟩ := Finset.mem_product.mp hp
        have hpj' : p.2 = j0 := by simpa using hpj
        have hp0 : M p.1 j0 = (0 : ℝ) := by
          rw [hA0] at hpA
          exact (Finset.mem_filter.mp hpA).2
        simp [hpj', hp0]
      rw [herr]
      simp
    · have hAcard : (m : ℝ) ≤ 2 * (A0.card : ℝ) := by
        have hc : (A0.card : ℝ) + (A1.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard
        have h' : (A1.card : ℝ) ≤ (A0.card : ℝ) := by exact_mod_cast (le_of_lt hlt)
        linarith
      have hstep : (m : ℝ) * (n : ℝ) ≤
          (2 * (A0.card : ℝ)) * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
        have h1 : (m : ℝ) * (n : ℝ) ≤ (2 * (A0.card : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hAcard (le_of_lt hnR)
        have h2 : (2 * (A0.card : ℝ)) * (n : ℝ) ≤
            (2 * (A0.card : ℝ)) * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        linarith
      calc (m : ℝ) * (n : ℝ) ≤
            (2 * (A0.card : ℝ)) * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := hstep
        _ = (A0.card : ℝ) * (2 * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)))) := by ring
        _ ≤ (A0.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = (A0.card : ℝ) * (({j0} : Finset (Fin n)).card : ℝ) *
              Real.rpow (2 : ℝ) ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by simp
  · refine ⟨A1, {j0}, 1, Or.inr rfl, ?_, ?_⟩
    · have herr : (A1.product {j0}).filter
          (fun p : Fin m × Fin n => M p.1 p.2 ≠ (1 : ℝ)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro p hp
        obtain ⟨hpA, hpj⟩ := Finset.mem_product.mp hp
        have hpj' : p.2 = j0 := by simpa using hpj
        have hp1 : M p.1 j0 = (1 : ℝ) := by
          rw [hA1] at hpA
          exact (Finset.mem_filter.mp hpA).2
        simp [hpj', hp1]
      rw [herr]
      simp
    · have hAcard : (m : ℝ) ≤ 2 * (A1.card : ℝ) := by
        have hc : (A0.card : ℝ) + (A1.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard
        have h' : (A0.card : ℝ) ≤ (A1.card : ℝ) := by exact_mod_cast hge
        linarith
      have hstep : (m : ℝ) * (n : ℝ) ≤
          (2 * (A1.card : ℝ)) * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
        have h1 : (m : ℝ) * (n : ℝ) ≤ (2 * (A1.card : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hAcard (le_of_lt hnR)
        have h2 : (2 * (A1.card : ℝ)) * (n : ℝ) ≤
            (2 * (A1.card : ℝ)) * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        linarith
      calc (m : ℝ) * (n : ℝ) ≤
            (2 * (A1.card : ℝ)) * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := hstep
        _ = (A1.card : ℝ) * (2 * Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)))) := by ring
        _ ≤ (A1.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = (A1.card : ℝ) * (({j0} : Finset (Fin n)).card : ℝ) *
              Real.rpow (2 : ℝ) ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by simp
