import Mathlib

theorem Conjectures.Cuts.Task8bb3169921dcdbec7336f5cf : (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ),   (0 : ℕ) < x1 →     (0 : ℕ) < x2 →       (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) →         (1 : ℕ) ≤ x3.rank →           x3.rank ^ (2 : ℕ) < (Set.range x3).ncard →             x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard →               Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) →                 (have x11 : ℝ := (∑ x11 : Fin x1, ∑ x12 : Fin x2, x3 x11 x12) / ((↑x1 : ℝ) * (↑x2 : ℝ));                   (1 / 2 : ℝ) < x11) →                   (have x12 : ℝ := (∑ x12 : Fin x1, ∑ x13 : Fin x2, x3 x12 x13) / ((↑x1 : ℝ) * (↑x2 : ℝ));                     x12 < (1 : ℝ) - (1 : ℝ) / ((4 : ℝ) * ((↑x3.rank : ℝ) + (1 : ℝ)))) →                     (↑x2 : ℝ) ≤ Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ) - (1 : ℝ)) → ∃ (x14 : Finset (Fin x1)) (x15 : Finset (Fin x2)) (x16 : ℝ), (x16 = (0 : ℝ) ∨ x16 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x17 ∈ x14.product x15 | x3 x17.1 x17.2 ≠ x16}.card ≤ x14.card * x15.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro m n M hm hn hb hr hrows hcols hbig hhi hhi2 hsmall
  classical
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmulpos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by positivity
  have htotal : (1 / 2 : ℝ) <
      (∑ i : Fin m, ∑ j : Fin n, M i j) / ((m : ℝ) * (n : ℝ)) := by
    simpa using hhi
  have hgt : (m : ℝ) * (n : ℝ) / 2 < ∑ i : Fin m, ∑ j : Fin n, M i j := by
    have h := htotal
    rw [lt_div_iff₀ hmulpos] at h
    nlinarith [h]
  have hcol : ∃ j : Fin n, (m : ℝ) / 2 < ∑ i : Fin m, M i j := by
    by_contra h
    push Not at h
    have hcomm : (∑ i : Fin m, ∑ j : Fin n, M i j) = ∑ j : Fin n, ∑ i : Fin m, M i j :=
      Finset.sum_comm
    have hle : (∑ j : Fin n, ∑ i : Fin m, M i j) ≤ (n : ℝ) * ((m : ℝ) / 2) := by
      calc (∑ j : Fin n, ∑ i : Fin m, M i j) ≤ ∑ j : Fin n, ((m : ℝ) / 2) := by
            apply Finset.sum_le_sum
            intro j _
            exact h j
        _ = (n : ℝ) * ((m : ℝ) / 2) := by simp
    have heq : (m : ℝ) * (n : ℝ) / 2 = (n : ℝ) * ((m : ℝ) / 2) := by ring
    rw [hcomm] at hgt
    nlinarith [hgt, hle, heq]
  obtain ⟨j0, hcol⟩ := hcol
  set I : Finset (Fin m) := Finset.univ.filter (fun i => M i j0 = (1 : ℝ)) with hI
  have hsum : (∑ i : Fin m, M i j0) = (I.card : ℝ) := by
    have hpt : ∀ i, M i j0 = (if M i j0 = (1 : ℝ) then (1 : ℝ) else 0) := by
      intro i
      rcases hb i j0 with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    have hidx : (∑ i : Fin m, (if M i j0 = (1 : ℝ) then (1 : ℝ) else 0)) = (I.card : ℝ) := by
      rw [← Finset.sum_filter]
      rw [hI]
      simp
    rw [Finset.sum_congr rfl (fun i _ => hpt i), hidx]
  have hIcard : (m : ℝ) / 2 < (I.card : ℝ) := by
    rw [← hsum]
    exact hcol
  have h2T : (2 : ℝ) * Real.rpow (2 : ℝ)
      ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1) =
      Real.rpow (2 : ℝ) ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
    have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2)
      ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1) (1 : ℝ)
    rw [Real.rpow_one] at h
    have h' : (301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1 + 1 =
        (301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by ring
    rw [h'] at h
    change (2 : ℝ) * (2 : ℝ) ^ ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1) =
      (2 : ℝ) ^ ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    rw [h]
    ring
  refine ⟨I, {j0}, 1, Or.inr rfl, ?_, ?_⟩
  · have herr : (I.product {j0}).filter
        (fun p : Fin m × Fin n => M p.1 p.2 ≠ (1 : ℝ)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp
      obtain ⟨hpI, hpj⟩ := Finset.mem_product.mp hp
      have hpj' : p.2 = j0 := by simpa using hpj
      have hp1 : M p.1 j0 = (1 : ℝ) := by
        rw [hI] at hpI
        exact (Finset.mem_filter.mp hpI).2
      simp [hpj', hp1]
    rw [herr]
    simp
  · have hmI : (m : ℝ) ≤ 2 * (I.card : ℝ) := by linarith
    have hstep : (m : ℝ) * (n : ℝ) ≤
        (2 * (I.card : ℝ)) * Real.rpow (2 : ℝ)
          ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1) := by
      have h1 : (m : ℝ) * (n : ℝ) ≤ (2 * (I.card : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hmI (le_of_lt hnR)
      have h2 : (2 * (I.card : ℝ)) * (n : ℝ) ≤
          (2 * (I.card : ℝ)) * Real.rpow (2 : ℝ)
            ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      linarith
    calc (m : ℝ) * (n : ℝ) ≤
          (2 * (I.card : ℝ)) * Real.rpow (2 : ℝ)
            ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1) := hstep
      _ = (I.card : ℝ) * (2 * Real.rpow (2 : ℝ)
            ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)) - 1)) := by ring
      _ = (I.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by rw [h2T]
      _ = (I.card : ℝ) * (({j0} : Finset (Fin n)).card : ℝ) *
            Real.rpow (2 : ℝ) ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by simp
