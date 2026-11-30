import Mathlib

theorem Conjectures.Cuts.Cut22a0621ab9c89722f3b086f6
    (h₁ : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (0 : ℕ) < m → (0 : ℕ) < n →
      (∀ i j, M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) → (1 : ℕ) ≤ M.rank →
      M.rank ^ (2 : ℕ) < (Set.range M).ncard →
      M.rank ^ (2 : ℕ) < (Set.range M.transpose).ncard →
      Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) <
        ((Set.range M).ncard : ℝ) →
      (let p : ℝ := (∑ i : Fin m, ∑ j : Fin n, M i j) / ((m : ℝ) * (n : ℝ));
        1 / (4 * ((M.rank : ℝ) + 1)) < p) →
      (let p : ℝ := (∑ i : Fin m, ∑ j : Fin n, M i j) / ((m : ℝ) * (n : ℝ)); p ≤ 1 / 2) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = (0 : ℝ) ∨ v = (1 : ℝ)) ∧
        4 * (M.rank + 1) * ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)).card ≤
          A.card * B.card ∧
        (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) *
          Real.rpow 2 ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))))
    (h₂ : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      (0 : ℕ) < m → (0 : ℕ) < n →
      (∀ i j, M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) → (1 : ℕ) ≤ M.rank →
      M.rank ^ (2 : ℕ) < (Set.range M).ncard →
      M.rank ^ (2 : ℕ) < (Set.range M.transpose).ncard →
      Real.rpow (2 : ℝ) ((300 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ))) <
        ((Set.range M).ncard : ℝ) →
      (let p : ℝ := (∑ i : Fin m, ∑ j : Fin n, M i j) / ((m : ℝ) * (n : ℝ)); 1 / 2 < p) →
      (let p : ℝ := (∑ i : Fin m, ∑ j : Fin n, M i j) / ((m : ℝ) * (n : ℝ));
        p < 1 - 1 / (4 * ((M.rank : ℝ) + 1))) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = (0 : ℝ) ∨ v = (1 : ℝ)) ∧
        4 * (M.rank + 1) * ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)).card ≤
          A.card * B.card ∧
        (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) *
          Real.rpow 2 ((301 : ℝ) * ((M.rank : ℝ).rpow (49999 / 100000 : ℝ)))) :
    (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x1 → (0 : ℕ) < x2 → (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) → (1 : ℕ) ≤ x3.rank → x3.rank ^ (2 : ℕ) < (Set.range x3).ncard → x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard → Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) → ∃ (x11 : Finset (Fin x1)) (x12 : Finset (Fin x2)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x3 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  have sum_eq_card_ones : ∀ {m n : ℕ} {M : Fin m → Fin n → ℝ},
      (∀ i j, M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      (∑ i : Fin m, ∑ j : Fin n, M i j)
        = ((((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n))).filter
            (fun ij : Fin m × Fin n => M ij.1 ij.2 = (1 : ℝ))).card : ℝ) := by
    intro m n M hb
    rw [← Finset.sum_product']
    have h1 : (∑ ij ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)),
          M ij.1 ij.2)
        = (∑ ij ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)),
          if M ij.1 ij.2 = (1 : ℝ) then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro ij _
      rcases hb ij.1 ij.2 with h | h <;> simp [h]
    rw [h1, Finset.sum_boole]
  have filter_one_eq_filter_ne_zero : ∀ {m n : ℕ} {M : Fin m → Fin n → ℝ},
      (∀ i j, M i j = (0 : ℝ) ∨ M i j = (1 : ℝ)) →
      ((((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n))).filter
            (fun ij : Fin m × Fin n => M ij.1 ij.2 = (1 : ℝ))))
        = ((((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n))).filter
            (fun ij : Fin m × Fin n => M ij.1 ij.2 ≠ (0 : ℝ)))) := by
    intro m n M hb
    apply Finset.filter_congr
    intro ij _
    constructor
    · intro h h0
      rw [h] at h0
      norm_num at h0
    · intro h
      rcases hb ij.1 ij.2 with h0 | h1
      · exact absurd h0 h
      · exact h1
  have area_bound : ∀ {m n : ℕ} (r : ℕ) (A : Finset (Fin m)) (B : Finset (Fin n)),
      A.card = m → B.card = n →
      (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) *
        Real.rpow 2 ((301 : ℝ) * (r : ℝ).rpow (49999 / 100000 : ℝ)) := by
    intro m n r A B hA hB
    have hE : (0 : ℝ) ≤ (301 : ℝ) * (r : ℝ).rpow (49999 / 100000 : ℝ) := by
      apply mul_nonneg (by norm_num)
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hone : (1 : ℝ) ≤ Real.rpow 2 ((301 : ℝ) * (r : ℝ).rpow (49999 / 100000 : ℝ)) :=
      Real.one_le_rpow (by norm_num) hE
    rw [hA, hB]
    calc (m : ℝ) * (n : ℝ) = (m : ℝ) * (n : ℝ) * 1 := by ring
      _ ≤ (m : ℝ) * (n : ℝ) *
          Real.rpow 2 ((301 : ℝ) * (r : ℝ).rpow (49999 / 100000 : ℝ)) := by
          gcongr
  intro m n M hm hn hb hr hrows hcols hbig
  set p : ℝ := (∑ i : Fin m, ∑ j : Fin n, M i j) / ((m : ℝ) * (n : ℝ)) with hp
  have hzero : p ≤ 1 / (4 * ((M.rank : ℝ) + 1)) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = (0 : ℝ) ∨ v = (1 : ℝ)) ∧
        4 * (M.rank + 1) * ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)).card ≤
          A.card * B.card ∧
        (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) *
          Real.rpow 2 ((301 : ℝ) * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    intro hlo
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmnR : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hmR hnR
    have h4 : (0 : ℝ) < 4 * ((M.rank : ℝ) + 1) := by positivity
    set S : Finset (Fin m × Fin n) :=
      (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) with hS
    have hScard : S.card = m * n := by simp [hS]
    have hones : (∑ i : Fin m, ∑ j : Fin n, M i j) =
        ((S.filter (fun ij : Fin m × Fin n => M ij.1 ij.2 = (1 : ℝ))).card : ℝ) := by
      simpa [S] using sum_eq_card_ones (M := M) hb
    have hflt : S.filter (fun ij : Fin m × Fin n => M ij.1 ij.2 = (1 : ℝ))
        = S.filter (fun ij : Fin m × Fin n => M ij.1 ij.2 ≠ (0 : ℝ)) := by
      simpa [S] using filter_one_eq_filter_ne_zero (M := M) hb
    set E : Finset (Fin m × Fin n) :=
      S.filter (fun ij : Fin m × Fin n => M ij.1 ij.2 ≠ (0 : ℝ)) with hE
    have hEcard : (E.card : ℝ) = (∑ i : Fin m, ∑ j : Fin n, M i j) := by
      rw [hones]
      rw [← hflt]
    have hdiv : (E.card : ℝ) / ((m : ℝ) * (n : ℝ)) ≤ 1 / (4 * ((M.rank : ℝ) + 1)) := by
      rw [hEcard]
      exact hlo
    have h1' : (E.card : ℝ) ≤ (1 / (4 * ((M.rank : ℝ) + 1))) * ((m : ℝ) * (n : ℝ)) :=
      (div_le_iff₀ hmnR).mp hdiv
    have hmain : (4 : ℝ) * ((M.rank : ℝ) + 1) * (E.card : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1' (le_of_lt h4)
      have hEq : (4 : ℝ) * ((M.rank : ℝ) + 1) *
          ((1 / (4 * ((M.rank : ℝ) + 1))) * ((m : ℝ) * (n : ℝ))) = (m : ℝ) * (n : ℝ) := by
        field_simp
      linarith
    have hnat : 4 * (M.rank + 1) * E.card ≤ m * n := by
      exact_mod_cast hmain
    refine ⟨Finset.univ, Finset.univ, 0, Or.inl rfl, ?_, ?_⟩
    · simpa [hS, hE] using hnat
    · simpa using area_bound M.rank Finset.univ Finset.univ (by simp) (by simp)
  have hone : 1 - 1 / (4 * ((M.rank : ℝ) + 1)) ≤ p →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
        (v = (0 : ℝ) ∨ v = (1 : ℝ)) ∧
        4 * (M.rank + 1) * ((A.product B).filter (fun ij => M ij.1 ij.2 ≠ v)).card ≤
          A.card * B.card ∧
        (m : ℝ) * (n : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) *
          Real.rpow 2 ((301 : ℝ) * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
    intro hhi
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmnR : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hmR hnR
    have h4 : (0 : ℝ) < 4 * ((M.rank : ℝ) + 1) := by positivity
    set S : Finset (Fin m × Fin n) :=
      (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) with hS
    have hScard : S.card = m * n := by simp [hS]
    have hones : (∑ i : Fin m, ∑ j : Fin n, M i j) =
        ((S.filter (fun ij : Fin m × Fin n => M ij.1 ij.2 = (1 : ℝ))).card : ℝ) := by
      simpa [S] using sum_eq_card_ones (M := M) hb
    set O : Finset (Fin m × Fin n) :=
      S.filter (fun ij : Fin m × Fin n => M ij.1 ij.2 = (1 : ℝ)) with hO
    set Z : Finset (Fin m × Fin n) :=
      S.filter (fun ij : Fin m × Fin n => M ij.1 ij.2 ≠ (1 : ℝ)) with hZ
    have hZadd : Z.card + O.card = m * n := by
      have h := Finset.card_filter_add_card_filter_not
        (s := S) (p := fun ij : Fin m × Fin n => M ij.1 ij.2 = (1 : ℝ))
      have hZeq : S.filter (fun ij : Fin m × Fin n => ¬ (M ij.1 ij.2 = (1 : ℝ))) = Z := by
        rw [hZ]
      rw [← hO, hZeq, hScard] at h
      omega
    have hZcardR : (Z.card : ℝ) + (O.card : ℝ) = (m : ℝ) * (n : ℝ) := by
      exact_mod_cast hZadd
    have hdiv1 : 1 - 1 / (4 * ((M.rank : ℝ) + 1)) ≤ (O.card : ℝ) / ((m : ℝ) * (n : ℝ)) := by
      rw [← hones]
      exact hhi
    have hZdiv : (Z.card : ℝ) / ((m : ℝ) * (n : ℝ)) ≤ 1 / (4 * ((M.rank : ℝ) + 1)) := by
      have hsplit : (Z.card : ℝ) / ((m : ℝ) * (n : ℝ)) +
          (O.card : ℝ) / ((m : ℝ) * (n : ℝ)) = 1 := by
        rw [← add_div, hZcardR, div_self (ne_of_gt hmnR)]
      linarith
    have h1' : (Z.card : ℝ) ≤ (1 / (4 * ((M.rank : ℝ) + 1))) * ((m : ℝ) * (n : ℝ)) :=
      (div_le_iff₀ hmnR).mp hZdiv
    have hmain : (4 : ℝ) * ((M.rank : ℝ) + 1) * (Z.card : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1' (le_of_lt h4)
      have hEq : (4 : ℝ) * ((M.rank : ℝ) + 1) *
          ((1 / (4 * ((M.rank : ℝ) + 1))) * ((m : ℝ) * (n : ℝ))) = (m : ℝ) * (n : ℝ) := by
        field_simp
      linarith
    have hnat : 4 * (M.rank + 1) * Z.card ≤ m * n := by
      exact_mod_cast hmain
    refine ⟨Finset.univ, Finset.univ, 1, Or.inr rfl, ?_, ?_⟩
    · simpa [hS, hZ] using hnat
    · simpa using area_bound M.rank Finset.univ Finset.univ (by simp) (by simp)
  by_cases hlo : p ≤ 1 / (4 * ((M.rank : ℝ) + 1))
  · exact hzero hlo
  · have hlo' : 1 / (4 * ((M.rank : ℝ) + 1)) < p := lt_of_not_ge hlo
    by_cases hhi : 1 - 1 / (4 * ((M.rank : ℝ) + 1)) ≤ p
    · exact hone hhi
    · have hhi' : p < 1 - 1 / (4 * ((M.rank : ℝ) + 1)) := lt_of_not_ge hhi
      by_cases hmid : p ≤ 1 / 2
      · exact h₁ m n M hm hn hb hr hrows hcols hbig (by simpa [hp] using hlo')
          (by simpa [hp] using hmid)
      · exact h₂ m n M hm hn hb hr hrows hcols hbig (by simpa [hp] using lt_of_not_ge hmid)
          (by simpa [hp] using hhi')
