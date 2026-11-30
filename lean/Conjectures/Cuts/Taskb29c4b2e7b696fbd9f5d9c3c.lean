import Mathlib

theorem Conjectures.Cuts.Taskb29c4b2e7b696fbd9f5d9c3c : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∀ x7 ∈ x3, x7 < x1 / (2 : ℕ)) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), ↑{x11 ∈ {x11 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1} | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card ≤ x9 * ((1 : ℝ) + ↑{x11 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8)) := by
  classical
  intro x1 hx1 x3 hx3 hc2 hc3 hlow
  refine ⟨1/2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro k
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    set S : Finset ℕ := (Finset.Ico (x1 ^ 0 / (2 : ℕ)) (x1 ^ 0)).filter
      (fun n => (∀ i < 0, (n / x1 ^ i) % x1 ∈ x3) ∧
        ∀ i < 0, i + (1 : ℕ) < 0 → (n / x1 ^ i) % x1 ≠ (n / x1 ^ (i + (1 : ℕ))) % x1) with hS
    set bad : Finset ℕ := S.filter
      (fun n => Even n ∧ ¬∃ p ∈ Finset.range (n + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (n - p)) with hbad
    have hsub : S ⊆ ({0} : Finset ℕ) := by
      intro n hn
      rw [hS] at hn
      have hlt : n < 1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
      simpa using hlt
    have hS1 : S.card ≤ 1 := by
      calc S.card ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 1 := by simp
    have hb1 : bad.card ≤ 1 := le_trans (Finset.card_filter_le _ _) hS1
    have hb2 : (bad.card : ℝ) ≤ 2 := by
      have : (bad.card : ℝ) ≤ 1 := by exact_mod_cast hb1
      linarith
    have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
    have hone : (1 : ℝ) ≤ ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    calc (bad.card : ℝ) ≤ 2 := hb2
      _ = 2 * 1 := by norm_num
      _ ≤ 2 * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hone (by norm_num : (0 : ℝ) ≤ 2)
      _ = 2 * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - 1 / 2) := by norm_num
  · set S : Finset ℕ := (Finset.Ico (x1 ^ k / (2 : ℕ)) (x1 ^ k)).filter
      (fun n => (∀ i < k, (n / x1 ^ i) % x1 ∈ x3) ∧
        ∀ i < k, i + (1 : ℕ) < k → (n / x1 ^ i) % x1 ≠ (n / x1 ^ (i + (1 : ℕ))) % x1) with hS
    set bad : Finset ℕ := S.filter
      (fun n => Even n ∧ ¬∃ p ∈ Finset.range (n + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (n - p)) with hbad
    have hbpos : 0 < x1 := by omega
    have hempty : S = ∅ := by
      rw [hS, Finset.eq_empty_iff_forall_notMem]
      intro n hn
      obtain ⟨hmem, hpred⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hmem
      set j : ℕ := k - 1 with hj
      have hjk : j + (1 : ℕ) = k := by omega
      have hjpos : 0 < x1 ^ j := pow_pos hbpos j
      have hsmall : x1 / 2 * x1 ^ j ≤ x1 ^ k / 2 := by
        rw [← hjk, pow_succ']
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
        have h2 : 2 * (x1 / 2) ≤ x1 := by
          have := Nat.div_mul_le_self x1 2
          omega
        calc x1 / 2 * x1 ^ j * 2 = 2 * (x1 / 2) * x1 ^ j := by ring
          _ ≤ x1 * x1 ^ j := Nat.mul_le_mul_right _ h2
      have hdiv : x1 / 2 ≤ n / x1 ^ j := by
        rw [Nat.le_div_iff_mul_le hjpos]
        omega
      have hlt : n / x1 ^ j < x1 := by
        rw [Nat.div_lt_iff_lt_mul hjpos]
        rw [← hjk, pow_succ'] at hhi
        exact hhi
      have hdigit : (n / x1 ^ j) % x1 ∈ x3 := hpred.1 j (by omega)
      have hge : x1 / 2 ≤ (n / x1 ^ j) % x1 := by
        rw [Nat.mod_eq_of_lt hlt]
        exact hdiv
      have hlt2 : (n / x1 ^ j) % x1 < x1 / 2 := hlow _ hdigit
      omega
    have hb2 : bad.card ≤ 2 := by
      have hbad_eq : bad = ∅ := by
        rw [hbad, hempty]
        simp
      rw [hbad_eq]
      simp
    have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
    have hone : (1 : ℝ) ≤ ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hb2' : (bad.card : ℝ) ≤ 2 := by exact_mod_cast hb2
    calc (bad.card : ℝ) ≤ 2 := hb2'
      _ = 2 * 1 := by norm_num
      _ ≤ 2 * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hone (by norm_num : (0 : ℝ) ≤ 2)
      _ = 2 * ((1 : ℝ) + (S.card : ℝ)) ^ ((1 : ℝ) - 1 / 2) := by norm_num
