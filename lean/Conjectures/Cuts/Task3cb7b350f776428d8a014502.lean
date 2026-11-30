import Mathlib

theorem Conjectures.Cuts.Task3cb7b350f776428d8a014502 : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → x3.card = (2 : ℕ) → ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), ↑{x10 ∈ {x10 ∈ Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1} | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)}.card ≤ x8 * ((1 : ℝ) + ↑{x10 ∈ Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x7)) := by
  classical
  have card_le_two : ∀ (b : ℕ), 2 ≤ b → ∀ (D : Finset ℕ), D.card = 2 → ∀ k : ℕ,
      ((Finset.range (b ^ k)).filter
        (fun n => (∀ i < k, (n / b ^ i) % b ∈ D) ∧
          ∀ i, i + 1 < k → (n / b ^ i) % b ≠ (n / b ^ (i + 1)) % b)).card ≤ 2 := by
    intro b hb D hD k
    have hb0 : 0 < b := by omega
    -- two elements of D different from a third element of D coincide
    have key : ∀ a c : ℕ, a ∈ D → c ∈ D → a ≠ c → ∀ a' ∈ D, a' ≠ c → a' = a := by
      intro a c ha hc hac a' ha' ha'c
      have hsub : ({a, c} : Finset ℕ) ⊆ D := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha
        · rcases Finset.mem_singleton.mp hx' with rfl
          exact hc
      have hcard : ({a, c} : Finset ℕ).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simpa using hac), Finset.card_singleton]
      have heq : ({a, c} : Finset ℕ) = D := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [hD, hcard]
      have : a' ∈ ({a, c} : Finset ℕ) := by rw [heq]; exact ha'
      rcases Finset.mem_insert.mp this with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.mp h) ha'c
    -- injectivity of the last digit on the allowed set
    have inj : ∀ k : ℕ, ∀ n m : ℕ, n < b ^ k → m < b ^ k →
        ((∀ i < k, (n / b ^ i) % b ∈ D) ∧
          ∀ i, i + 1 < k → (n / b ^ i) % b ≠ (n / b ^ (i + 1)) % b) →
        ((∀ i < k, (m / b ^ i) % b ∈ D) ∧
          ∀ i, i + 1 < k → (m / b ^ i) % b ≠ (m / b ^ (i + 1)) % b) →
        n % b = m % b → n = m := by
      intro k
      induction k with
      | zero =>
        intro n m hn hm _ _ h
        have hn0 : n = 0 := by simpa using hn
        have hm0 : m = 0 := by simpa using hm
        rw [hn0, hm0]
      | succ k ih =>
        intro n m hn hm hnP hmP hmod
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          have hn1 : n < b := by simpa using hn
          have hm1 : m < b := by simpa using hm
          rw [Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hm1] at hmod
          exact hmod
        · -- digit shift: digits of n / b are the digits of n one step up
          have hshift : ∀ i : ℕ, (n / b / b ^ i) % b = (n / b ^ (i + 1)) % b := by
            intro i
            rw [Nat.div_div_eq_div_mul, pow_succ']
          have hshiftm : ∀ i : ℕ, (m / b / b ^ i) % b = (m / b ^ (i + 1)) % b := by
            intro i
            rw [Nat.div_div_eq_div_mul, pow_succ']
          have hn'lt : n / b < b ^ k := by
            rw [Nat.div_lt_iff_lt_mul hb0]
            rw [pow_succ] at hn
            exact hn
          have hm'lt : m / b < b ^ k := by
            rw [Nat.div_lt_iff_lt_mul hb0]
            rw [pow_succ] at hm
            exact hm
          have hn'P : (∀ i < k, ((n / b) / b ^ i) % b ∈ D) ∧
              ∀ i, i + 1 < k → ((n / b) / b ^ i) % b ≠ ((n / b) / b ^ (i + 1)) % b := by
            constructor
            · intro i hi
              rw [hshift i]
              exact hnP.1 (i + 1) (by omega)
            · intro i hi
              rw [hshift i, hshift (i + 1)]
              exact hnP.2 (i + 1) (by omega)
          have hm'P : (∀ i < k, ((m / b) / b ^ i) % b ∈ D) ∧
              ∀ i, i + 1 < k → ((m / b) / b ^ i) % b ≠ ((m / b) / b ^ (i + 1)) % b := by
            constructor
            · intro i hi
              rw [hshiftm i]
              exact hmP.1 (i + 1) (by omega)
            · intro i hi
              rw [hshiftm i, hshiftm (i + 1)]
              exact hmP.2 (i + 1) (by omega)
          have h0D : n % b ∈ D := by
            have := hnP.1 0 (by omega)
            simpa using this
          have hn1D : (n / b) % b ∈ D := by
            have := hnP.1 1 (by omega)
            simpa [pow_one] using this
          have hne : (n / b) % b ≠ n % b := by
            have h : n % b ≠ (n / b) % b := by simpa using (hnP.2 0 (by omega))
            intro hc
            exact h hc.symm
          have hm1D : (m / b) % b ∈ D := by
            have := hmP.1 1 (by omega)
            simpa [pow_one] using this
          have hmne : (m / b) % b ≠ n % b := by
            have h : m % b ≠ (m / b) % b := by simpa using (hmP.2 0 (by omega))
            intro hc
            exact h (by rw [← hmod, hc])
          have hlast : (n / b) % b = (m / b) % b :=
            (key ((n / b) % b) (n % b) hn1D h0D hne ((m / b) % b) hm1D hmne).symm
          have hquo : n / b = m / b := ih (n / b) (m / b) hn'lt hm'lt hn'P hm'P hlast
          have hnrec : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
          have hmrec : m = b * (m / b) + m % b := (Nat.div_add_mod m b).symm
          rw [hnrec, hmrec, hquo, hmod]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have hle : ((Finset.range (b ^ 0)).filter
          (fun n => (∀ i < 0, (n / b ^ i) % b ∈ D) ∧
            ∀ i, i + 1 < 0 → (n / b ^ i) % b ≠ (n / b ^ (i + 1)) % b)).card ≤ 1 := by
        have hsub : (Finset.range (b ^ 0)).filter
            (fun n => (∀ i < 0, (n / b ^ i) % b ∈ D) ∧
              ∀ i, i + 1 < 0 → (n / b ^ i) % b ≠ (n / b ^ (i + 1)) % b) ⊆ {0} := by
          intro x hx
          have hx' := Finset.mem_of_mem_filter x hx
          have : x < 1 := by simpa using hx'
          simp [Nat.lt_one_iff.mp this]
        calc ((Finset.range (b ^ 0)).filter
              (fun n => (∀ i < 0, (n / b ^ i) % b ∈ D) ∧
                ∀ i, i + 1 < 0 → (n / b ^ i) % b ≠ (n / b ^ (i + 1)) % b)).card
            ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
          _ = 1 := by simp
      omega
    · set S := (Finset.range (b ^ k)).filter
          (fun n => (∀ i < k, (n / b ^ i) % b ∈ D) ∧
            ∀ i, i + 1 < k → (n / b ^ i) % b ≠ (n / b ^ (i + 1)) % b) with hS
      have himg : ∀ n ∈ S, n % b ∈ D := by
        intro n hn
        have hnP := (Finset.mem_filter.mp hn).2
        have := hnP.1 0 hk
        simpa using this
      have hinj : ∀ n ∈ S, ∀ m ∈ S, n % b = m % b → n = m := by
        intro n hn m hm h
        have hnlt : n < b ^ k := Finset.mem_range.mp (Finset.mem_of_mem_filter n hn)
        have hmlt : m < b ^ k := Finset.mem_range.mp (Finset.mem_of_mem_filter m hm)
        have hnP := (Finset.mem_filter.mp hn).2
        have hmP := (Finset.mem_filter.mp hm).2
        exact inj k n m hnlt hmlt hnP hmP h
      have := Finset.card_le_card_of_injOn (fun n => n % b) himg hinj
      simpa [hS, hD] using this
  intro x1 hx1 x3 hx3 hcard hD2
  refine ⟨1/2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x9
  set A : Finset ℕ := (Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9)).filter
      (fun x10 => (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧
        ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) with hA
  set B : Finset ℕ := A.filter (fun x10 => Even x10 ∧
      ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)) with hB
  have hB2 : B.card ≤ 2 := by
    have hsub : B ⊆ (Finset.range (x1 ^ x9)).filter
        (fun n => (∀ i < x9, (n / x1 ^ i) % x1 ∈ x3) ∧
          ∀ i, i + 1 < x9 → (n / x1 ^ i) % x1 ≠ (n / x1 ^ (i + 1)) % x1) := by
      intro n hn
      rw [hB, hA] at hn
      have hmemA : n ∈ (Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9)).filter
          (fun x10 => (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧
            ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) :=
        (Finset.mem_filter.mp hn).1
      have hmem : n ∈ Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9) := (Finset.mem_filter.mp hmemA).1
      have hpred := (Finset.mem_filter.mp hmemA).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hmem).2,
        ⟨hpred.1, fun i hi => hpred.2 i (by omega) hi⟩⟩
    calc B.card ≤ ((Finset.range (x1 ^ x9)).filter
          (fun n => (∀ i < x9, (n / x1 ^ i) % x1 ∈ x3) ∧
            ∀ i, i + 1 < x9 → (n / x1 ^ i) % x1 ≠ (n / x1 ^ (i + 1)) % x1)).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := card_le_two x1 hx1 x3 hD2 x9
  have hB2' : (B.card : ℝ) ≤ 2 := by exact_mod_cast hB2
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hone : (1 : ℝ) ≤ ((1 : ℝ) + (A.card : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 1 + (A.card : ℝ)) (by norm_num)
  calc (B.card : ℝ) ≤ 2 := hB2'
    _ = 2 * 1 := by norm_num
    _ ≤ 2 * ((1 : ℝ) + (A.card : ℝ)) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hone (by norm_num)
    _ = 2 * ((1 : ℝ) + (A.card : ℝ)) ^ ((1 : ℝ) - 1 / 2) := by norm_num
