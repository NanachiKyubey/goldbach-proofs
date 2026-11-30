import Mathlib

theorem Conjectures.Cuts.Taskdd1f82384598b22fe4c76116 : (∀ (x1 x2 : ℕ), (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - ↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card / ↑x3) / ((1 : ℝ) - (1 : ℝ) / ↑x3) ^ (4 : ℕ) ≤ (27 / 2 : ℝ) * (↑x1 + (1 : ℝ)) ^ (2 : ℕ)) := by
  intro x1 x2
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hterm_nonneg : ∀ p ∈ (Finset.Ico 5 x1).filter Nat.Prime,
      (0 : ℝ) ≤ ((1 : ℝ) - ↑[(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card / ↑p) /
        ((1 : ℝ) - (1 : ℝ) / ↑p) ^ (4 : ℕ) := by
    intro p hp
    have hp5 : 5 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hcard_le : [(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card ≤ 4 :=
      List.toFinset_card_le _
    have hcard_r : ([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card : ℝ) ≤ (p : ℝ) := by
      have h4 : ([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card : ℝ) ≤ 4 := by
        exact_mod_cast hcard_le
      linarith
    have hnum : (0 : ℝ) ≤ 1 - ([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card : ℝ) / (p : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hcard_r
    have hden : (0 : ℝ) < (1 - (1 : ℝ) / (p : ℝ)) ^ (4 : ℕ) := by
      have h1 : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]
        linarith
      positivity
    exact div_nonneg hnum hden.le
  have hterm_le : ∀ p ∈ (Finset.Ico 5 x1).filter Nat.Prime,
      ((1 : ℝ) - ↑[(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card / ↑p) /
        ((1 : ℝ) - (1 : ℝ) / ↑p) ^ (4 : ℕ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ (2 : ℕ) := by
    intro p hp
    have hp5 : 5 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hsub2 : ({0, p - 2} : Finset ℕ) ⊆ [(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      rcases hy with rfl | rfl
      · left; rfl
      · right; left; rfl
    have hcard2_nat : 2 ≤ [(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card := by
      have hpair : ({0, p - 2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      linarith [Finset.card_le_card hsub2]
    have hcard2 : (2 : ℝ) ≤ ([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card : ℝ) := by
      exact_mod_cast hcard2_nat
    have hden_pos : (0 : ℝ) < (1 - (1 : ℝ) / (p : ℝ)) ^ (4 : ℕ) := by
      have h1 : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]
        linarith
      positivity
    rw [div_le_iff₀ hden_pos]
    have hnum_le : 1 - ([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card : ℝ) / (p : ℝ) ≤
        1 - 2 / (p : ℝ) := by
      have hdiv : (2 : ℝ) / (p : ℝ) ≤
          ([(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_right hcard2 (by linarith)
      linarith
    have hrhs : ((p : ℝ) / ((p : ℝ) - 1)) ^ (2 : ℕ) * (1 - (1 : ℝ) / (p : ℝ)) ^ (4 : ℕ) =
        ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hrhs]
    have hkey : 1 - 2 / (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hdiff : ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 - (1 - 2 / (p : ℝ)) = 1 / (p : ℝ) ^ 2 := by
        field_simp
        ring
      have hpos : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
      linarith
    exact le_trans hnum_le hkey
  have hprod_step1 : ∏ p ∈ (Finset.Ico 5 x1).filter Nat.Prime,
      ((1 : ℝ) - ↑[(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card / ↑p) /
        ((1 : ℝ) - (1 : ℝ) / ↑p) ^ (4 : ℕ) ≤
      ∏ p ∈ (Finset.Ico 5 x1).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ (2 : ℕ) := by
    have hgen : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
        (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
      intro s f g
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro hf hfg
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
        have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
              (fun p hp => hfg p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg (fun p hp => hf p (Finset.mem_insert_of_mem hp))) hga
    exact hgen _ _ _ hterm_nonneg hterm_le
  have hprod_step2 : ∏ p ∈ (Finset.Ico 5 x1).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ (2 : ℕ) ≤
      ∏ k ∈ Finset.Ico 5 x1, ((k : ℝ) / ((k : ℝ) - 1)) ^ (2 : ℕ) := by
    have hsplit := Finset.prod_sdiff (Finset.filter_subset Nat.Prime (Finset.Ico 5 x1))
      (f := fun k : ℕ => ((k : ℝ) / ((k : ℝ) - 1)) ^ (2 : ℕ))
    rw [← hsplit]
    have h1 : (1 : ℝ) ≤ ∏ k ∈ Finset.Ico 5 x1 \ (Finset.Ico 5 x1).filter Nat.Prime,
        ((k : ℝ) / ((k : ℝ) - 1)) ^ (2 : ℕ) := by
      have hgen1 : ∀ (s : Finset ℕ) (g : ℕ → ℝ),
          (∀ k ∈ s, (1 : ℝ) ≤ g k) → (1 : ℝ) ≤ ∏ k ∈ s, g k := by
        intro s g
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hg
          rw [Finset.prod_insert ha]
          have hga := hg a (Finset.mem_insert_self a s)
          have hgs := ih (fun k hk => hg k (Finset.mem_insert_of_mem hk))
          nlinarith
      refine hgen1 _ _ ?_
      intro k hk
      have hk5 : 5 ≤ k := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hk).1).1
      have hk_r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
      have hge1 : (1 : ℝ) ≤ (k : ℝ) / ((k : ℝ) - 1) := by
        rw [one_le_div (by linarith)]
        linarith
      nlinarith
    have h0 : (0 : ℝ) ≤ ∏ p ∈ (Finset.Ico 5 x1).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ (2 : ℕ) :=
      Finset.prod_nonneg (fun _ _ => by positivity)
    exact le_mul_of_one_le_left h0 h1
  have hprod_le : ∏ p ∈ (Finset.Ico 5 x1).filter Nat.Prime,
      ((1 : ℝ) - ↑[(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card / ↑p) /
        ((1 : ℝ) - (1 : ℝ) / ↑p) ^ (4 : ℕ) ≤
      (∏ k ∈ Finset.Ico 5 x1, ((k : ℝ) / ((k : ℝ) - 1))) ^ (2 : ℕ) := by
    calc ∏ p ∈ (Finset.Ico 5 x1).filter Nat.Prime,
          ((1 : ℝ) - ↑[(0 : ℕ), p - (2 : ℕ), x2 % p, (x2 + (2 : ℕ)) % p].toFinset.card / ↑p) /
            ((1 : ℝ) - (1 : ℝ) / ↑p) ^ (4 : ℕ)
        ≤ ∏ p ∈ (Finset.Ico 5 x1).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ (2 : ℕ) := hprod_step1
      _ ≤ ∏ k ∈ Finset.Ico 5 x1, ((k : ℝ) / ((k : ℝ) - 1)) ^ (2 : ℕ) := hprod_step2
      _ = (∏ k ∈ Finset.Ico 5 x1, ((k : ℝ) / ((k : ℝ) - 1))) ^ (2 : ℕ) := by
          rw [Finset.prod_pow]
  have htele : ∀ n : ℕ, 5 ≤ n →
      ∏ k ∈ Finset.Ico 5 n, ((k : ℝ) / ((k : ℝ) - 1)) = ((n : ℝ) - 1) / 4 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm, ih]
      have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      push_cast
      field_simp
      ring
  have hbase_nonneg : (0 : ℝ) ≤ ∏ k ∈ Finset.Ico 5 x1, ((k : ℝ) / ((k : ℝ) - 1)) := by
    refine Finset.prod_nonneg ?_
    intro k hk
    have hk5 : 5 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    exact div_nonneg (by linarith) (by linarith)
  have hbase_le : ∏ k ∈ Finset.Ico 5 x1, ((k : ℝ) / ((k : ℝ) - 1)) ≤ (x1 : ℝ) + 1 := by
    by_cases h5 : 5 ≤ x1
    · rw [htele x1 h5]
      have hx1_r : (5 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast h5
      linarith
    · have hemp : Finset.Ico 5 x1 = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.prod_empty]
      linarith [Nat.cast_nonneg (α := ℝ) x1]
  exact le_trans hprod_le (pow_le_pow_left₀ hbase_nonneg hbase_le 2)
