import Mathlib

theorem Conjectures.Cuts.Task6d998c86cfa8e3897249cfdd : (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => (2 : ℝ) * x1 * ∏ x3 ∈ x2.primeFactors with (2 : ℕ) < x3, ((↑x3 : ℝ) - (1 : ℝ)) / ((↑x3 : ℝ) - (2 : ℝ)); ∀ (x3 : ℕ), (75 / 64 : ℝ) ≤ x2 x3) := by
  dsimp only
  let f : ℕ → ℝ := fun p => 1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2
  let factor : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then f p else 1
  let corr : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then (1 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0
  have hf_bounds : ∀ k : ℕ, 3 ≤ k → 0 ≤ f k ∧ f k ≤ 1 := by
    intro k hk
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : (1 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv1 : (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 := div_le_self zero_le_one hsq
    have hdiv0 : 0 ≤ (1 : ℝ) / ((k : ℝ) - 1) ^ 2 := by positivity
    dsimp only [f]
    exact ⟨by linarith, by linarith⟩
  have hprod01 : ∀ U : Finset ℕ, (∀ k ∈ U, 0 ≤ f k ∧ f k ≤ 1) →
      0 ≤ (∏ k ∈ U, f k) ∧ (∏ k ∈ U, f k) ≤ 1 := by
    intro U hU
    induction U using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      obtain ⟨ha0, ha1⟩ := hU a (Finset.mem_insert_self a s)
      obtain ⟨hs0, hs1⟩ := ih (fun k hk => hU k (Finset.mem_insert_of_mem hk))
      exact ⟨mul_nonneg ha0 hs0, le_trans (mul_le_mul_of_nonneg_right ha1 hs0) (by linarith)⟩
  have hfin_ge : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ 2 < p) →
      ({3, 5, 7} : Finset ℕ) ⊆ S → (75 / 128 : ℝ) ≤ ∏ p ∈ S, f p := by
    intro S hS h357
    have h357_val : ∏ p ∈ ({3, 5, 7} : Finset ℕ), f p = (175 / 256 : ℝ) := by
      have h3 : (3 : ℕ) ∉ ({5, 7} : Finset ℕ) := by decide
      have h5 : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
      rw [Finset.prod_insert h3, Finset.prod_insert h5, Finset.prod_singleton]
      dsimp only [f]
      norm_num
    let T : Finset ℕ := S \ {3, 5, 7}
    have hsplit : (∏ p ∈ T, f p) * ∏ p ∈ ({3, 5, 7} : Finset ℕ), f p = ∏ p ∈ S, f p :=
      Finset.prod_sdiff h357
    have hT_ge8 : ∀ p ∈ T, 8 ≤ p := by
      intro p hp
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with ⟨hpS, hp_not⟩
      obtain ⟨hp_prime, hp_gt2⟩ := hS p hpS
      by_contra! hp8
      rcases (by omega : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
        rfl | rfl | rfl | rfl | rfl
      · exact hp_not (Or.inl rfl)
      · exact (by decide : ¬ Nat.Prime 4) hp_prime
      · exact hp_not (Or.inr (Or.inl rfl))
      · exact (by decide : ¬ Nat.Prime 6) hp_prime
      · exact hp_not (Or.inr (Or.inr rfl))
    let m : ℕ := T.sup id + 1
    let I : Finset ℕ := Finset.Ico 8 (8 + m)
    have hTI : T ⊆ I := by
      intro p hp
      rw [Finset.mem_Ico]
      have hp8 : 8 ≤ p := hT_ge8 p hp
      have hpsup : p ≤ T.sup id := Finset.le_sup (f := id) hp
      omega
    have hI_split : (∏ k ∈ I \ T, f k) * (∏ p ∈ T, f p) = ∏ k ∈ I, f k :=
      Finset.prod_sdiff hTI
    have hrest_le1 : (∏ k ∈ I \ T, f k) ≤ 1 := by
      refine (hprod01 (I \ T) fun k hk => ?_).2
      have hkI : k ∈ I := (Finset.mem_sdiff.mp hk).1
      exact hf_bounds k (by have := (Finset.mem_Ico.mp hkI).1; omega)
    have hT_nonneg : 0 ≤ ∏ p ∈ T, f p := by
      refine (hprod01 T fun p hp => ?_).1
      exact hf_bounds p (by have := hT_ge8 p hp; omega)
    have hI_le_T : ∏ k ∈ I, f k ≤ ∏ p ∈ T, f p := by
      calc
        ∏ k ∈ I, f k = (∏ k ∈ I \ T, f k) * (∏ p ∈ T, f p) := hI_split.symm
        _ ≤ 1 * (∏ p ∈ T, f p) := mul_le_mul_of_nonneg_right hrest_le1 hT_nonneg
        _ = ∏ p ∈ T, f p := one_mul _
    have htel : ∀ r : ℕ, ∏ k ∈ Finset.Ico 8 (8 + r), f k =
        (6 : ℝ) / 7 * ((7 + (r : ℝ)) / (6 + (r : ℝ))) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.add_succ, Finset.prod_Ico_succ_top (by omega : 8 ≤ 8 + r), ih]
        dsimp only [f]
        push_cast
        rw [show (8 : ℝ) + (r : ℝ) - 1 = 7 + (r : ℝ) by ring]
        rw [show (6 : ℝ) + ((r : ℝ) + 1) = 7 + (r : ℝ) by ring]
        have h6 : (6 : ℝ) + (r : ℝ) ≠ 0 := by positivity
        have h7 : (7 : ℝ) + (r : ℝ) ≠ 0 := by positivity
        field_simp [h6, h7]
        ring
    have hI_ge : (6 : ℝ) / 7 ≤ ∏ k ∈ I, f k := by
      change (6 : ℝ) / 7 ≤ ∏ k ∈ Finset.Ico 8 (8 + m), f k
      rw [htel m]
      have h6pos : (0 : ℝ) < 6 + (m : ℝ) := by positivity
      have hfrac : (1 : ℝ) ≤ (7 + (m : ℝ)) / (6 + (m : ℝ)) :=
        (one_le_div h6pos).mpr (by linarith)
      linarith
    have hT_ge : (6 : ℝ) / 7 ≤ ∏ p ∈ T, f p := le_trans hI_ge hI_le_T
    rw [← hsplit, h357_val]
    linarith
  have hcorr_nonneg : ∀ p : ℕ, 0 ≤ corr p := by
    intro p
    dsimp only [corr]
    split_ifs
    · positivity
    · exact le_rfl
  have hcorr_summable : Summable corr := by
    have hbase : Summable (fun p : ℕ => (p : ℝ) ^ (-(2 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    refine Summable.of_nonneg_of_le hcorr_nonneg (fun p => ?_) (hbase.mul_left 4)
    dsimp only [corr]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hrw : (p : ℝ) ^ (-(2 : ℝ)) = 1 / (p : ℝ) ^ 2 := by
        rw [Real.rpow_neg hp0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      rw [hrw]
      rw [div_le_iff₀ hp1]
      have hsq : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      calc
        (1 : ℝ) = (1 / (p : ℝ) ^ 2) * (p : ℝ) ^ 2 := by field_simp [hp0.ne']
        _ ≤ (1 / (p : ℝ) ^ 2) * (4 * ((p : ℝ) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * (1 / (p : ℝ) ^ 2) * ((p : ℝ) - 1) ^ 2 := by ring
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hfactor_eq : ∀ p : ℕ, factor p = 1 - corr p := by
    intro p
    dsimp only [factor, f, corr]
    split_ifs <;> ring
  have hmult : Multipliable factor := by
    rw [funext hfactor_eq]
    exact multipliable_one_sub_of_summable hcorr_summable.norm
  have hs_ge : ∀ s : Finset ℕ, (75 / 128 : ℝ) ≤ ∏ p ∈ s, factor p := by
    intro s
    let A : Finset ℕ := s.filter (fun p => Nat.Prime p ∧ 2 < p)
    let S : Finset ℕ := (s ∪ {3, 5, 7}).filter (fun p => Nat.Prime p ∧ 2 < p)
    have hprod_s : ∏ p ∈ s, factor p = ∏ p ∈ A, f p := by
      dsimp only [factor, A]
      exact (Finset.prod_filter (s := s) (p := fun p => Nat.Prime p ∧ 2 < p) (f := f)).symm
    have hAS : A ⊆ S := Finset.filter_subset_filter _ Finset.subset_union_left
    have hSA_split : (∏ p ∈ S \ A, f p) * (∏ p ∈ A, f p) = ∏ p ∈ S, f p :=
      Finset.prod_sdiff hAS
    have hSA_le1 : (∏ p ∈ S \ A, f p) ≤ 1 := by
      refine (hprod01 (S \ A) fun k hk => ?_).2
      have hkS : k ∈ S := (Finset.mem_sdiff.mp hk).1
      have hk2 : 2 < k := (Finset.mem_filter.mp hkS).2.2
      exact hf_bounds k (by omega)
    have hA_nonneg : 0 ≤ ∏ p ∈ A, f p := by
      refine (hprod01 A fun k hk => ?_).1
      have hk2 : 2 < k := (Finset.mem_filter.mp hk).2.2
      exact hf_bounds k (by omega)
    have hS_le_A : ∏ p ∈ S, f p ≤ ∏ p ∈ A, f p := by
      calc
        ∏ p ∈ S, f p = (∏ p ∈ S \ A, f p) * (∏ p ∈ A, f p) := hSA_split.symm
        _ ≤ 1 * (∏ p ∈ A, f p) := mul_le_mul_of_nonneg_right hSA_le1 hA_nonneg
        _ = ∏ p ∈ A, f p := one_mul _
    have hS_primes : ∀ p ∈ S, Nat.Prime p ∧ 2 < p :=
      fun p hp => (Finset.mem_filter.mp hp).2
    have h357_sub : ({3, 5, 7} : Finset ℕ) ⊆ S := by
      intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_union_right s hp, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
    rw [hprod_s]
    exact le_trans (hfin_ge S hS_primes h357_sub) hS_le_A
  have hc0_ge : (75 / 128 : ℝ) ≤ ∏' p : ℕ, factor p :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hmult.hasProd hs_ge
  intro n
  have hloc_ge : (1 : ℝ) ≤ ∏ l ∈ n.primeFactors with 2 < l, ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
    refine Finset.prod_induction _ (fun x => (1 : ℝ) ≤ x) (fun a b ha hb => by nlinarith) le_rfl ?_
    intro l hl
    have hl2 : 2 < l := (Finset.mem_filter.mp hl).2
    have hlR : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    have hden : (0 : ℝ) < (l : ℝ) - 2 := by linarith
    exact (one_le_div hden).mpr (by linarith)
  have h2c0_ge : (75 / 64 : ℝ) ≤ 2 * ∏' p : ℕ, factor p := by linarith
  have h2c0_nonneg : (0 : ℝ) ≤ 2 * ∏' p : ℕ, factor p := by linarith
  change (75 / 64 : ℝ) ≤ (2 * ∏' p : ℕ, factor p) *
    ∏ l ∈ n.primeFactors with 2 < l, ((l : ℝ) - 1) / ((l : ℝ) - 2)
  calc
    (75 / 64 : ℝ) = (75 / 64 : ℝ) * 1 := by ring
    _ ≤ (2 * ∏' p : ℕ, factor p) * 1 := mul_le_mul_of_nonneg_right h2c0_ge zero_le_one
    _ ≤ (2 * ∏' p : ℕ, factor p) *
        ∏ l ∈ n.primeFactors with 2 < l, ((l : ℝ) - 1) / ((l : ℝ) - 2) :=
      mul_le_mul_of_nonneg_left hloc_ge h2c0_nonneg
