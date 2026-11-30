import Mathlib

theorem Conjectures.Cuts.Task337d615f8aa953b0dd273b3b : (∀ (x1 x2 x3 : ℕ), Odd x1 → Odd x2 → |∑ x6 ∈ Finset.range (x3 + (1 : ℕ)) with x6 % ((2 : ℕ) * x1) = x2 % ((2 : ℕ) * x1), ArithmeticFunction.vonMangoldt x6 - ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)) with x6 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x6| ≤ Real.log ↑x3) := by
  intro m a n hm ha
  let S2 := (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m))
  let S1 := (Finset.range (n + 1)).filter (fun k => k % m = a % m)
  change |∑ k ∈ S2, ArithmeticFunction.vonMangoldt k - ∑ k ∈ S1, ArithmeticFunction.vonMangoldt k| ≤ Real.log (n : ℝ)
  have hsub : S2 ⊆ S1 := by
    intro k hk
    simp only [S2, S1, Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h1 := congrArg (fun t => t % m) hk.2
    simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left m 2)] using h1
  have hdiff :
      ∑ k ∈ S2, ArithmeticFunction.vonMangoldt k - ∑ k ∈ S1, ArithmeticFunction.vonMangoldt k =
        -(∑ k ∈ S1 \ S2, ArithmeticFunction.vonMangoldt k) := by
    have hsum := Finset.sum_sdiff (f := ArithmeticFunction.vonMangoldt) hsub
    linarith
  have hnonneg : 0 ≤ ∑ k ∈ S1 \ S2, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)
  rw [hdiff, abs_neg, abs_of_nonneg hnonneg]
  let P2 : Finset ℕ := (Finset.Icc 1 (Nat.log 2 n)).image (fun j => 2 ^ j)
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h2m
    obtain ⟨t, ht⟩ := hm
    obtain ⟨u, hu⟩ := h2m
    omega)
  have heven : ∀ k ∈ S1 \ S2, 2 ∣ k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
    simp only [S1, S2, Finset.mem_filter, Finset.mem_range] at hk1 hk2
    by_contra hnot
    have hkodd : k % 2 = 1 := by omega
    have haodd : a % 2 = 1 := by
      obtain ⟨t, ht⟩ := ha
      omega
    have hmod2 : k ≡ a [MOD 2] := hkodd.trans haodd.symm
    have hmodm : k ≡ a [MOD m] := hk1.2
    have hmod2m : k ≡ a [MOD 2 * m] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod2, hmodm⟩
    exact hk2 ⟨hk1.1, hmod2m⟩
  have hsupp : ∀ k ∈ S1 \ S2, ArithmeticFunction.vonMangoldt k ≠ 0 → k ∈ P2 := by
    intro k hk hne
    have hpp : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
    obtain ⟨p, j, hp, hj, hpk⟩ := hpp
    have hpnat : p.Prime := Nat.prime_iff.mpr hp
    have h2dvd : 2 ∣ p ^ j := hpk ▸ heven k hk
    have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    have hp2 : p = 2 := (((Nat.dvd_prime hpnat).mp h2p).resolve_left (by decide)).symm
    have hkj : 2 ^ j = k := hp2 ▸ hpk
    have hk_le : k ≤ n := by
      have hk1 := (Finset.mem_sdiff.mp hk).1
      simp only [S1, Finset.mem_filter, Finset.mem_range] at hk1
      omega
    have hn_ne : n ≠ 0 := by
      have h2pos : 0 < 2 ^ j := pow_pos (by decide) j
      omega
    have hj_le : j ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two hn_ne).mpr (hkj.le.trans hk_le)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hj_le⟩, hkj⟩
  have hsum_le :
      ∑ k ∈ S1 \ S2, ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ P2, ArithmeticFunction.vonMangoldt k := by
    calc
      ∑ k ∈ S1 \ S2, ArithmeticFunction.vonMangoldt k
          = ∑ k ∈ (S1 \ S2).filter (fun k => ArithmeticFunction.vonMangoldt k ≠ 0),
              ArithmeticFunction.vonMangoldt k := by
            rw [Finset.sum_filter_ne_zero]
      _ ≤ ∑ k ∈ P2, ArithmeticFunction.vonMangoldt k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            intro k hk
            obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
            exact hsupp k hk1 hk2
  have hP2_sum :
      ∑ k ∈ P2, ArithmeticFunction.vonMangoldt k = (Nat.log 2 n : ℝ) * Real.log 2 := by
    have hinj : Set.InjOn (fun j : ℕ => 2 ^ j) (Finset.Icc 1 (Nat.log 2 n) : Set ℕ) := by
      intro i _ j _ hij
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hij
    rw [Finset.sum_image hinj]
    have hterm : ∀ j ∈ Finset.Icc 1 (Nat.log 2 n),
        ArithmeticFunction.vonMangoldt (2 ^ j) = Real.log 2 := by
      intro j hj
      have hjpos : j ≠ 0 := by
        have := (Finset.mem_Icc.mp hj).1
        omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow hjpos,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  have hlog_bound : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hpow_le : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
      have hpow_pos : (0 : ℝ) < ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by positivity
      have hle := Real.log_le_log hpow_pos hpow_le
      simpa [Nat.cast_pow, Real.log_pow] using hle
  linarith [hsum_le, hP2_sum, hlog_bound]
