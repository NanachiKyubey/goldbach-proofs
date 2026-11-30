import Mathlib

-- child 1 zh: 在 GRH 下，对 73.2 ≤ y、模数 3 ≤ c 及每个偶的本原非主特征 χ₀ mod c（χ₀.IsPrimitive 且 χ₀(-1) = 1），扭曲 von Mangoldt 和的范数不超过 √y(log²y/(8π) + log c·log y/(2π) + 3/4·log y + 1/2·log c)。
-- child 1 en: Under GRH, for 73.2 <= y, conductor 3 <= c, and every even primitive non-principal character chi0 mod c, the twisted von Mangoldt sum satisfies the Grenie-Molteni bound.
-- child 2 zh: 在 GRH 下，对 73.2 ≤ y、模数 3 ≤ c 及每个奇的本原非主特征 χ₀ mod c（χ₀.IsPrimitive 且 χ₀(-1) = -1），扭曲 von Mangoldt 和的范数不超过 √y(log²y/(8π) + log c·log y/(2π) + 3/4·log y + 1/2·log c)。
-- child 2 en: Under GRH, for 73.2 <= y, conductor 3 <= c, and every odd primitive non-principal character chi0 mod c, the twisted von Mangoldt sum satisfies the Grenie-Molteni bound.

theorem Conjectures.Cuts.Cut171dd2e99751ce9513a7d031
    (hPrimEven : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3),
        73.2 ≤ x2 → (3 : ℕ) ≤ x3 → x5 ≠ (1 : DirichletCharacter ℂ x3) →
        x5.IsPrimitive → x5 (-1) = (1 : ℂ) →
        ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤
          √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (hPrimOdd : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3),
        73.2 ≤ x2 → (3 : ℕ) ≤ x3 → x5 ≠ (1 : DirichletCharacter ℂ x3) →
        x5.IsPrimitive → x5 (-1) = (-1 : ℂ) →
        ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤
          √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), 73.2 ≤ x2 → (3 : ℕ) ≤ x3 → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x d _ χ hx hd hχ
  have hc0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have : NeZero χ.conductor := ⟨hc0⟩
  set c : ℕ := χ.conductor
  set χ₀ : DirichletCharacter ℂ c := χ.primitiveCharacter
  have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ₀_ne1 : χ₀ ≠ 1 := by
    intro h
    change χ.primitiveCharacter = 1 at h
    exact hχ (by rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h,
      DirichletCharacter.changeLevel_one])
  have hc3 : 3 ≤ c := by
    have hc1 : c ≠ 1 := fun h1 =>
      hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
    have hc2 : c ≠ 2 := by
      intro hc2
      have h2 : DirichletCharacter.changeLevel (dvd_of_eq hc2) χ₀ = 1 := by
        ext a
        have ha1 : a = 1 := by
          apply Units.ext
          apply ZMod.val_injective 2
          have hlt : (a : ZMod 2).val < 2 := ZMod.val_lt (a : ZMod 2)
          have hne : (a : ZMod 2).val ≠ 0 := by
            intro h0
            have hz : (a : ZMod 2) = 0 := (ZMod.val_eq_zero _).mp h0
            exact a.ne_zero hz
          have h1 : ((1 : (ZMod 2)ˣ) : ZMod 2).val = 1 := by simp [ZMod.val_one]
          omega
        rw [ha1]
        simp
      exact hχ₀_ne1 ((DirichletCharacter.changeLevel_eq_one_iff (dvd_of_eq hc2)).mp h2)
    omega
  have hsq : χ₀ (-1 : ZMod c) ^ 2 = 1 := by
    rw [sq, ← map_mul]
    simp
  have hprim_bound :
      ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * χ₀ ↑n‖ ≤
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑c * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑c) := by
    rcases sq_eq_one_iff.mp hsq with hEven | hOdd
    · exact hPrimEven hGRH x c χ₀ hx hc3 hχ₀_ne1 hχ₀_prim hEven
    · exact hPrimOdd hGRH x c χ₀ hx hc3 hχ₀_ne1 hχ₀_prim hOdd
  set m : ℕ := d / c
  have hdc : c * m = d := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hd0 : 0 < d := by omega
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
  have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hd0 χ.conductor_dvd_level) hc_pos
  have sum_biUnion_le_nat : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ),
      (∀ b, 0 ≤ f b) → ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
    intro s t f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
  have hdefect :
      ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * (χ ↑n - χ₀ ↑n)‖ ≤
        (m.primeFactors.card : ℝ) * Real.log x := by
    set N : ℕ := ⌊x⌋₊
    have hx1 : 1 ≤ x := by linarith
    have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    let diff : ℕ → ℂ := fun n => (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * (χ ↑n - χ₀ ↑n)
    let S : Finset ℕ := Finset.Icc 1 N
    let B : Finset ℕ := m.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k))
    have hdiff_zero : ∀ n ∈ S, n ∉ B → diff n = 0 := by
      intro n hnS hnB
      by_cases hpp : IsPrimePow n
      · obtain ⟨p, k, (hp : Nat.Prime p), hkpos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
        by_cases hcop_d : Nat.Coprime (p ^ k) d
        · have his : IsCoprime ((p ^ k : ℕ) : ℤ) (d : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr hcop_d
          have heq : χ₀ (((p ^ k : ℕ) : ℤ) : ZMod c) = χ (((p ^ k : ℕ) : ℤ) : ZMod d) :=
            DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ his
          have heq' : χ (↑(p ^ k) : ZMod d) = χ₀ (↑(p ^ k) : ZMod c) := by
            simpa using heq.symm
          dsimp only [diff]
          rw [heq', sub_self, mul_zero]
        · by_cases hcop_c : Nat.Coprime (p ^ k) c
          · have hpd : p ∣ d := by
              by_contra hnd
              exact hcop_d ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
            have hpc : ¬ p ∣ c := fun hpc =>
              (hp.coprime_iff_not_dvd.mp (hcop_c.coprime_dvd_left (dvd_pow_self p hkpos.ne'))) hpc
            have hpm : p ∣ m := by
              have hdiv : p ∣ c * m := hdc ▸ hpd
              exact (hp.dvd_mul.mp hdiv).resolve_left hpc
            have hpmem : p ∈ m.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0.ne'⟩
            have hpkN : p ^ k ≤ N := (Finset.mem_Icc.mp hnS).2
            have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
            have hN_ne0 : N ≠ 0 := by omega
            have hklog : k ≤ Nat.log p N :=
              (Nat.le_log_iff_pow_le hp.one_lt hN_ne0).mpr hpkN
            have hinB : p ^ k ∈ B := by
              refine Finset.mem_biUnion.mpr ⟨p, hpmem, Finset.mem_image.mpr ⟨k, ?_, rfl⟩⟩
              exact Finset.mem_Icc.mpr ⟨hkpos, hklog⟩
            exact False.elim (hnB hinB)
          · have hnot_d : ¬ IsCoprime ((p ^ k : ℕ) : ℤ) (d : ℤ) := by
              intro h
              exact hcop_d (Int.isCoprime_iff_nat_coprime.mp h)
            have hnot_c : ¬ IsCoprime ((p ^ k : ℕ) : ℤ) (c : ℤ) := by
              intro h
              exact hcop_c (Int.isCoprime_iff_nat_coprime.mp h)
            have h1 : χ (↑(p ^ k) : ZMod d) = 0 := by
              simpa using (DirichletCharacter.apply_eq_zero_iff χ ((p ^ k : ℕ) : ℤ)).mpr hnot_d
            have h2 : χ₀ (↑(p ^ k) : ZMod c) = 0 := by
              simpa using (DirichletCharacter.apply_eq_zero_iff χ₀ ((p ^ k : ℕ) : ℤ)).mpr hnot_c
            dsimp only [diff]
            rw [h1, h2, sub_self, mul_zero]
      · have hv : ArithmeticFunction.vonMangoldt n = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        simp [diff, hv]
    have hsum_eq : ∑ n ∈ S, diff n = ∑ n ∈ S ∩ B, diff n := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := S) (fun n => n ∈ B) diff]
      have hrest : ∑ n ∈ S.filter (fun n => n ∉ B), diff n = 0 :=
        Finset.sum_eq_zero fun n hn =>
          hdiff_zero n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
      rw [hrest, add_zero, Finset.filter_mem_eq_inter]
    have hterm : ∀ n ∈ B, ‖diff n‖ ≤ Real.log (n.minFac : ℝ) := by
      intro n hnB
      obtain ⟨p, hpmem, hnImg⟩ := Finset.mem_biUnion.mp hnB
      obtain ⟨k, hkIcc, rfl⟩ := Finset.mem_image.mp hnImg
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpmem
      have hkpos : 0 < k := (Finset.mem_Icc.mp hkIcc).1
      have hpd : p ∣ d := (Nat.dvd_of_mem_primeFactors hpmem).trans (hdc ▸ dvd_mul_left m c)
      have hnot_d : ¬ IsCoprime ((p ^ k : ℕ) : ℤ) (d : ℤ) := by
        intro his
        have hcop : Nat.Coprime (p ^ k) d := Int.isCoprime_iff_nat_coprime.mp his
        have : p ∣ Nat.gcd (p ^ k) d := Nat.dvd_gcd (dvd_pow_self p hkpos.ne') hpd
        rw [hcop] at this
        exact hp.not_dvd_one this
      have hχzero : χ (↑(p ^ k) : ZMod d) = 0 := by
        simpa using (DirichletCharacter.apply_eq_zero_iff χ ((p ^ k : ℕ) : ℤ)).mpr hnot_d
      have hnormχ₀ : ‖χ₀ (↑(p ^ k) : ZMod c)‖ ≤ 1 := DirichletCharacter.norm_le_one χ₀ _
      have hnorm_sub : ‖χ (↑(p ^ k) : ZMod d) - χ₀ (↑(p ^ k) : ZMod c)‖ ≤ 1 := by
        rw [hχzero, zero_sub, norm_neg]
        exact hnormχ₀
      have hv : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow hkpos.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hvnn : 0 ≤ ArithmeticFunction.vonMangoldt (p ^ k) :=
        ArithmeticFunction.vonMangoldt_nonneg
      have hmin : (p ^ k).minFac = p := by
        have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
        have hmp : (p ^ k).minFac.Prime :=
          Nat.minFac_prime (Nat.one_lt_pow hkpos.ne' hp.one_lt).ne'
        have hdvd_p : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
        exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hmp.ne_one
      rw [hmin]
      calc
        ‖diff (p ^ k)‖ = ‖(↑(ArithmeticFunction.vonMangoldt (p ^ k)) : ℂ)‖ *
            ‖χ (↑(p ^ k) : ZMod d) - χ₀ (↑(p ^ k) : ZMod c)‖ := by simp [diff]
        _ = ArithmeticFunction.vonMangoldt (p ^ k) *
            ‖χ (↑(p ^ k) : ZMod d) - χ₀ (↑(p ^ k) : ZMod c)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hvnn]
        _ ≤ ArithmeticFunction.vonMangoldt (p ^ k) * 1 :=
            mul_le_mul_of_nonneg_left hnorm_sub hvnn
        _ = Real.log (p : ℝ) := by rw [mul_one, hv]
    have hp_bound : ∀ p ∈ m.primeFactors,
        ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
          Real.log (n.minFac : ℝ) ≤ Real.log x := by
      intro p hpmem
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpmem
      have h1 : ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
          Real.log (n.minFac : ℝ) ≤
          ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) := by
        refine (Finset.sum_image_le_of_nonneg ?_).trans_eq ?_
        · intro n _
          exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt n.minFac_pos)
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
          have hmin : (p ^ k).minFac = p := by
            have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
            have hmp : (p ^ k).minFac.Prime :=
              Nat.minFac_prime (Nat.one_lt_pow hkpos.ne' hp.one_lt).ne'
            exact (hp.eq_one_or_self_of_dvd _ (hmp.dvd_of_dvd_pow hdvd)).resolve_left hmp.ne_one
          rw [hmin]
      have h2 : ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) =
          (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
        simp [Finset.sum_const, Nat.card_Icc]
      have h3 : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log x := by
        by_cases hN0 : N = 0
        · simp [hN0, Real.log_nonneg hx1]
        · have hpow : (p : ℝ) ^ (Nat.log p N) ≤ x := by
            have hnat : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p hN0
            have hreal : ((p ^ Nat.log p N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
            simpa using hreal.trans hN_le
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          have hlog_pow : Real.log ((p : ℝ) ^ (Nat.log p N)) ≤ Real.log x :=
            Real.log_le_log (pow_pos hp_pos _) hpow
          simpa [Real.log_pow] using hlog_pow
      exact (h1.trans_eq h2).trans h3
    calc
      ‖∑ n ∈ S, diff n‖ = ‖∑ n ∈ S ∩ B, diff n‖ := by rw [hsum_eq]
      _ ≤ ∑ n ∈ S ∩ B, ‖diff n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ B, ‖diff n‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
          intro n _ _
          exact norm_nonneg _
      _ ≤ ∑ n ∈ B, Real.log (n.minFac : ℝ) :=
          Finset.sum_le_sum fun n hn => hterm n hn
      _ ≤ ∑ p ∈ m.primeFactors,
            ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
              Real.log (n.minFac : ℝ) := by
          refine sum_biUnion_le_nat m.primeFactors _ _ fun n => ?_
          exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt n.minFac_pos)
      _ ≤ ∑ _p ∈ m.primeFactors, Real.log x :=
          Finset.sum_le_sum fun p hp => hp_bound p hp
      _ = (m.primeFactors.card : ℝ) * Real.log x := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hsplit :
      (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n) =
        (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * χ₀ ↑n) +
          (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * (χ ↑n - χ₀ ↑n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have htri :
      ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n‖ ≤
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑c * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑c) +
        (m.primeFactors.card : ℝ) * Real.log x := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hprim_bound hdefect)
  have hpow_card : 2 ^ m.primeFactors.card ≤ m := by
    have h1 : ∏ _p ∈ m.primeFactors, 2 ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : ∏ p ∈ m.primeFactors, p ≤ m :=
      Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)
    simpa [Finset.prod_const] using h1.trans h2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hlog_pow : ((m.primeFactors.card : ℝ) * Real.log 2) ≤ Real.log (m : ℝ) := by
    have hpowR : ((2 : ℝ) ^ m.primeFactors.card) ≤ (m : ℝ) := by exact_mod_cast hpow_card
    calc
      (m.primeFactors.card : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m.primeFactors.card) := by
        rw [Real.log_pow]
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (pow_pos (by norm_num) _) hpowR
  have hlog_step :
      Real.log x ≤ √x * Real.log 2 * (Real.log x / (2 * Real.pi) + 1 / 2) := by
    have hx0 : 0 < x := by linarith
    have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hlog2_pos : 0 < Real.log 2 := by linarith
    by_cases hx83 : 83 ≤ x
    · have hsqrt83 : (9.11 : ℝ) ≤ √x := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ x := by norm_num; linarith
      have hlogx : 6 * Real.log 2 ≤ Real.log x := by
        calc
          6 * Real.log 2 = Real.log ((2 : ℝ) ^ (6 : ℕ)) := by
            rw [Real.log_pow]; norm_num
          _ ≤ Real.log x := Real.log_le_log (by norm_num) h64
      have hlogx_gt : (4.15 : ℝ) ≤ Real.log x := by nlinarith
      have hcoef : (1 : ℝ) ≤ √x * Real.log 2 * (1 / (2 * Real.pi)) := by
        have hden : 2 * Real.pi < 6.2832 := by linarith
        have hnum : 6.2832 < √x * Real.log 2 := by nlinarith
        rw [mul_one_div, one_le_div (by positivity)]
        linarith
      have hnonneg : 0 ≤ √x * Real.log 2 * (1 / 2) := by positivity
      have hdist : √x * Real.log 2 * (Real.log x / (2 * Real.pi) + 1 / 2) =
          (√x * Real.log 2 * (1 / (2 * Real.pi))) * Real.log x + √x * Real.log 2 * (1 / 2) := by
        ring
      rw [hdist]
      nlinarith
    · have hx_lt : x < 83 := not_le.mp hx83
      have hsqrt73 : (8.55 : ℝ) ≤ √x := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ x := by norm_num; linarith
      have h128 : x ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num; linarith
      have hlogx_lo : 6 * Real.log 2 ≤ Real.log x := by
        calc
          6 * Real.log 2 = Real.log ((2 : ℝ) ^ (6 : ℕ)) := by
            rw [Real.log_pow]; norm_num
          _ ≤ Real.log x := Real.log_le_log (by norm_num) h64
      have hlogx_hi : Real.log x ≤ 7 * Real.log 2 := by
        calc
          Real.log x ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) := Real.log_le_log hx0 h128
          _ = 7 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hfrac : (0.65 : ℝ) ≤ Real.log x / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hmid : (1.15 : ℝ) ≤ Real.log x / (2 * Real.pi) + 1 / 2 := by linarith
      have hprod12 : (5.92 : ℝ) ≤ √x * Real.log 2 := by nlinarith
      have hleft : Real.log x < 4.9 := by nlinarith
      have hright : (6.8 : ℝ) ≤ √x * Real.log 2 * (Real.log x / (2 * Real.pi) + 1 / 2) := by
        nlinarith [hprod12, hmid]
      linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hfactor_nn : 0 ≤ √x * (Real.log x / (2 * Real.pi) + 1 / 2) := by positivity
  have habsorb :
      (m.primeFactors.card : ℝ) * Real.log x ≤
        Real.log (m : ℝ) * (√x * (Real.log x / (2 * Real.pi) + 1 / 2)) := by
    have hcard_nn : 0 ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
    have h1 : (m.primeFactors.card : ℝ) * Real.log x ≤
        (m.primeFactors.card : ℝ) * (√x * Real.log 2 * (Real.log x / (2 * Real.pi) + 1 / 2)) :=
      mul_le_mul_of_nonneg_left hlog_step hcard_nn
    have h2 : (m.primeFactors.card : ℝ) * (√x * Real.log 2 * (Real.log x / (2 * Real.pi) + 1 / 2)) =
        ((m.primeFactors.card : ℝ) * Real.log 2) * (√x * (Real.log x / (2 * Real.pi) + 1 / 2)) := by
      ring
    have h3 : ((m.primeFactors.card : ℝ) * Real.log 2) * (√x * (Real.log x / (2 * Real.pi) + 1 / 2)) ≤
        Real.log (m : ℝ) * (√x * (Real.log x / (2 * Real.pi) + 1 / 2)) :=
      mul_le_mul_of_nonneg_right hlog_pow hfactor_nn
    exact h1.trans (h2 ▸ h3)
  have hlog_d : Real.log (d : ℝ) = Real.log (c : ℝ) + Real.log (m : ℝ) := by
    have hd_mul : (d : ℝ) = (c : ℝ) * (m : ℝ) := by exact_mod_cast hdc.symm
    rw [hd_mul, Real.log_mul (by linarith) (by linarith)]
  have hid :
      √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑c * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑c) +
        Real.log (m : ℝ) * (√x * (Real.log x / (2 * Real.pi) + 1 / 2)) =
      √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑d * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑d) := by
    rw [hlog_d]
    ring
  linarith [htri, habsorb, hid]
