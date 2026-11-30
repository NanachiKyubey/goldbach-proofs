import Mathlib

/-!
Cut of the even-modulus explicit bound (q even, 3 <= q <= 105, x >= 10^12,
error of psi(x; q, a) at most x / (3360 log x)).

Reduction used here: if q = 2m with m odd and a is coprime to q, then a is odd,
and an odd n satisfies n = a mod q exactly when n = a mod m. The terms of
psi(x; m, a) that are not in psi(x; q, a) are even, so only powers of two
contribute, and their total is at most log x. Since phi(2m) = phi(m), the case
q = 2 mod 4 follows from an odd-modulus bound with the slightly stronger constant
3361, because 3360 * 3361 * (log x)^2 <= x for x >= 10^12.

The remaining case 4 | q has no such reduction and is kept as its own premise.
-/

-- child 1 zh: 奇模数 3 ≤ m ≤ 52、x ≥ 10^12 时，ψ(x; m, a) 的误差不超过 x/(3361 log x)。
-- child 1 en: For odd moduli 3 ≤ m ≤ 52 and x ≥ 10^12, the error of psi(x; m, a) is at most x/(3361 log x).
-- child 2 zh: 模数被 4 整除（3 ≤ q ≤ 105）、x ≥ 10^12 时，误差不超过 x/(3360 log x)。
-- child 2 en: For moduli divisible by 4 with 3 ≤ q ≤ 105 and x ≥ 10^12, the error is at most x/(3360 log x).

theorem Conjectures.Cuts.Cut566529e7a39697e4e1231e92
    (hOdd : ∀ (m a x : ℕ), (3 : ℕ) ≤ m → m ≤ (52 : ℕ) → Odd m → a < m → a.Coprime m → (10 : ℕ) ^ (12 : ℕ) ≤ x → |∑ n ∈ Finset.range (x + (1 : ℕ)) with n % m = a % m, ArithmeticFunction.vonMangoldt n - ↑x / ↑m.totient| ≤ ↑x / ((3361 : ℝ) * Real.log ↑x))
    (hFour : ∀ (q a x : ℕ), (3 : ℕ) ≤ q → q ≤ (105 : ℕ) → (4 : ℕ) ∣ q → a < q → a.Coprime q → (10 : ℕ) ^ (12 : ℕ) ≤ x → |∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q, ArithmeticFunction.vonMangoldt n - ↑x / ↑q.totient| ≤ ↑x / ((3360 : ℝ) * Real.log ↑x)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  have even_dvd_two_pow : ∀ {n x : ℕ}, Even n → ArithmeticFunction.vonMangoldt n ≠ 0 →
      n ≤ x → n ∣ 2 ^ Nat.log 2 x := by
    intro n x hn hΛ hnx
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have h2 : 2 ∣ p ^ k := even_iff_two_dvd.mp hn
    have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    subst hp2
    exact pow_dvd_pow 2 (Nat.le_log_of_pow_le one_lt_two hnx)

  have even_sum_le : ∀ (x : ℕ), 1 ≤ x → ∀ (s : Finset ℕ),
      (∀ n ∈ s, Even n ∧ n ≤ x) →
      ∑ n ∈ s, ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
    intro x hx s hs
    rw [← Finset.sum_filter_ne_zero]
    have hsub : s.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
        (2 ^ Nat.log 2 x).divisors := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Nat.mem_divisors]
      exact ⟨even_dvd_two_pow (hs n hn.1).1 hn.2 (hs n hn.1).2, by positivity⟩
    calc ∑ n ∈ s.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ (2 ^ Nat.log 2 x).divisors, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log ((2 ^ Nat.log 2 x : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log x := by
          apply Real.log_le_log
          · exact_mod_cast (by positivity : 0 < 2 ^ Nat.log 2 x)
          · exact_mod_cast Nat.pow_log_le_self 2 (by omega)

  have log_sq_le : ∀ (x : ℝ), (10 : ℝ) ^ 12 ≤ x →
      3360 * 3361 * Real.log x ^ 2 ≤ x := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) < 10 ^ 12 by norm_num]
    set y : ℝ := x ^ (((8 : ℕ) : ℝ)⁻¹) with hy
    have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
    have hy8 : y ^ 8 = x := Real.rpow_inv_natCast_pow hx0 (by norm_num)
    have hlog : Real.log x ≤ y / ((8 : ℕ) : ℝ)⁻¹ :=
      Real.log_le_rpow_div hx0 (by norm_num)
    have hlog' : Real.log x ≤ 8 * y := by
      have : y / ((8 : ℕ) : ℝ)⁻¹ = 8 * y := by push_cast; field_simp
      linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hy31 : 31 ≤ y := by
      by_contra h
      push Not at h
      have : y ^ 8 < (31 : ℝ) ^ 8 := pow_lt_pow_left₀ h hy0 (by norm_num)
      rw [hy8] at this
      norm_num at this
      linarith
    have hy6 : (31 : ℝ) ^ 6 ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy31 6
    have hsq : Real.log x ^ 2 ≤ 64 * y ^ 2 := by nlinarith
    calc 3360 * 3361 * Real.log x ^ 2 ≤ 3360 * 3361 * (64 * y ^ 2) := by nlinarith
      _ ≤ y ^ 6 * y ^ 2 := by nlinarith
      _ = x := by rw [← hy8]; ring
  intro q a x hq3 hq105 hqe haq hcop hx
  obtain ⟨m, hm⟩ := hqe
  rcases Nat.even_or_odd m with hme | hmo
  · apply hFour q a x hq3 hq105 _ haq hcop hx
    obtain ⟨r, hr⟩ := hme
    exact ⟨r, by omega⟩
  -- q = 2 m with m odd
  have hq : q = 2 * m := by omega
  have hm3 : 3 ≤ m := by
    obtain ⟨r, hr⟩ := hmo
    omega
  have hm52 : m ≤ 52 := by omega
  have hcop2 : a.Coprime 2 := Nat.Coprime.coprime_dvd_right ⟨m, hq⟩ hcop
  have hcopm : a.Coprime m := Nat.Coprime.coprime_dvd_right ⟨2, by rw [hq, mul_comm]⟩ hcop
  have hao : Odd a := Nat.coprime_two_right.mp hcop2
  have hmpos : 0 < m := by omega
  have hcop' : (a % m).Coprime m := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec m a, Nat.gcd_comm]
    exact hcopm
  have hodd := hOdd m (a % m) x hm3 hm52 hmo (Nat.mod_lt a hmpos) hcop' hx
  rw [Nat.mod_mod] at hodd
  have htot : q.totient = m.totient := by
    rw [hq, Nat.totient_mul (Nat.coprime_two_left.mpr hmo), Nat.totient_two, one_mul]
  -- the two filtered sets
  set Sq := (Finset.range (x + 1)).filter (fun n => n % q = a % q) with hSq
  set Sm := (Finset.range (x + 1)).filter (fun n => n % m = a % m) with hSm
  have hsub : Sq ⊆ Sm := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hdvd : m ∣ q := ⟨2, by rw [hq, mul_comm]⟩
    rw [← Nat.mod_mod_of_dvd n hdvd, ← Nat.mod_mod_of_dvd a hdvd, hn.2]
  have hdiff : ∀ n ∈ Sm \ Sq, Even n ∧ n ≤ x := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨?_, by omega⟩
    rcases Nat.even_or_odd n with hne | hno
    · exact hne
    · exfalso
      apply hn.2
      refine ⟨hn.1.1, ?_⟩
      have h2 : n ≡ a [MOD 2] := by
        unfold Nat.ModEq
        rw [Nat.odd_iff.mp hno, Nat.odd_iff.mp hao]
      have hmm : n ≡ a [MOD m] := hn.1.2
      have := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr hmo)).mp ⟨h2, hmm⟩
      rw [← hq] at this
      exact this
  have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by norm_num)) hx
  have hT := even_sum_le x hx1 (Sm \ Sq) hdiff
  have hT0 : 0 ≤ ∑ n ∈ Sm \ Sq, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun i _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hsplit := Finset.sum_sdiff (f := fun n => ArithmeticFunction.vonMangoldt n) hsub
  have hxr : (10 : ℝ) ^ 12 ≤ (x : ℝ) := by exact_mod_cast hx
  have hL := log_sq_le (x : ℝ) hxr
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hgap : Real.log (x : ℝ) ≤ (x : ℝ) / (3360 * Real.log x) - (x : ℝ) / (3361 * Real.log x) := by
    have e : (x : ℝ) / (3360 * Real.log x) - (x : ℝ) / (3361 * Real.log x)
        = (x : ℝ) / (3360 * 3361 * Real.log x) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  show |∑ n ∈ Sq, ArithmeticFunction.vonMangoldt n - ↑x / ↑q.totient| ≤ ↑x / ((3360 : ℝ) * Real.log ↑x)
  change |∑ n ∈ Sm, ArithmeticFunction.vonMangoldt n - ↑x / ↑m.totient| ≤ _ at hodd
  rw [htot]
  have hrel : ∑ n ∈ Sq, ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ Sm, ArithmeticFunction.vonMangoldt n - ∑ n ∈ Sm \ Sq, ArithmeticFunction.vonMangoldt n := by
    linarith
  rw [hrel]
  have habs := abs_sub (∑ n ∈ Sm, ArithmeticFunction.vonMangoldt n - ↑x / ↑m.totient)
    (∑ n ∈ Sm \ Sq, ArithmeticFunction.vonMangoldt n)
  have hre : ∑ n ∈ Sm, ArithmeticFunction.vonMangoldt n - ∑ n ∈ Sm \ Sq, ArithmeticFunction.vonMangoldt n - ↑x / ↑m.totient
      = (∑ n ∈ Sm, ArithmeticFunction.vonMangoldt n - ↑x / ↑m.totient) - ∑ n ∈ Sm \ Sq, ArithmeticFunction.vonMangoldt n := by
    ring
  rw [hre]
  rw [abs_of_nonneg hT0] at habs
  linarith
