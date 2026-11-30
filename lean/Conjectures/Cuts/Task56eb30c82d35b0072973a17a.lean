import Mathlib

/-!
Every summand is at most the logarithm of its index, hence at most twice the logarithm of the
modulus. The quotient of x-1 by the modulus injects the residue class into a range of q values.
-/

theorem Conjectures.Cuts.Task56eb30c82d35b0072973a17a : (∀ (x1 x2 : ℕ), (3 : ℕ) ≤ x1 → ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 ^ (2 : ℕ)) with x4 ≡ x2 [MOD x1], ArithmeticFunction.vonMangoldt x4 ≤ ↑x1 * ((2 : ℝ) * Real.log ↑x1)) := by
  intro q r hq
  have hq0 : 0 < q := by omega
  set s := (Finset.Icc 1 (q ^ 2)).filter (fun n => n ≡ r [MOD q]) with hs
  have hcard : s.card ≤ q := by
    rw [← Finset.card_range q]
    apply Finset.card_le_card_of_injOn (fun n => (n - 1) / q)
    · intro n hn
      obtain ⟨hn1, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      rw [Finset.mem_Icc] at hn1
      apply Finset.mem_coe.mpr
      apply Finset.mem_range.mpr
      apply Nat.div_lt_of_lt_mul
      have : q ^ 2 = q * q := sq q
      omega
    · intro n hn m hm h
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
      rw [Finset.mem_Icc] at hn1 hm1
      have e1 : n - 1 + 1 = n := by omega
      have e2 : m - 1 + 1 = m := by omega
      have hmod : n - 1 ≡ m - 1 [MOD q] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [e1, e2]
        exact hn2.trans hm2.symm
      have d1 := Nat.div_add_mod (n - 1) q
      have d2 := Nat.div_add_mod (m - 1) q
      have h' : (n - 1) / q = (m - 1) / q := h
      unfold Nat.ModEq at hmod
      rw [h', hmod] at d1
      omega
  have hlog : 0 ≤ 2 * Real.log (q : ℝ) := by
    have := Real.log_natCast_nonneg q
    linarith
  calc
    ∑ n ∈ s, ArithmeticFunction.vonMangoldt n ≤ ∑ _n ∈ s, 2 * Real.log (q : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn1, _⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_Icc] at hn1
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      have h0 : (0 : ℝ) < n := by exact_mod_cast hn1.1
      have hle : (n : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hn1.2
      calc
        Real.log (n : ℝ) ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log h0 hle
        _ = 2 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
    _ = (s.card : ℝ) * (2 * Real.log (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (2 * Real.log (q : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog
