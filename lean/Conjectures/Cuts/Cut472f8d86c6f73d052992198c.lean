import Mathlib

-- child 1 en: Multiplicative weak abc bound on coprime triples when the sum is at most the square of the factored radical product.
-- child 1 zh: 当三元组和不超过各分量根积乘积的平方时，建立高质量互素三元组的乘积型弱 abc 界。
-- child 2 en: Multiplicative weak abc bound on coprime triples whose sum strictly exceeds the square of the factored radical product.
-- child 2 zh: 对三元组和严格大于各分量根积乘积平方的互素三元组，建立乘积型弱 abc 界。

theorem Conjectures.Cuts.Cut472f8d86c6f73d052992198c
    (h_sub : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ),
      ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 →
        x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 →
        x4 + x5 ≤ (x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ (2 : ℕ) →
        ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1)
    (h_sup : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ),
      ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 →
        x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 →
        (x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ (2 : ℕ) < x4 + x5 →
        ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1) :
    (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ),
      ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 →
        x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 →
        ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1) := by
  obtain ⟨B1, K1, hB1, hK1, N1, h1⟩ := h_sub
  obtain ⟨B2, K2, _hB2, _hK2, N2, h2⟩ := h_sup
  refine ⟨max B1 B2, max K1 K2, lt_of_lt_of_le hB1 (le_max_left B1 B2), lt_of_lt_of_le hK1 (le_max_left K1 K2), max N1 N2, ?_⟩
  intro a b ha hab hcop hN hrad_lt
  set R : ℕ := a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id
  have hR_pos : 1 ≤ R := by
    have p1 : 0 < a.primeFactors.prod id := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have p2 : 0 < b.primeFactors.prod id := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have p3 : 0 < (a + b).primeFactors.prod id := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos p1 p2) p3)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
  rcases le_or_gt (a + b) (R ^ 2) with hle | hgt
  · have hb1 := h1 a b ha hab hcop ((le_max_left N1 N2).trans hN) hrad_lt hle
    refine hb1.trans ?_
    exact mul_le_mul (le_max_left K1 K2) (Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left B1 B2))
      (Real.rpow_nonneg (by positivity) _) (le_trans hK1.le (le_max_left K1 K2))
  · have hb2 := h2 a b ha hab hcop ((le_max_right N1 N2).trans hN) hrad_lt hgt
    refine hb2.trans ?_
    exact mul_le_mul (le_max_right K1 K2) (Real.rpow_le_rpow_of_exponent_le hR1 (le_max_right B1 B2))
      (Real.rpow_nonneg (by positivity) _) (le_trans hK1.le (le_max_left K1 K2))
