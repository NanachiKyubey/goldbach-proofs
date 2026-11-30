import Mathlib

-- child 1 zh: 初等的奇偶约化: 对奇数 m 与奇数 a, 模 2m 的 a 类与模 m 的 a 类的 von Mangoldt 质量之差至多 log x, 因为唯一的偶素数幂是 2 的幂。
-- child 1 en: Elementary parity reduction: for odd m and odd a, the von Mangoldt mass up to x of the class a mod 2m differs from that of the class a mod m by at most log x, because the only even prime powers are the powers of 2.
-- child 2 zh: 对奇模 3 ≤ m ≤ 52 的每个既约剩余类, 在 [10^10, 10^12] 上算术级数 psi 误差至多 4 sqrt(x)。
-- child 2 en: For every odd modulus 3 ≤ m ≤ 52 and every reduced class, the progression psi error on [10^10, 10^12] is at most 4 sqrt(x).
theorem Conjectures.Cuts.Cut1017bd37f8c921d44178be92
    (h₁ : ∀ (x1 x2 x3 : ℕ), Odd x1 → Odd x2 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % ((2 : ℕ) * x1) = x2 % ((2 : ℕ) * x1), ArithmeticFunction.vonMangoldt x12 - ∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12| ≤ Real.log ↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3)
    : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬(4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro q a x h3 h105 heven h4 haq hcop hx1 hx2
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k, by omega⟩
  have hmodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
    · exact absurd ⟨k, by omega⟩ h4
    · exact h
  have hm3 : 3 ≤ m := by
    obtain ⟨k, hk⟩ := hmodd
    omega
  have hm52 : m ≤ 52 := by omega
  have haodd : Odd a := by
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | h
    · exfalso
      have h2 : 2 ∣ Nat.gcd a (2 * m) := Nat.dvd_gcd ⟨k, by omega⟩ ⟨m, rfl⟩
      rw [hcop] at h2
      omega
    · exact h
  have hcopm : (a % m).Coprime m := by
    have ham : a.Coprime m := Nat.Coprime.coprime_mul_left_right hcop
    unfold Nat.Coprime at ham ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact ham
  have hlt : a % m < m := Nat.mod_lt _ (by omega)
  have hB := h₂ m (a % m) x hm3 hm52 hmodd hlt hcopm hx1 hx2
  rw [Nat.mod_mod] at hB
  have hA := h₁ m a x hmodd haodd
  have htot : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hmodd), Nat.totient_two, one_mul]
  rw [htot]
  have key := abs_sub_le (∑ x12 ∈ Finset.range (x + (1 : ℕ)) with x12 % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt x12) (∑ x12 ∈ Finset.range (x + (1 : ℕ)) with x12 % m = a % m, ArithmeticFunction.vonMangoldt x12) ((x : ℝ) / (m.totient : ℝ))
  linarith
