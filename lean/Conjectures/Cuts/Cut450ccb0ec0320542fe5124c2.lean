import Mathlib

/-!
Cut of the even-modulus tail bound (3 ≤ q ≤ 105 even, x ≥ 10^12, error at most x/(3360 log x)).

Transfer step (child 1, elementary, provable now): for odd m and odd a, an integer n ≡ a (mod m)
lies in the class a mod 2m exactly when n is odd, and the only even prime powers are powers of 2.
Hence the von Mangoldt masses of the class a mod 2m and of the class a mod m differ by at most
(number of powers of 2 up to x) times log 2, which is at most log x.  Since totient (2m) = totient m,
every modulus q = 2m with m odd reduces to the odd modulus m, at the cost of log x.

Residuals: child 2 is the odd-modulus bound for 3 ≤ m ≤ 51 with that log x margin removed from the
budget (the odd-modulus explicit input, as in Bennett, Martin, O'Bryant and Rechnitzer 2018);
child 3 is the genuinely 2-adic layer 4 ∣ q, which the transfer does not reach (characters
modulo 4 and 8 do not factor through an odd modulus).
-/

-- child 1 zh: 初等的奇偶约化：对奇数 m 与奇数 a，模 2m 的 a 类与模 m 的 a 类在 [0, x] 上的 von Mangoldt 质量之差至多 log x，因为唯一的偶素数幂是 2 的幂。
-- child 1 en: Elementary parity reduction: for odd m and odd a, the von Mangoldt mass up to x of the class a mod 2m differs from that of the class a mod m by at most log x, because the only even prime powers are the powers of 2.
-- child 2 zh: 奇模数 3 ≤ m ≤ 51、与 m 互素的 a、x ≥ 10^12：算术级数 psi 误差至多 x/(3360 log x) − log x（为奇偶约化预留 log x 的余量）。
-- child 2 en: Odd modulus 3 ≤ m ≤ 51, a coprime to m, x ≥ 10^12: the progression psi error is at most x/(3360 log x) − log x, leaving the log x margin used by the parity reduction.
-- child 3 zh: 2-adic 层：4 整除 q（3 ≤ q ≤ 105）、与 q 互素的 a、x ≥ 10^12 时，误差至多 x/(3360 log x)。
-- child 3 en: The 2-adic layer: for q divisible by 4 with 3 ≤ q ≤ 105, a coprime to q and x ≥ 10^12, the error is at most x/(3360 log x).

theorem Conjectures.Cuts.Cut450ccb0ec0320542fe5124c2
    (h₁ : ∀ (x1 x2 x3 : ℕ), Odd x1 → Odd x2 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % ((2 : ℕ) * x1) = x2 % ((2 : ℕ) * x1), ArithmeticFunction.vonMangoldt x12 - ∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12| ≤ Real.log ↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3)
    (h₃ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro q a x h3 h105 heven haq hcop hx
  by_cases h4 : (4 : ℕ) ∣ q
  · exact h₃ q a x h3 h105 h4 haq hcop hx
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
  have hm51 : m ≤ 51 := by
    obtain ⟨k, hk⟩ := hmodd
    omega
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
  have hB := h₂ m (a % m) x hm3 hm51 hmodd hlt hcopm hx
  rw [Nat.mod_mod] at hB
  have hA := h₁ m a x hmodd haodd
  have htot : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hmodd), Nat.totient_two, one_mul]
  rw [htot]
  have key := abs_sub_le (∑ x12 ∈ Finset.range (x + (1 : ℕ)) with x12 % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt x12) (∑ x12 ∈ Finset.range (x + (1 : ℕ)) with x12 % m = a % m, ArithmeticFunction.vonMangoldt x12) ((x : ℝ) / (m.totient : ℝ))
  linarith
