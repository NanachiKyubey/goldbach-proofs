import Mathlib

-- Parent: L-goldbach-cut-d1a0655de05f4b03e80615bb, the two sided psi bound in progressions for q = 6, x at least 8 * 10^9.
-- Obstacle: the modulus carries a factor 2. For odd m we have totient (2 m) = totient m, and every n that is
-- congruent to a modulo m but not modulo 2 m is even, so only powers of 2 separate the two class sums.
-- Their total weight is at most log x, which is absorbed by a log x margin in the odd modulus bound.

-- child 1 zh: 对奇数 m 和与 2m 互素的 a，模 2m 与模 m 的同余类 von Mangoldt 和之差至多 log x（奇偶归约，初等，可复用于 q ≡ 2 (mod 4) 的各偶模层）。
-- child 1 en: For odd m and a coprime to 2m, the von Mangoldt class sums modulo 2m and modulo m differ by at most log x (parity reduction, elementary, reusable for every even layer with q ≡ 2 (mod 4)).
-- child 2 zh: 对与 3 互素的 a 和 x ≥ 8·10^9，模 3 同余类的 psi 误差至多 x/(840 log x) − log x（只剩奇素模 3 的解析输入）。
-- child 2 en: For a coprime to 3 and x at least 8 * 10^9, the psi error on the class modulo 3 is at most x/(840 log x) - log x (only the odd prime modulus 3 analytic input remains).

theorem Conjectures.Cuts.Cute9bf4786a8a73faca25d6fc3
    (h₁ : ∀ (m a x : ℕ), Odd m → a.Coprime (2 * m) →
      |(∑ n ∈ Finset.range (x + 1) with n % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt n) -
        ∑ n ∈ Finset.range (x + 1) with n % m = a % m, ArithmeticFunction.vonMangoldt n| ≤ Real.log x)
    (h₂ : ∀ (a x : ℕ), a.Coprime 3 → 8000000000 ≤ x →
      |(∑ n ∈ Finset.range (x + 1) with n % 3 = a % 3, ArithmeticFunction.vonMangoldt n) - (x : ℝ) / 2| ≤
        (x : ℝ) / (840 * Real.log x) - Real.log x) : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → (4 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x14 ∈ Finset.range (x3 + (1 : ℕ)) with x14 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x14 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a x _ _ _ hev _ h6 h4 _ hcop hx
  obtain ⟨r, hr⟩ := hev
  obtain rfl : q = 6 := by omega
  have hphi : Nat.totient 6 = 2 := by decide
  have hpar := h₁ 3 a x (by decide) hcop
  have hodd := h₂ a x (Nat.Coprime.coprime_dvd_right (by norm_num) hcop) hx
  rw [hphi, Nat.cast_ofNat]
  calc _ ≤ _ := abs_sub_le _
        (∑ n ∈ Finset.range (x + 1) with n % 3 = a % 3, ArithmeticFunction.vonMangoldt n) _
    _ ≤ Real.log x + ((x : ℝ) / (840 * Real.log x) - Real.log x) := add_le_add hpar hodd
    _ = _ := by ring
