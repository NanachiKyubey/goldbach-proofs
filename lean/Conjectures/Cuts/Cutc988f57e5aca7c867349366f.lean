import Mathlib

/-!
Cut of L-goldbach-cut-097420353020d867d3bc0bf2 (moduli 31 to 105, x at least
10^12: the psi sum on a coprime residue class stays within x/(10080 log x) of
the coprime psi sum divided by phi(q)).

Blocker addressed: the parent compares psi(x; q, a) with the empirical mean
psi_q(x)/phi(q), where psi_q sums the von Mangoldt function over n up to x
coprime to q. Published explicit results (Bennett, Martin, O Bryant,
Rechnitzer, arXiv 1802.00085) are stated against x/phi(q) instead, and the
gap between the two normalisations is a statement about the Riemann zeta
function only. Treating both at once hides which input needs Dirichlet
L-functions and which does not.

Two premises, neither implying the parent alone:

* child 1 (L-function input, in the normalisation of the literature): for
  31 <= q <= 105, a coprime residue a and x >= 10^12,
  |psi(x; q, a) - x/phi(q)| <= x/(11200 log x).
* child 2 (zeta-only input, no residue class): for 31 <= q <= 105 and
  x >= 10^12, |psi_q(x) - x| <= phi(q) x/(100800 log x). Since psi_q differs
  from psi by the prime powers of primes dividing q (at most 3 log x in
  total), this is an explicit bound for psi(x) - x; at x = 10^12 with the
  smallest totient 12 it allows about 4.3 * 10^6, against sqrt(x) = 10^6.

Combination proved here: write
psi(x; q, a) - psi_q(x)/phi(q) = (psi(x; q, a) - x/phi(q)) + (x - psi_q(x))/phi(q),
apply the triangle inequality, and use 1/11200 + 1/100800 = 1/10080.

The budget is deliberately uneven: nine tenths go to the hard L-function
premise and one tenth to the zeta premise, which has room to spare.
-/

-- child 1 zh: L 函数输入：对 31 ≤ q ≤ 105、互素剩余类 a 与 x ≥ 10¹²，剩余类上的 ψ 和与 x/φ(q) 之差的绝对值不超过 x/(11200·log x)。
-- child 1 en: L-function input: for 31 <= q <= 105, a coprime residue a and x >= 10^12, the psi sum on the class differs from x/phi(q) by at most x/(11200 log x).
-- child 2 zh: 仅 ζ 函数输入：对 31 ≤ q ≤ 105 与 x ≥ 10¹²，与 q 互素的 n 上的 ψ 和与 x 之差的绝对值不超过 φ(q)·x/(100800·log x)。
-- child 2 en: Zeta-only input: for 31 <= q <= 105 and x >= 10^12, the psi sum over n coprime to q differs from x by at most phi(q) x/(100800 log x).

theorem Conjectures.Cuts.Cutc988f57e5aca7c867349366f
    (h₁ : (∀ (q a x : ℕ), (31 : ℕ) ≤ q → q ≤ (105 : ℕ) → a < q → a.Coprime q → (10 : ℕ) ^ (12 : ℕ) ≤ x →
      |∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q, ArithmeticFunction.vonMangoldt n - (↑x : ℝ) / (↑q.totient : ℝ)|
        ≤ (↑x : ℝ) / ((11200 : ℝ) * Real.log (↑x : ℝ))))
    (h₂ : (∀ (q x : ℕ), (31 : ℕ) ≤ q → q ≤ (105 : ℕ) → (10 : ℕ) ^ (12 : ℕ) ≤ x →
      |∑ n ∈ Finset.range (x + (1 : ℕ)) with n.Coprime q, ArithmeticFunction.vonMangoldt n - (↑x : ℝ)|
        ≤ (↑q.totient : ℝ) * (↑x : ℝ) / ((100800 : ℝ) * Real.log (↑x : ℝ)))) : (∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - (∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9.Coprime x1, ArithmeticFunction.vonMangoldt x9) / ↑x1.totient| ≤ ↑x3 / ((10080 : ℝ) * Real.log ↑x3)) := by
  intro q a x hq1 hq2 ha hcop hx
  have p1 := h₁ q a x hq1 hq2 ha hcop hx
  have p2 := h₂ q x hq1 hq2 hx
  have hphi : (0 : ℝ) < (↑q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hx' : (10 : ℝ) ^ (12 : ℕ) ≤ (↑x : ℝ) := by exact_mod_cast hx
  have hx1 : (1 : ℝ) < (↑x : ℝ) := by
    have : (1 : ℝ) < (10 : ℝ) ^ (12 : ℕ) := by norm_num
    linarith
  have hL : (0 : ℝ) < Real.log (↑x : ℝ) := Real.log_pos hx1
  generalize (∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q, ArithmeticFunction.vonMangoldt n) = A at p1 ⊢
  generalize (∑ n ∈ Finset.range (x + (1 : ℕ)) with n.Coprime q, ArithmeticFunction.vonMangoldt n) = S at p2 ⊢
  have e : A - S / (↑q.totient : ℝ)
      = (A - (↑x : ℝ) / (↑q.totient : ℝ)) + ((↑x : ℝ) - S) / (↑q.totient : ℝ) := by ring
  have b2 : |((↑x : ℝ) - S) / (↑q.totient : ℝ)|
      ≤ (↑x : ℝ) / ((100800 : ℝ) * Real.log (↑x : ℝ)) := by
    rw [abs_div, abs_of_pos hphi, div_le_iff₀ hphi, abs_sub_comm]
    calc |S - (↑x : ℝ)|
        ≤ (↑q.totient : ℝ) * (↑x : ℝ) / ((100800 : ℝ) * Real.log (↑x : ℝ)) := p2
      _ = (↑x : ℝ) / ((100800 : ℝ) * Real.log (↑x : ℝ)) * (↑q.totient : ℝ) := by ring
  rw [e]
  calc |(A - (↑x : ℝ) / (↑q.totient : ℝ)) + ((↑x : ℝ) - S) / (↑q.totient : ℝ)|
      ≤ |A - (↑x : ℝ) / (↑q.totient : ℝ)| + |((↑x : ℝ) - S) / (↑q.totient : ℝ)| := abs_add_le _ _
    _ ≤ (↑x : ℝ) / ((11200 : ℝ) * Real.log (↑x : ℝ))
          + (↑x : ℝ) / ((100800 : ℝ) * Real.log (↑x : ℝ)) := add_le_add p1 b2
    _ = (↑x : ℝ) / ((10080 : ℝ) * Real.log (↑x : ℝ)) := by
        field_simp
        ring
