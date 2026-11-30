import Mathlib

/-!
# Powers of the logarithm against fractional powers

This module compares `(Real.log x) ^ m` with fractional powers of `x`.

The pointwise input is the classical bound `Real.log x ≤ x ^ δ / δ` for
`1 ≤ x` and `0 < δ`, taken from the Mathlib lemma `Real.log_le_rpow_div`
(which only asks `0 ≤ x`); the slightly sharper form
`Real.log x ≤ (x ^ δ - 1) / δ` is also recorded.  Raising the bound to the
`m`-th power and multiplying by `x ^ a` gives the explicit estimate

`x ^ a * (Real.log x) ^ m ≤ x ^ (a + m * δ) / δ ^ m`   (`1 ≤ x`, `0 < δ`),

which is the form used to dominate explicit error budgets.  Choosing
`δ = (1 - a) / (m + 1)` turns that estimate into the asymptotic statement
`n ^ a * (Real.log n) ^ m ≤ ε * n` for all large `n` whenever `a < 1`, with an
explicit threshold obtained from a real threshold by `exists_nat_ge`.  The
convenience corollary for rational exponents `p / q` with `p < q` is
`nat_rpow_log_pow_little_o`.

Everything lives in `Conjectures.Goldbach.LogPowerLittleO_aux`; the bundled
statement is `Conjectures.Goldbach.LogPowerLittleO`.
-/

namespace Conjectures.Goldbach.LogPowerLittleO_aux

/-- The sharp form of the logarithm bound: for `1 ≤ x` and `0 < δ`,
`log x ≤ (x ^ δ - 1) / δ`.  This is `Real.log_le_sub_one_of_pos` applied to
`x ^ δ`, divided by `δ`. -/
theorem log_le_rpow_sub_one (δ x : ℝ) (hδ : 0 < δ) (hx : 1 ≤ x) :
    Real.log x ≤ (x ^ δ - 1) / δ := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)
  rw [Real.log_rpow hxpos δ] at h1
  exact (le_div_iff₀' hδ).mpr h1

/-- For `1 ≤ x` and `0 < δ`, the logarithm is at most `x ^ δ / δ`.  This is
the Mathlib lemma `Real.log_le_rpow_div`, which only asks `0 ≤ x`. -/
theorem log_le_rpow_mul (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ δ / δ :=
  Real.log_le_rpow_div (le_trans zero_le_one hx) hδ

/-- The `m`-th power of the logarithm bound. -/
theorem log_pow_le_rpow_pow (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : 1 ≤ x) :
    (Real.log x) ^ m ≤ (x ^ δ / δ) ^ m :=
  pow_le_pow_left₀ (Real.log_nonneg hx) (log_le_rpow_mul δ hδ x hx) m

/-- Explicit comparison of `x ^ a * (log x) ^ m` with a single power of `x`:
for `1 ≤ x` and `0 < δ`,
`x ^ a * (log x) ^ m ≤ x ^ (a + m * δ) / δ ^ m`. -/
theorem rpow_mul_log_pow_le (m : ℕ) (a δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : 1 ≤ x) :
    x ^ a * (Real.log x) ^ m ≤ x ^ (a + (m : ℝ) * δ) / δ ^ m := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have h2 := log_pow_le_rpow_pow m δ hδ x hx
  have h3 : (x ^ δ) ^ m = x ^ ((m : ℝ) * δ) := by
    rw [← Real.rpow_natCast (x ^ δ) m, ← Real.rpow_mul hx0 δ (m : ℝ), mul_comm δ (m : ℝ)]
  have h4 : (x ^ δ / δ) ^ m = x ^ ((m : ℝ) * δ) / δ ^ m := by rw [div_pow, h3]
  calc
    x ^ a * (Real.log x) ^ m ≤ x ^ a * (x ^ δ / δ) ^ m :=
      mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0 a)
    _ = x ^ a * (x ^ ((m : ℝ) * δ) / δ ^ m) := by rw [h4]
    _ = x ^ (a + (m : ℝ) * δ) / δ ^ m := by
      rw [← mul_div_assoc, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one hx) a ((m : ℝ) * δ)]

/-- Asymptotic form: for `a < 1` the quantity `n ^ a * (log n) ^ m` is
eventually at most `ε * n`.  The proof takes `δ = (1 - a) / (m + 1)` in
`rpow_mul_log_pow_le`, so that `b = a + m * δ < 1`, and then waits until
`n ^ (1 - b) ≥ 1 / (ε * δ ^ m)`. -/
theorem rpow_log_pow_little_o (m : ℕ) (a : ℝ) (ha : a < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ a * (Real.log (n : ℝ)) ^ m ≤ ε * (n : ℝ) := by
  set δ : ℝ := (1 - a) / ((m : ℝ) + 1) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    positivity
  have hδm : 0 < δ ^ m := pow_pos hδ m
  set b : ℝ := a + (m : ℝ) * δ with hbdef
  have hb : b < 1 := by
    have hma : 0 < 1 - a := sub_pos.mpr ha
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : (m : ℝ) * (1 - a) < (1 - a) * ((m : ℝ) + 1) := by
      have h := mul_lt_mul_of_pos_right (show (m : ℝ) < (m : ℝ) + 1 by linarith) hma
      rwa [mul_comm ((m : ℝ) + 1) (1 - a)] at h
    have hkey : (m : ℝ) * ((1 - a) / ((m : ℝ) + 1)) < 1 - a := by
      rw [← mul_div_assoc, div_lt_iff₀ hm1]
      exact hstep
    have hmul : (m : ℝ) * δ < 1 - a := by
      rw [hδdef]
      exact hkey
    rw [hbdef]
    linarith
  set r : ℝ := 1 - b with hrdef
  have hr : 0 < r := by linarith
  set T : ℝ := (1 / (ε * δ ^ m)) ^ (1 / r) with hTdef
  obtain ⟨N0, hN0⟩ := exists_nat_ge T
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hnN0 : N0 ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1r
  have hTN0 : T ≤ (N0 : ℝ) := by exact_mod_cast hN0
  have hT : T ≤ (n : ℝ) := hTN0.trans (by exact_mod_cast hnN0)
  have hbase : 0 ≤ 1 / (ε * δ ^ m) := by positivity
  have hTpow : T ^ r = 1 / (ε * δ ^ m) := by
    rw [hTdef, ← Real.rpow_mul hbase (1 / r) r, one_div_mul_cancel hr.ne', Real.rpow_one]
  have hnr : 1 / (ε * δ ^ m) ≤ (n : ℝ) ^ r := by
    rw [← hTpow]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hbase (1 / r)) hT hr.le
  have hkey2 : 1 ≤ ε * δ ^ m * (n : ℝ) ^ r := by
    have hpos : 0 < ε * δ ^ m := mul_pos hε hδm
    have h : 1 ≤ (n : ℝ) ^ r * (ε * δ ^ m) := (div_le_iff₀ hpos).mp hnr
    calc
      1 ≤ (n : ℝ) ^ r * (ε * δ ^ m) := h
      _ = ε * δ ^ m * (n : ℝ) ^ r := by ring
  have hnbpos : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hnpos b
  have hsplit : (n : ℝ) ^ b * (n : ℝ) ^ r = (n : ℝ) := by
    rw [← Real.rpow_add hnpos b r]
    have hbr : b + r = 1 := by rw [hrdef]; ring
    rw [hbr, Real.rpow_one]
  have hmain : (n : ℝ) ^ b ≤ ε * δ ^ m * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hkey2 hnbpos.le
    calc
      (n : ℝ) ^ b = (n : ℝ) ^ b * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ b * (ε * δ ^ m * (n : ℝ) ^ r) := hmul
      _ = ε * δ ^ m * ((n : ℝ) ^ b * (n : ℝ) ^ r) := by ring
      _ = ε * δ ^ m * (n : ℝ) := by rw [hsplit]
  have hfin : (n : ℝ) ^ b / δ ^ m ≤ ε * (n : ℝ) := by
    rw [div_le_iff₀ hδm]
    calc
      (n : ℝ) ^ b ≤ ε * δ ^ m * (n : ℝ) := hmain
      _ = ε * (n : ℝ) * δ ^ m := by ring
  exact (rpow_mul_log_pow_le m a δ hδ (n : ℝ) hn1r).trans hfin

/-- Convenience corollary with natural-number exponents: for `0 < q` and
`p < q`, the quantity `n ^ (p / q) * (log n) ^ m` is eventually at most
`ε * n`. -/
theorem nat_rpow_log_pow_little_o (m p q : ℕ) (hq : 0 < q) (hpq : p < q) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (Real.log (n : ℝ)) ^ m ≤ ε * (n : ℝ) := by
  refine rpow_log_pow_little_o m ((p : ℝ) / (q : ℝ)) ?_ ε hε
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hpq' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  exact (div_lt_one hqpos).mpr hpq'

end Conjectures.Goldbach.LogPowerLittleO_aux

/-- Bundled statement: the pointwise logarithm bound, the explicit comparison
of `x ^ a * (log x) ^ m` with a single power of `x`, and the asymptotic
consequence `n ^ a * (log n) ^ m ≤ ε * n` for `a < 1` and large `n`. -/
theorem Conjectures.Goldbach.LogPowerLittleO :
    (∀ (δ : ℝ), 0 < δ → ∀ x : ℝ, 1 ≤ x → Real.log x ≤ x ^ δ / δ) ∧
    (∀ (m : ℕ) (a δ : ℝ), 0 < δ → ∀ x : ℝ, 1 ≤ x →
      x ^ a * (Real.log x) ^ m ≤ x ^ (a + (m : ℝ) * δ) / δ ^ m) ∧
    (∀ (m : ℕ) (a : ℝ), a < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ a * (Real.log (n : ℝ)) ^ m ≤ ε * (n : ℝ)) :=
  ⟨Conjectures.Goldbach.LogPowerLittleO_aux.log_le_rpow_mul,
   Conjectures.Goldbach.LogPowerLittleO_aux.rpow_mul_log_pow_le,
   Conjectures.Goldbach.LogPowerLittleO_aux.rpow_log_pow_little_o⟩
