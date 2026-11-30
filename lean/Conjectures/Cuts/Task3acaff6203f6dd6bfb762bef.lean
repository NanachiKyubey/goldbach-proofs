import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient

theorem Conjectures.Cuts.Task3acaff6203f6dd6bfb762bef : (∀ (x1 : ℝ) (x2 x3 : ℕ), (100 : ℝ) ≤ x1 → (3 : ℕ) ≤ x2 → x3.Coprime x2 → x1 ≤ ↑x2 ^ (2 : ℕ) → ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with x8 ≡ x3 [MOD x2], ArithmeticFunction.vonMangoldt x8 - x1 / ↑x2.totient ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) := by
  intro x q a hx hq _ hxq
  have hx0 : 0 < x := by linarith
  have hNx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have he : Real.exp 2 ≤ x := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_pos 1
    nlinarith
  have hL2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) he
    rwa [Real.log_exp] at this
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hss : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hs10 : 10 ≤ Real.sqrt x := by nlinarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsq : Real.sqrt x ≤ q := by
    have := Real.sqrt_le_sqrt hxq
    rwa [Real.sqrt_sq hq0.le] at this
  have hcard : ((({n ∈ Finset.Icc 1 ⌊x⌋₊ | n ≡ a [MOD q]}).card : ℕ) : ℝ) ≤ Real.sqrt x + 1 := by
    have h1 : ({n ∈ Finset.Icc 1 ⌊x⌋₊ | n ≡ a [MOD q]}).card ≤ (Finset.range (⌊x⌋₊ / q + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun n => n / q)
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
        simp only [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
      · intro n hn m hm hnm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn hm
        have hmod : n % q = m % q := hn.2.trans hm.2.symm
        simp only at hnm
        rw [← Nat.div_add_mod n q, ← Nat.div_add_mod m q, hnm, hmod]
    rw [Finset.card_range] at h1
    have h2 : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ Real.sqrt x := by
      calc ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) / q := Nat.cast_div_le
        _ ≤ x / q := by gcongr
        _ ≤ Real.sqrt x := by
          rw [div_le_iff₀ hq0]
          nlinarith
    have h3 : ((({n ∈ Finset.Icc 1 ⌊x⌋₊ | n ≡ a [MOD q]}).card : ℕ) : ℝ) ≤ ((⌊x⌋₊ / q + 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h3
    linarith
  have hterm : ∀ n ∈ ({n ∈ Finset.Icc 1 ⌊x⌋₊ | n ≡ a [MOD q]}),
      ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
    · exact_mod_cast (by omega : 0 < n)
    · exact le_trans (by exact_mod_cast hn.1.2) hNx
  have hsum : ∑ n ∈ ({n ∈ Finset.Icc 1 ⌊x⌋₊ | n ≡ a [MOD q]}), ArithmeticFunction.vonMangoldt n
      ≤ (Real.sqrt x + 1) * Real.log x := by
    calc _ ≤ ∑ n ∈ ({n ∈ Finset.Icc 1 ⌊x⌋₊ | n ≡ a [MOD q]}), Real.log x := Finset.sum_le_sum hterm
      _ = ((({n ∈ Finset.Icc 1 ⌊x⌋₊ | n ≡ a [MOD q]}).card : ℕ) : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt x + 1) * Real.log x := by gcongr
  have hphi : 0 ≤ x / (q.totient : ℝ) := by positivity
  have hlq : Real.log x / 2 ≤ Real.log q := by
    have := Real.log_le_log hx0 hxq
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hL0 : 0 ≤ Real.log x := by linarith
  have hlq0 : 0 ≤ Real.log q := by linarith
  have e1 : Real.log x ^ 2 / 32 ≤ Real.log x ^ 2 / (8 * Real.pi) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have e2 : Real.log q * Real.log x / 8 ≤ Real.log q * Real.log x / (2 * Real.pi) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hR : Real.log x ^ 2 / 32 + Real.log x * Real.log x / 16 + 3 / 4 * Real.log x
      + Real.log x / 4 ≤ Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi)
      + 3 / 4 * Real.log x + 1 / 2 * Real.log q := by
    have : Real.log x * Real.log x / 16 ≤ Real.log q * Real.log x / 8 := by nlinarith
    linarith
  have hsL : 20 ≤ Real.sqrt x * Real.log x := by nlinarith
  have hA : (Real.sqrt x + 1) * Real.log x ≤ Real.sqrt x * (Real.log x ^ 2 / 32
      + Real.log x * Real.log x / 16 + 3 / 4 * Real.log x + Real.log x / 4) := by
    nlinarith [mul_le_mul_of_nonneg_right hsL hL0]
  have hB := mul_le_mul_of_nonneg_left hR hs0
  linarith
