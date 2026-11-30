import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient

/- The quotients n / q inject the progression into a finite interval. Subtracting x / φ(q) then gives an elementary upper bound for this modulus range. -/
theorem Conjectures.Cuts.Task38d79dfabba0be0bd0e2a0f8 : (∀ (x1 : ℝ) (x2 x3 : ℕ), (100 : ℝ) ≤ x1 → (3 : ℕ) ≤ x2 → (2 / 3 : ℝ) * √x1 ≤ ↑x2 → ∑ x7 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with x7 ≡ x3 [MOD x2], ArithmeticFunction.vonMangoldt x7 - x1 / ↑x2.totient ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) := by
  intro x q a hx hq hxq
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])
  let s := Real.sqrt x
  let L := Real.log x
  let Q := Real.log (q : ℝ)
  change (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) - x / (q.totient : ℝ) ≤
    s * (L ^ 2 / (8 * Real.pi) + Q * L / (2 * Real.pi) +
      (3 / 4 : ℝ) * L + (1 / 2 : ℝ) * Q)
  have hx0 : 0 < x := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hs10 : 10 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; exact hx)
  have hs0 : 0 < s := by linarith
  have hsq : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hL4 : 4 ≤ L := by
    have hpow : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hexp : Real.exp 4 ≤ x := by
      rw [hpow]
      calc
        Real.exp 1 ^ 4 ≤ (3 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 4
        _ ≤ x := by norm_num; linarith
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hexp
  have hL0 : 0 ≤ L := by linarith
  have hcardNat : S.card ≤ ⌊x⌋₊ / q + 1 := by
    rw [← Finset.card_range (⌊x⌋₊ / q + 1)]
    apply Finset.card_le_card_of_injOn (fun n => n / q)
    · intro n hn
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2))
    · intro n hn m hm hnm
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn hm
      have hmod : Nat.mod n q = Nat.mod m q := hn.2.trans hm.2.symm
      change n / q = m / q at hnm
      rw [← Nat.div_add_mod n q, ← Nat.div_add_mod m q, hnm]
      change q * (m / q) + Nat.mod n q = q * (m / q) + Nat.mod m q
      rw [hmod]
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hcard : (S.card : ℝ) ≤ x / q + 1 := by
    have hcast : (S.card : ℝ) ≤ ((⌊x⌋₊ / q + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcardNat
    have hquot : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / (q : ℝ) := Nat.cast_div_le
    rw [Nat.cast_add, Nat.cast_one] at hcast
    exact hcast.trans (add_le_add
      (hquot.trans (div_le_div_of_nonneg_right hfloor hq0.le)) le_rfl)
  have hsum : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤ (x / q + 1) * L := by
    calc
      _ ≤ ∑ n ∈ S, L := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
        apply ArithmeticFunction.vonMangoldt_le_log.trans
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
          ((by exact_mod_cast hn.1.2 : (n : ℝ) ≤ ⌊x⌋₊).trans hfloor)
      _ = (S.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hL0
  have hmain : x / (q : ℝ) ≤ x / (q.totient : ℝ) := by
    have hφpos : (0 : ℝ) < q.totient := by
      exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
    have hφle : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    exact div_le_div_of_nonneg_left hx0.le hφpos hφle
  have hdiv : x / (q : ℝ) ≤ (3 / 2 : ℝ) * s := by
    apply (div_le_iff₀ hq0).2
    have h := mul_le_mul_of_nonneg_left hxq hs0.le
    nlinarith only [h, hsq]
  have hlogRatio : -(1 / 2 : ℝ) ≤ Real.log (2 / 3 : ℝ) := by
    have h : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith only [Real.add_one_le_exp (1 / 2)]
    have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2) h
    rw [Real.log_exp] at h'
    rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hQ : L / 2 - 1 / 2 ≤ Q := by
    have h := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2 / 3) hs0) hxq
    change Real.log ((2 / 3) * s) ≤ Q at h
    rw [Real.log_mul (by norm_num) hs0.ne'] at h
    have hslog : Real.log s = L / 2 := Real.log_sqrt hx0.le
    linarith only [h, hslog, hlogRatio]
  have hQ0 : 0 ≤ Q := by linarith
  have hfirst : L ^ 2 / 32 ≤ L ^ 2 / (8 * Real.pi) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [Real.pi_le_four])
  have hsecond : (L / 2 - 1 / 2) * L / 8 ≤ Q * L / (2 * Real.pi) := by
    calc
      _ ≤ Q * L / 8 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hQ hL0) (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hQ0 hL0)
        (by positivity) (by linarith [Real.pi_le_four])
  have hpoly : (8 / 5 : ℝ) * L - 3 / 2 ≤
      (3 / 32 : ℝ) * L ^ 2 + (15 / 16 : ℝ) * L - 1 / 4 := by
    nlinarith only [sq_nonneg (L - 4), hL4]
  have hR : (3 / 32 : ℝ) * L ^ 2 + (15 / 16 : ℝ) * L - 1 / 4 ≤
      L ^ 2 / (8 * Real.pi) + Q * L / (2 * Real.pi) + (3 / 4 : ℝ) * L + (1 / 2 : ℝ) * Q := by
    linarith only [hfirst, hsecond, hQ]
  calc
    _ ≤ (x / q + 1) * L - x / q := sub_le_sub hsum hmain
    _ = (x / q) * (L - 1) + L := by ring
    _ ≤ s * ((8 / 5 : ℝ) * L - 3 / 2) := by
      have h₁ := mul_le_mul_of_nonneg_right hdiv (by linarith only [hL4] : 0 ≤ L - 1)
      have h₂ := mul_le_mul_of_nonneg_right hs10 hL0
      nlinarith only [h₁, h₂]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpoly.trans hR) hs0.le
