import Mathlib

/-!
# Goldbach.ExceptionalAuxReal

Elementary real-variable estimates used by `Goldbach.Exceptional`.  Mathlib only.

The real parameter `t` plays the role of `N^(1/12)`, so that
`N = t^12`, `Q0 ≈ t^4 / 2`, `Q ≈ t^8`, `√N = t^6`, `N^(5/6) = t^10`, `N^(3/4) = t^9`,
`N^(2/3) = t^8`.  All statements are explicit polynomial inequalities in `t` and
`L = log N`, valid for `t ≥ 16` (that is, `N ≥ 16^12`).

Everything lives in the namespace `Goldbach.Exc` so that no name can collide with the other
`Goldbach` modules.
-/

namespace Goldbach.Exc

/-! ### Real powers -/

theorem rpow_twelfth_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (r : ℝ)
    (hr : (1 / 12 : ℝ) * (k : ℝ) = r) : (x ^ (1 / 12 : ℝ)) ^ k = x ^ r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hr]

theorem rpow_quarter_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (r : ℝ)
    (hr : (1 / 4 : ℝ) * (k : ℝ) = r) : (x ^ (1 / 4 : ℝ)) ^ k = x ^ r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hr]

theorem pow_rpow_eq (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (r s : ℝ) (hr : (k : ℝ) * r = s) :
    (x ^ k) ^ r = x ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hr]

theorem rpow_quarter_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ≤ t ^ 4) :
    x ^ (1 / 4 : ℝ) ≤ t := by
  have h1 : x ^ (1 / 4 : ℝ) ≤ (t ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hx h (by norm_num)
  have h2 : (t ^ 4) ^ (1 / 4 : ℝ) = t := by
    rw [pow_rpow_eq t ht 4 (1 / 4) 1 (by norm_num), Real.rpow_one]
  linarith

theorem rpow_three_quarter_ge {y t : ℝ} (ht : 0 ≤ t) (h : t ^ 4 / 2 ≤ y) :
    t ^ 3 / 8 ≤ y ^ (3 / 4 : ℝ) := by
  have h0 : (0 : ℝ) ≤ t / 2 := by positivity
  have h4 : (0 : ℝ) ≤ t ^ 4 := by positivity
  have h1 : (t / 2) ^ 4 ≤ y := by
    have e : (t / 2) ^ 4 = t ^ 4 / 16 := by ring
    rw [e]
    linarith
  have h2 : ((t / 2) ^ 4) ^ (3 / 4 : ℝ) ≤ y ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : ((t / 2) ^ 4) ^ (3 / 4 : ℝ) = (t / 2) ^ 3 := by
    rw [pow_rpow_eq (t / 2) h0 4 (3 / 4) ((3 : ℕ) : ℝ) (by norm_num), Real.rpow_natCast]
  have h5 : (t / 2) ^ 3 = t ^ 3 / 8 := by ring
  linarith

/-- If `a^4 - b^4 = 1` with `a > 0`, `b ≥ 0`, then `a - b ≥ 1 / (4 a^3)`. -/
theorem quartic_gap {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : a ^ 4 - b ^ 4 = 1) :
    2 / a ^ 3 ≤ 8 * a - 8 * b := by
  rw [div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + b ^ 2) := by positivity
  have e : (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + b ^ 2) = 3 * a ^ 4 - 4 * a ^ 3 * b + b ^ 4 := by
    ring
  have e2 : (8 * a - 8 * b) * a ^ 3 = 8 * a ^ 4 - 8 * a ^ 3 * b := by ring
  rw [e2]
  rw [e] at h0
  linarith

theorem quarter_step {x : ℝ} (hx : 0 ≤ x) :
    2 / (x + 1) ^ (3 / 4 : ℝ) ≤ 8 * (x + 1) ^ (1 / 4 : ℝ) - 8 * x ^ (1 / 4 : ℝ) := by
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith
  have ha0 : 0 < (x + 1) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hb0 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx _
  have ha4 : ((x + 1) ^ (1 / 4 : ℝ)) ^ 4 = x + 1 := by
    rw [rpow_quarter_pow (x + 1) hx1 4 1 (by norm_num), Real.rpow_one]
  have hb4 : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    rw [rpow_quarter_pow x hx 4 1 (by norm_num), Real.rpow_one]
  have hc : (x + 1) ^ (3 / 4 : ℝ) = ((x + 1) ^ (1 / 4 : ℝ)) ^ 3 :=
    (rpow_quarter_pow (x + 1) hx1 3 (3 / 4) (by norm_num)).symm
  rw [hc]
  exact quartic_gap ha0 hb0 (by rw [ha4, hb4]; ring)

/-- `∑_{q ≤ n} 2 q^{-3/4} ≤ 8 n^{1/4}`. -/
theorem sum_rpow_le (n : ℕ) :
    ∑ q ∈ Finset.Icc 1 n, 2 / (q : ℝ) ^ (3 / 4 : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    positivity
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have key := quarter_step (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
    push_cast
    linarith

/-! ### The parameters -/

/-- `t = N^(1/12)`. -/
noncomputable def tpar (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 12 : ℝ)

/-- `Q0 = ⌊t^4 / 2⌋`, about `N^(1/3) / 2`. -/
noncomputable def Q0par (N : ℕ) : ℕ := ⌊tpar N ^ 4 / 2⌋₊

theorem tpar_nonneg (N : ℕ) : 0 ≤ tpar N := Real.rpow_nonneg (Nat.cast_nonneg N) _

theorem tpar_pow12 (N : ℕ) : tpar N ^ 12 = (N : ℝ) := by
  have h := rpow_twelfth_pow (N : ℝ) (Nat.cast_nonneg N) 12 1 (by norm_num)
  rw [Real.rpow_one] at h
  exact h

theorem tpar_pow9 (N : ℕ) : tpar N ^ 9 = (N : ℝ) ^ (3 / 4 : ℝ) :=
  rpow_twelfth_pow (N : ℝ) (Nat.cast_nonneg N) 9 (3 / 4) (by norm_num)

theorem tpar_pow8 (N : ℕ) : tpar N ^ 8 = (N : ℝ) ^ (2 / 3 : ℝ) :=
  rpow_twelfth_pow (N : ℝ) (Nat.cast_nonneg N) 8 (2 / 3) (by norm_num)

theorem tpar_pow6 (N : ℕ) : tpar N ^ 6 = (N : ℝ) ^ (1 / 2 : ℝ) :=
  rpow_twelfth_pow (N : ℝ) (Nat.cast_nonneg N) 6 (1 / 2) (by norm_num)

theorem tpar_ge {N : ℕ} (hN : 16 ^ 12 ≤ N) : 16 ≤ tpar N := by
  have h1 : (16 : ℝ) ^ 12 ≤ tpar N ^ 12 := by
    rw [tpar_pow12]
    exact_mod_cast hN
  exact (pow_le_pow_iff_left₀ (by norm_num) (tpar_nonneg N) (by norm_num)).mp h1

theorem log_le_tpar (N : ℕ) : Real.log N ≤ 12 * tpar N := by
  have h := Real.log_le_rpow_div (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 12)
  have h' : (N : ℝ) ^ (1 / 12 : ℝ) / (1 / 12) = 12 * tpar N := by
    unfold tpar
    ring
  rw [h'] at h
  exact h

theorem one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_three]

/-- All the facts about the parameters that the assembly uses, for `N ≥ 16^12`. -/
theorem par_facts {N : ℕ} (hN : 16 ^ 12 ≤ N) :
    16 ≤ tpar N ∧ (N : ℝ) = tpar N ^ 12 ∧ 1 ≤ Real.log N ∧ Real.log N ≤ 12 * tpar N ∧
    2 ≤ Q0par N ∧ (Q0par N : ℝ) ≤ tpar N ^ 4 / 2 ∧ tpar N ^ 4 / 2 < (Q0par N : ℝ) + 1 ∧
    (Q0par N : ℝ) ^ (1 / 4 : ℝ) ≤ tpar N := by
  have ht : 16 ≤ tpar N := tpar_ge hN
  have ht0 : 0 ≤ tpar N := by linarith
  have h4 : (0 : ℝ) ≤ tpar N ^ 4 / 2 := by positivity
  have h65536 : (65536 : ℝ) ≤ tpar N ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) ht 4
    norm_num at h
    exact h
  have hQle : (Q0par N : ℝ) ≤ tpar N ^ 4 / 2 := Nat.floor_le h4
  have hQlt : tpar N ^ 4 / 2 < (Q0par N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ2 : 2 ≤ Q0par N := by
    show 2 ≤ ⌊tpar N ^ 4 / 2⌋₊
    apply Nat.le_floor
    push_cast
    linarith
  have hQq : (Q0par N : ℝ) ^ (1 / 4 : ℝ) ≤ tpar N :=
    rpow_quarter_le (Nat.cast_nonneg _) ht0 (by linarith)
  exact ⟨ht, (tpar_pow12 N).symm, one_le_log (le_trans (by norm_num) hN), log_le_tpar N, hQ2,
    hQle, hQlt, hQq⟩

/-! ### The three pieces of the sup bound -/

/-- The `Λ` major-arc error at `q ≤ 2 t^8`, `|β| ≤ 1/(t^8 q)` is at most `12 K t^10 log² N`. -/
theorem est1 {K t x y b : ℝ} (hK : 0 ≤ K) (ht : 2 ≤ t) (hx : x = t ^ 12) (hy1 : 1 ≤ y)
    (hy2 : y ≤ 2 * t ^ 8) (hb : b ≤ 1 / (t ^ 8 * y)) :
    K * (1 + x * b) * Real.sqrt (y * x) * (Real.log (2 * y * x)) ^ 2 ≤
      12 * K * t ^ 10 * (Real.log x) ^ 2 := by
  subst hx
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := by linarith
  have ht4 : 16 ≤ t ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht 4
    norm_num at h
    exact h
  have ht8 : 0 < t ^ 8 := by positivity
  have ht12 : 0 < t ^ 12 := by positivity
  have hx1 : 1 ≤ t ^ 12 := one_le_pow₀ (by linarith)
  have hb' : b * (t ^ 8 * y) ≤ 1 := by
    have h := hb
    rwa [le_div_iff₀ (by positivity)] at h
  have h1 : t ^ 12 * b ≤ t ^ 4 / y := by
    rw [le_div_iff₀ hy0]
    calc t ^ 12 * b * y = t ^ 4 * (b * (t ^ 8 * y)) := by ring
      _ ≤ t ^ 4 * 1 := mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = t ^ 4 := mul_one _
  have hs0 : 0 ≤ Real.sqrt (y * t ^ 12) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (y * t ^ 12) ≤ 2 * t ^ 10 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc y * t ^ 12 ≤ 2 * t ^ 8 * t ^ 12 := mul_le_mul_of_nonneg_right hy2 ht12.le
      _ = 2 * t ^ 20 := by ring
      _ ≤ 4 * t ^ 20 := by
        have : 0 < t ^ 20 := by positivity
        linarith
      _ = (2 * t ^ 10) ^ 2 := by ring
  have hs2 : Real.sqrt (y * t ^ 12) ≤ y * t ^ 6 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc y * t ^ 12 = y * 1 * t ^ 12 := by ring
      _ ≤ y * y * t ^ 12 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy1 hy0.le) ht12.le
      _ = (y * t ^ 6) ^ 2 := by ring
  have hsy : Real.sqrt (y * t ^ 12) / y ≤ t ^ 6 := by
    rw [div_le_iff₀ hy0]
    linarith
  have h2 : (1 + t ^ 12 * b) * Real.sqrt (y * t ^ 12) ≤ 3 * t ^ 10 := by
    calc (1 + t ^ 12 * b) * Real.sqrt (y * t ^ 12)
        ≤ (1 + t ^ 4 / y) * Real.sqrt (y * t ^ 12) :=
          mul_le_mul_of_nonneg_right (by linarith) hs0
      _ = Real.sqrt (y * t ^ 12) + t ^ 4 * (Real.sqrt (y * t ^ 12) / y) := by ring
      _ ≤ 2 * t ^ 10 + t ^ 4 * t ^ 6 := by
          have := mul_le_mul_of_nonneg_left hsy (by positivity : (0 : ℝ) ≤ t ^ 4)
          linarith
      _ = 3 * t ^ 10 := by ring
  have hyx : 1 ≤ y * t ^ 12 := by
    have := mul_le_mul hy1 hx1 zero_le_one hy0.le
    linarith
  have hl0 : 0 ≤ Real.log (2 * y * t ^ 12) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (2 * y * t ^ 12) ≤ 2 * Real.log (t ^ 12) := by
    have h4t : 4 * t ^ 8 ≤ t ^ 12 := by
      have := mul_le_mul_of_nonneg_left ht4 ht8.le
      calc 4 * t ^ 8 ≤ t ^ 8 * 16 := by linarith
        _ ≤ t ^ 8 * t ^ 4 := this
        _ = t ^ 12 := by ring
    have h3 : 2 * y * t ^ 12 ≤ (t ^ 12) ^ 2 := by
      calc 2 * y * t ^ 12 ≤ 2 * (2 * t ^ 8) * t ^ 12 :=
            mul_le_mul_of_nonneg_right (by linarith) ht12.le
        _ = 4 * t ^ 8 * t ^ 12 := by ring
        _ ≤ t ^ 12 * t ^ 12 := mul_le_mul_of_nonneg_right h4t ht12.le
        _ = (t ^ 12) ^ 2 := by ring
    have h4 : Real.log (2 * y * t ^ 12) ≤ Real.log ((t ^ 12) ^ 2) :=
      Real.log_le_log (by positivity) h3
    have h5 : Real.log ((t ^ 12) ^ 2) = 2 * Real.log (t ^ 12) := by
      rw [sq, Real.log_mul ht12.ne' ht12.ne']
      ring
    linarith
  have hsq : (Real.log (2 * y * t ^ 12)) ^ 2 ≤ (2 * Real.log (t ^ 12)) ^ 2 :=
    pow_le_pow_left₀ hl0 hl1 2
  calc K * (1 + t ^ 12 * b) * Real.sqrt (y * t ^ 12) * (Real.log (2 * y * t ^ 12)) ^ 2
      = K * ((1 + t ^ 12 * b) * Real.sqrt (y * t ^ 12)) * (Real.log (2 * y * t ^ 12)) ^ 2 := by
        ring
    _ ≤ K * (3 * t ^ 10) * (2 * Real.log (t ^ 12)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hK) hsq (by positivity) (by positivity)
    _ = 12 * K * t ^ 10 * (Real.log (t ^ 12)) ^ 2 := by ring

/-- The model major-arc error with `Wm = 8 t`, `Q0 ≤ t^4/2`, `q ≤ 2 t^8`, `|β| ≤ 1/(t^8 q)`
is at most `56 C t^10 log² N`. -/
theorem est2 {C t x y z b : ℝ} (hC : 0 ≤ C) (ht : 2 ≤ t) (hx : x = t ^ 12) (hy1 : 1 ≤ y)
    (hy2 : y ≤ 2 * t ^ 8) (hb0 : 0 ≤ b) (hb : b ≤ 1 / (t ^ 8 * y)) (hz0 : 0 ≤ z)
    (hz : z ≤ t ^ 4 / 2) (hL : 1 ≤ Real.log x) :
    C * (8 * t) * ((1 + x * b) * (z / y) + (z + y) * (1 + Real.log y)) ≤
      56 * C * t ^ 10 * (Real.log x) ^ 2 := by
  subst hx
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := by linarith
  have ht4 : 16 ≤ t ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht 4
    norm_num at h
    exact h
  have ht40 : 0 < t ^ 4 := by positivity
  have ht8 : 0 < t ^ 8 := by positivity
  have h48 : 16 * t ^ 4 ≤ t ^ 8 := by
    have := mul_le_mul_of_nonneg_left ht4 ht40.le
    calc 16 * t ^ 4 = t ^ 4 * 16 := by ring
      _ ≤ t ^ 4 * t ^ 4 := this
      _ = t ^ 8 := by ring
  have h812 : 16 * t ^ 8 ≤ t ^ 12 := by
    have := mul_le_mul_of_nonneg_left ht4 ht8.le
    calc 16 * t ^ 8 = t ^ 8 * 16 := by ring
      _ ≤ t ^ 8 * t ^ 4 := this
      _ = t ^ 12 := by ring
  have hlog0 : 0 ≤ Real.log (t ^ 12) := by linarith
  have hb' : b * (t ^ 8 * y) ≤ 1 := by
    have h := hb
    rwa [le_div_iff₀ (by positivity)] at h
  have h1 : t ^ 12 * b ≤ t ^ 4 := by
    have hby : b * t ^ 8 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ b * t ^ 8)
      linarith
    calc t ^ 12 * b = t ^ 4 * (b * t ^ 8) := by ring
      _ ≤ t ^ 4 * 1 := mul_le_mul_of_nonneg_left hby ht40.le
      _ = t ^ 4 := mul_one _
  have hzy0 : 0 ≤ z / y := div_nonneg hz0 hy0.le
  have hzy : z / y ≤ t ^ 4 / 2 := (div_le_self hz0 hy1).trans hz
  have hxb0 : 0 ≤ t ^ 12 * b := by positivity
  have hA : (1 + t ^ 12 * b) * (z / y) ≤ t ^ 8 := by
    calc (1 + t ^ 12 * b) * (z / y) ≤ (1 + t ^ 4) * (t ^ 4 / 2) :=
          mul_le_mul (by linarith) hzy hzy0 (by positivity)
      _ = t ^ 4 / 2 + t ^ 8 / 2 := by ring
      _ ≤ t ^ 8 := by linarith
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hly : Real.log y ≤ Real.log (t ^ 12) := Real.log_le_log hy0 (by linarith)
  have hL8 : t ^ 8 * 1 ≤ t ^ 8 * Real.log (t ^ 12) := mul_le_mul_of_nonneg_left hL ht8.le
  have hB : (z + y) * (1 + Real.log y) ≤ 6 * (t ^ 8 * Real.log (t ^ 12)) := by
    calc (z + y) * (1 + Real.log y) ≤ (3 * t ^ 8) * (1 + Real.log (t ^ 12)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 3 * t ^ 8 + 3 * (t ^ 8 * Real.log (t ^ 12)) := by ring
      _ ≤ 6 * (t ^ 8 * Real.log (t ^ 12)) := by linarith
  have hsum : (1 + t ^ 12 * b) * (z / y) + (z + y) * (1 + Real.log y) ≤
      7 * (t ^ 8 * Real.log (t ^ 12)) := by
    linarith
  have h9 : t ^ 9 ≤ t ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLL : Real.log (t ^ 12) ≤ (Real.log (t ^ 12)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (t ^ 12) - 1)]
  have h910 : t ^ 9 * Real.log (t ^ 12) ≤ t ^ 10 * (Real.log (t ^ 12)) ^ 2 :=
    mul_le_mul h9 hLL hlog0 (by positivity)
  calc C * (8 * t) * ((1 + t ^ 12 * b) * (z / y) + (z + y) * (1 + Real.log y))
      ≤ C * (8 * t) * (7 * (t ^ 8 * Real.log (t ^ 12))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 56 * C * (t ^ 9 * Real.log (t ^ 12)) := by ring
    _ ≤ 56 * C * (t ^ 10 * (Real.log (t ^ 12)) ^ 2) :=
        mul_le_mul_of_nonneg_left h910 (by positivity)
    _ = 56 * C * t ^ 10 * (Real.log (t ^ 12)) ^ 2 := by ring

/-- The main term `μ(q)/φ(q) · E_N(β)` at `q > Q0 ≈ t^4/2` is at most `16 t^9`. -/
theorem est3 {t x y φ m E : ℝ} (ht : 0 < t) (hx : x = t ^ 12) (hy : t ^ 4 / 2 ≤ y)
    (hφ : y ^ (3 / 4 : ℝ) ≤ 2 * φ) (hm : m ≤ 1 / φ) (hE0 : 0 ≤ E) (hE : E ≤ x) :
    m * E ≤ 16 * t ^ 9 := by
  subst hx
  have h1 : t ^ 3 / 8 ≤ y ^ (3 / 4 : ℝ) := rpow_three_quarter_ge ht.le hy
  have ht3 : 0 < t ^ 3 := by positivity
  have hφ0 : 0 < φ := by linarith
  have h2 : 1 / φ ≤ 16 / t ^ 3 := by
    rw [div_le_div_iff₀ hφ0 ht3]
    linarith
  have h3 : m ≤ 16 / t ^ 3 := hm.trans h2
  calc m * E ≤ (16 / t ^ 3) * t ^ 12 := mul_le_mul h3 hE hE0 (by positivity)
    _ = 16 * t ^ 9 := by
      rw [div_mul_eq_mul_div, div_eq_iff ht3.ne']
      ring

/-! ### The margin in the counting step -/

/-- `2 (Q0 · 8t)² + 4 √N log² N ≤ N / 4` for `t ≥ 16`. -/
theorem dev_margin {t L s z : ℝ} (ht : 16 ≤ t) (hL0 : 0 ≤ L) (hL : L ≤ 12 * t)
    (hs : s ≤ t ^ 6) (hz0 : 0 ≤ z) (hz : z ≤ t ^ 4 / 2) :
    2 * (z * (8 * t)) ^ 2 + 4 * s * L ^ 2 ≤ t ^ 12 / 4 := by
  have ht0 : 0 < t := by linarith
  have h1 : z * (8 * t) ≤ 4 * t ^ 5 := by
    calc z * (8 * t) ≤ (t ^ 4 / 2) * (8 * t) := mul_le_mul_of_nonneg_right hz (by positivity)
      _ = 4 * t ^ 5 := by ring
  have h1' : (z * (8 * t)) ^ 2 ≤ 16 * t ^ 10 := by
    calc (z * (8 * t)) ^ 2 ≤ (4 * t ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 16 * t ^ 10 := by ring
  have h2 : L ^ 2 ≤ (12 * t) ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have h3 : s * L ^ 2 ≤ 144 * t ^ 8 := by
    calc s * L ^ 2 ≤ t ^ 6 * (12 * t) ^ 2 := mul_le_mul hs h2 (by positivity) (by positivity)
      _ = 144 * t ^ 8 := by ring
  have ht2 : (256 : ℝ) ≤ t ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) ht 2
    norm_num at h
    exact h
  have ht4 : (65536 : ℝ) ≤ t ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) ht 4
    norm_num at h
    exact h
  have h10 : 256 * t ^ 10 ≤ t ^ 12 := by
    have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ t ^ 10)
    calc 256 * t ^ 10 = t ^ 10 * 256 := by ring
      _ ≤ t ^ 10 * t ^ 2 := this
      _ = t ^ 12 := by ring
  have h8 : 65536 * t ^ 8 ≤ t ^ 12 := by
    have := mul_le_mul_of_nonneg_left ht4 (by positivity : (0 : ℝ) ≤ t ^ 8)
    calc 65536 * t ^ 8 = t ^ 8 * 65536 := by ring
      _ ≤ t ^ 8 * t ^ 4 := this
      _ = t ^ 12 := by ring
  have h8pos : 0 < t ^ 8 := by positivity
  have e : 4 * s * L ^ 2 = 4 * (s * L ^ 2) := by ring
  rw [e]
  linarith

/-! ### From the mean square to the cardinality -/

/-- Dividing the mean-square inequality by `(N/4)²`. -/
theorem core_algebra {n x t L G C₁ c A : ℝ} (ht : 0 < t) (hx : x = t ^ 12)
    (h : n * (x / 4) ^ 2 ≤ 2 * (C₁ * t ^ 10 * L ^ 2) ^ 2 * A)
    (hA : A ≤ c * t ^ 12 * L + t ^ 12 * G + 32 * t ^ 10) :
    n ≤ 32 * C₁ ^ 2 * L ^ 4 * (c * t ^ 8 * L + t ^ 8 * G + 32 * t ^ 6) := by
  subst hx
  have h3 : 2 * (C₁ * t ^ 10 * L ^ 2) ^ 2 * A ≤
      2 * (C₁ * t ^ 10 * L ^ 2) ^ 2 * (c * t ^ 12 * L + t ^ 12 * G + 32 * t ^ 10) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h4 : 2 * (C₁ * t ^ 10 * L ^ 2) ^ 2 * (c * t ^ 12 * L + t ^ 12 * G + 32 * t ^ 10) =
      (32 * C₁ ^ 2 * L ^ 4 * (c * t ^ 8 * L + t ^ 8 * G + 32 * t ^ 6)) * (t ^ 12 / 4) ^ 2 := by
    ring
  have h5 : n * (t ^ 12 / 4) ^ 2 ≤
      (32 * C₁ ^ 2 * L ^ 4 * (c * t ^ 8 * L + t ^ 8 * G + 32 * t ^ 6)) * (t ^ 12 / 4) ^ 2 := by
    rw [← h4]
    exact h.trans h3
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- The exponent `3/4`: uses `G(Q0) ≤ 8 t` and `log N ≤ 12 t`. -/
theorem core34 {C c t L G : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (ht : 1 ≤ t)
    (hL : L ≤ 12 * t) (hG : G ≤ 8 * t) :
    C * L ^ 4 * (c * t ^ 8 * L + t ^ 8 * G + 32 * t ^ 6) ≤
      C * (12 * c + 40) * t ^ 9 * L ^ 4 := by
  have ht0 : 0 < t := by linarith
  have h1 : c * t ^ 8 * L ≤ 12 * c * t ^ 9 := by
    calc c * t ^ 8 * L ≤ c * t ^ 8 * (12 * t) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 12 * c * t ^ 9 := by ring
  have h2 : t ^ 8 * G ≤ 8 * t ^ 9 := by
    calc t ^ 8 * G ≤ t ^ 8 * (8 * t) := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = 8 * t ^ 9 := by ring
  have h3 : t ^ 6 ≤ t ^ 9 := pow_le_pow_right₀ ht (by norm_num)
  have h4 : c * t ^ 8 * L + t ^ 8 * G + 32 * t ^ 6 ≤ (12 * c + 40) * t ^ 9 := by
    have e : (12 * c + 40) * t ^ 9 = 12 * c * t ^ 9 + 8 * t ^ 9 + 32 * t ^ 9 := by ring
    rw [e]
    linarith
  calc C * L ^ 4 * (c * t ^ 8 * L + t ^ 8 * G + 32 * t ^ 6)
      ≤ C * L ^ 4 * ((12 * c + 40) * t ^ 9) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = C * (12 * c + 40) * t ^ 9 * L ^ 4 := by ring

/-- The exponent `2/3`: uses `G(Q0) ≤ g · log N`. -/
theorem core23 {C c g t L G : ℝ} (hC : 0 ≤ C) (ht : 1 ≤ t) (hL : 1 ≤ L) (hG : G ≤ g * L) :
    C * L ^ 4 * (c * t ^ 8 * L + t ^ 8 * G + 32 * t ^ 6) ≤
      C * (c + g + 32) * t ^ 8 * L ^ 5 := by
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := by linarith
  have h2 : t ^ 8 * G ≤ g * (t ^ 8 * L) := by
    calc t ^ 8 * G ≤ t ^ 8 * (g * L) := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = g * (t ^ 8 * L) := by ring
  have h68 : t ^ 6 ≤ t ^ 8 := pow_le_pow_right₀ ht (by norm_num)
  have h8L : t ^ 8 * 1 ≤ t ^ 8 * L := mul_le_mul_of_nonneg_left hL (by positivity)
  have h4 : c * t ^ 8 * L + t ^ 8 * G + 32 * t ^ 6 ≤ (c + g + 32) * t ^ 8 * L := by
    have e : (c + g + 32) * t ^ 8 * L = c * t ^ 8 * L + g * (t ^ 8 * L) + 32 * (t ^ 8 * L) := by
      ring
    rw [e]
    linarith
  calc C * L ^ 4 * (c * t ^ 8 * L + t ^ 8 * G + 32 * t ^ 6)
      ≤ C * L ^ 4 * ((c + g + 32) * t ^ 8 * L) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = C * (c + g + 32) * t ^ 8 * L ^ 5 := by ring

/-! ### The square-root regime: `Q ≈ t^6 = √N`, sup bound `t^9 = N^(3/4)` -/

/-- The square-root `Λ` major-arc error at `q ≤ 2 t^6`, `|β| ≤ 1/(t^6 q)` is at most
`2^(A+1) K t^9 log^A N`. -/
theorem est1h {K t x y b : ℝ} (A : ℕ) (hK : 0 ≤ K) (ht : 2 ≤ t) (hx : x = t ^ 12)
    (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * t ^ 6) (hb0 : 0 ≤ b) (hb : b ≤ 1 / (t ^ 6 * y)) :
    K * Real.sqrt (1 + x * b) * Real.sqrt (y * x) * (Real.log (2 * y * x)) ^ A ≤
      K * 2 ^ (A + 1) * t ^ 9 * (Real.log x) ^ A := by
  subst hx
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := by linarith
  have ht6 : (64 : ℝ) ≤ t ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht 6
    norm_num at h
    exact h
  have ht60 : 0 < t ^ 6 := by positivity
  have ht12 : 0 < t ^ 12 := by positivity
  have ht18 : 0 < t ^ 18 := by positivity
  have hx1 : 1 ≤ t ^ 12 := one_le_pow₀ (by linarith)
  have hb' : b * (t ^ 6 * y) ≤ 1 := by
    have h := hb
    rwa [le_div_iff₀ (by positivity)] at h
  have hxb0 : 0 ≤ 1 + t ^ 12 * b := by positivity
  have hprod : (1 + t ^ 12 * b) * (y * t ^ 12) ≤ (2 * t ^ 9) ^ 2 := by
    have h1 : y * t ^ 12 ≤ 2 * t ^ 18 := by
      calc y * t ^ 12 ≤ 2 * t ^ 6 * t ^ 12 := mul_le_mul_of_nonneg_right hy2 ht12.le
        _ = 2 * t ^ 18 := by ring
    have h2 : t ^ 12 * b * (y * t ^ 12) ≤ t ^ 18 := by
      calc t ^ 12 * b * (y * t ^ 12) = t ^ 18 * (b * (t ^ 6 * y)) := by ring
        _ ≤ t ^ 18 * 1 := mul_le_mul_of_nonneg_left hb' ht18.le
        _ = t ^ 18 := mul_one _
    calc (1 + t ^ 12 * b) * (y * t ^ 12) = y * t ^ 12 + t ^ 12 * b * (y * t ^ 12) := by ring
      _ ≤ 2 * t ^ 18 + t ^ 18 := add_le_add h1 h2
      _ ≤ 4 * t ^ 18 := by linarith
      _ = (2 * t ^ 9) ^ 2 := by ring
  have hsqrt : Real.sqrt (1 + t ^ 12 * b) * Real.sqrt (y * t ^ 12) ≤ 2 * t ^ 9 := by
    rw [← Real.sqrt_mul hxb0, Real.sqrt_le_iff]
    exact ⟨by positivity, hprod⟩
  have hyx : 1 ≤ y * t ^ 12 := by
    have := mul_le_mul hy1 hx1 zero_le_one hy0.le
    linarith
  have hl0 : 0 ≤ Real.log (2 * y * t ^ 12) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (2 * y * t ^ 12) ≤ 2 * Real.log (t ^ 12) := by
    have h4t : 4 * t ^ 6 ≤ t ^ 12 := by
      have := mul_le_mul_of_nonneg_left ht6 ht60.le
      calc 4 * t ^ 6 ≤ t ^ 6 * 64 := by linarith
        _ ≤ t ^ 6 * t ^ 6 := this
        _ = t ^ 12 := by ring
    have h3 : 2 * y * t ^ 12 ≤ t ^ 12 * t ^ 12 := by
      calc 2 * y * t ^ 12 ≤ 2 * (2 * t ^ 6) * t ^ 12 :=
            mul_le_mul_of_nonneg_right (by linarith) ht12.le
        _ = 4 * t ^ 6 * t ^ 12 := by ring
        _ ≤ t ^ 12 * t ^ 12 := mul_le_mul_of_nonneg_right h4t ht12.le
    have h4 : Real.log (2 * y * t ^ 12) ≤ Real.log (t ^ 12 * t ^ 12) :=
      Real.log_le_log (by positivity) h3
    rw [Real.log_mul ht12.ne' ht12.ne'] at h4
    linarith
  have hpow : (Real.log (2 * y * t ^ 12)) ^ A ≤ (2 * Real.log (t ^ 12)) ^ A :=
    pow_le_pow_left₀ hl0 hl1 A
  calc K * Real.sqrt (1 + t ^ 12 * b) * Real.sqrt (y * t ^ 12) * (Real.log (2 * y * t ^ 12)) ^ A
      = K * (Real.sqrt (1 + t ^ 12 * b) * Real.sqrt (y * t ^ 12)) *
          (Real.log (2 * y * t ^ 12)) ^ A := by ring
    _ ≤ K * (2 * t ^ 9) * (2 * Real.log (t ^ 12)) ^ A :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hK) hpow (pow_nonneg hl0 A) (by positivity)
    _ = K * 2 ^ (A + 1) * t ^ 9 * (Real.log (t ^ 12)) ^ A := by
        rw [mul_pow]
        ring

/-- The sharp model major-arc error with `Wm = 8 t`, `Q0 ≤ t^4/2`, `q ≤ 2 t^6` is at most
`600 C t^9`. -/
theorem est2h {C t x y z : ℝ} (hC : 0 ≤ C) (ht : 16 ≤ t) (hx : x = t ^ 12) (hy1 : 1 ≤ y)
    (hy2 : y ≤ 2 * t ^ 6) (hz0 : 0 ≤ z) (hz : z ≤ t ^ 4 / 2) (hL : Real.log x ≤ 12 * t)
    (hL1 : 1 ≤ Real.log x) :
    C * (8 * t) * (z / y + (z + y) * (1 + Real.log y)) ≤ 600 * C * t ^ 9 := by
  subst hx
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hy0 : 0 < y := by linarith
  have ht6 : 0 < t ^ 6 := by positivity
  have ht7 : 0 < t ^ 7 := by positivity
  have h46 : t ^ 4 ≤ t ^ 6 := pow_le_pow_right₀ ht1 (by norm_num)
  have h67 : t ^ 6 ≤ t ^ 7 := pow_le_pow_right₀ ht1 (by norm_num)
  have h89 : t ^ 8 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
  have h6 : (2 : ℝ) ≤ t ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) ht 6
    norm_num at h
    linarith
  have h612 : 2 * t ^ 6 ≤ t ^ 12 := by
    have := mul_le_mul_of_nonneg_left h6 ht6.le
    calc 2 * t ^ 6 = t ^ 6 * 2 := by ring
      _ ≤ t ^ 6 * t ^ 6 := this
      _ = t ^ 12 := by ring
  have hzy : z / y ≤ t ^ 6 := by
    have h1 : z / y ≤ z := div_le_self hz0 hy1
    linarith
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hly : Real.log y ≤ Real.log (t ^ 12) := Real.log_le_log hy0 (by linarith)
  have hB : (z + y) * (1 + Real.log y) ≤ 72 * t ^ 7 := by
    calc (z + y) * (1 + Real.log y) ≤ (3 * t ^ 6) * (24 * t) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 72 * t ^ 7 := by ring
  have hsum : z / y + (z + y) * (1 + Real.log y) ≤ 75 * t ^ 7 := by linarith
  calc C * (8 * t) * (z / y + (z + y) * (1 + Real.log y))
      ≤ C * (8 * t) * (75 * t ^ 7) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 600 * C * t ^ 8 := by ring
    _ ≤ 600 * C * t ^ 9 := mul_le_mul_of_nonneg_left h89 (by positivity)

/-! ### Passing from `N = 2X` (or `8X`) to `X`, and small arguments -/

theorem two_mul_rpow_le {x θ : ℝ} (hx : 0 ≤ x) (hθ : θ ≤ 1) : (2 * x) ^ θ ≤ 2 * x ^ θ := by
  rw [Real.mul_rpow (by norm_num) hx]
  have h : (2 : ℝ) ^ θ ≤ 2 := by
    calc (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ
      _ = 2 := Real.rpow_one 2
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx θ)

theorem log_two_mul_le {x : ℝ} (hx : 2 ≤ x) : Real.log (2 * x) ≤ 2 * Real.log x := by
  have hx0 : 0 < x := by linarith
  rw [Real.log_mul (by norm_num) hx0.ne']
  have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  linarith

theorem convert_two_mul {C x θ : ℝ} (A : ℕ) (hC : 0 ≤ C) (hx : 2 ≤ x) (hθ : θ ≤ 1) :
    C * (2 * x) ^ θ * (Real.log (2 * x)) ^ A ≤
      (C * 2 ^ (A + 1)) * x ^ θ * (Real.log x) ^ A := by
  have hx0 : 0 < x := by linarith
  have h1 : (2 * x) ^ θ ≤ 2 * x ^ θ := two_mul_rpow_le hx0.le hθ
  have hl0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have h2 : (Real.log (2 * x)) ^ A ≤ (2 * Real.log x) ^ A :=
    pow_le_pow_left₀ hl0 (log_two_mul_le hx) A
  have h3 : (0 : ℝ) ≤ x ^ θ := Real.rpow_nonneg hx0.le θ
  calc C * (2 * x) ^ θ * (Real.log (2 * x)) ^ A
      ≤ C * (2 * x ^ θ) * (2 * Real.log x) ^ A :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 (pow_nonneg hl0 A)
          (mul_nonneg hC (mul_nonneg zero_le_two h3))
    _ = (C * 2 ^ (A + 1)) * x ^ θ * (Real.log x) ^ A := by
        rw [mul_pow]
        ring

theorem convert_eight_mul {C x θ : ℝ} (A : ℕ) (hC : 0 ≤ C) (hx : 2 ≤ x) (hθ : θ ≤ 1) :
    C * (8 * x) ^ θ * (Real.log (8 * x)) ^ A ≤
      (C * 2 ^ (A + 1) * 2 ^ (A + 1) * 2 ^ (A + 1)) * x ^ θ * (Real.log x) ^ A := by
  have h8 : (8 : ℝ) * x = 2 * (2 * (2 * x)) := by ring
  rw [h8]
  have h1 := convert_two_mul A hC (by linarith : (2 : ℝ) ≤ 2 * (2 * x)) hθ
  have h2 := convert_two_mul A (by positivity : (0 : ℝ) ≤ C * 2 ^ (A + 1))
    (by linarith : (2 : ℝ) ≤ 2 * x) hθ
  have h3 := convert_two_mul A (by positivity : (0 : ℝ) ≤ C * 2 ^ (A + 1) * 2 ^ (A + 1)) hx hθ
  exact h1.trans (h2.trans h3)

/-- Two alternative bounds with nonnegative constants combine into one. -/
theorem combine_cases {n a b P : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P)
    (h : n ≤ a * P ∨ n ≤ b * P) : n ≤ (a + b) * P := by
  have h1 : 0 ≤ a * P := mul_nonneg ha hP
  have h2 : 0 ≤ b * P := mul_nonneg hb hP
  rw [add_mul]
  rcases h with h | h <;> linarith

/-- A bounded quantity is `≤ c / (log 2)^A · x^θ (log x)^A` for `x ≥ 2`. -/
theorem small_case {n x θ c : ℝ} (A : ℕ) (hn : n ≤ c) (hc : 0 ≤ c) (hx : 2 ≤ x) (hθ : 0 ≤ θ) :
    n ≤ c / (Real.log 2) ^ A * x ^ θ * (Real.log x) ^ A := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 : ℝ) ≤ x ^ θ := Real.one_le_rpow (by linarith) hθ
  have h2 : (Real.log 2) ^ A ≤ (Real.log x) ^ A :=
    pow_le_pow_left₀ hl2.le (Real.log_le_log (by norm_num) hx) A
  have h3 : 0 < (Real.log 2) ^ A := pow_pos hl2 A
  have h4 : (Real.log 2) ^ A ≤ x ^ θ * (Real.log x) ^ A := by
    calc (Real.log 2) ^ A = 1 * (Real.log 2) ^ A := (one_mul _).symm
      _ ≤ x ^ θ * (Real.log x) ^ A := mul_le_mul h1 h2 h3.le (by linarith)
  have h5 : 0 ≤ c / (Real.log 2) ^ A := div_nonneg hc h3.le
  calc n ≤ c := hn
    _ = c / (Real.log 2) ^ A * (Real.log 2) ^ A := (div_mul_cancel₀ c h3.ne').symm
    _ ≤ c / (Real.log 2) ^ A * (x ^ θ * (Real.log x) ^ A) := mul_le_mul_of_nonneg_left h4 h5
    _ = c / (Real.log 2) ^ A * x ^ θ * (Real.log x) ^ A := by ring

/-- The two cases of a finishing argument: the main bound, or a trivial bound `c₀`. -/
theorem finish_real {n x θ C c₀ : ℝ} {A : ℕ} (hθ0 : 0 ≤ θ) (hC : 0 ≤ C) (hc₀ : 0 ≤ c₀)
    (hx : 2 ≤ x) (h : n ≤ C * x ^ θ * (Real.log x) ^ A ∨ n ≤ c₀) :
    n ≤ (C + c₀ / (Real.log 2) ^ A) * x ^ θ * (Real.log x) ^ A := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 ≤ c₀ / (Real.log 2) ^ A := div_nonneg hc₀ (pow_pos hl2 A).le
  have hP : 0 ≤ x ^ θ * (Real.log x) ^ A :=
    mul_nonneg (Real.rpow_nonneg (by linarith) θ) (pow_nonneg (Real.log_nonneg (by linarith)) A)
  have key : n ≤ (C + c₀ / (Real.log 2) ^ A) * (x ^ θ * (Real.log x) ^ A) := by
    refine combine_cases hC hb hP ?_
    rcases h with h | h
    · left
      exact le_of_le_of_eq h (mul_assoc _ _ _)
    · right
      exact le_of_le_of_eq (small_case A h hc₀ hx hθ0) (mul_assoc _ _ _)
  exact le_of_le_of_eq key (mul_assoc _ _ _).symm

/-! ### Counting from a package: sup bound `C u^3 L^B`, mean squares `C u^4 L`, gap `u^4/8` -/

theorem package_algebra {n u L C S₁ S₂ : ℝ} (B : ℕ) (hu : 0 < u)
    (h : n * (u ^ 4 / 8) ^ 2 ≤ 2 * (C * u ^ 3 * L ^ B) ^ 2 * (S₁ + S₂))
    (h1 : S₁ ≤ C * u ^ 4 * L) (h2 : S₂ ≤ C * u ^ 4 * L) :
    n ≤ 256 * C ^ 3 * u ^ 2 * L ^ (2 * B + 1) := by
  have h3 : 2 * (C * u ^ 3 * L ^ B) ^ 2 * (S₁ + S₂) ≤
      2 * (C * u ^ 3 * L ^ B) ^ 2 * (C * u ^ 4 * L + C * u ^ 4 * L) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
  have h4 : 2 * (C * u ^ 3 * L ^ B) ^ 2 * (C * u ^ 4 * L + C * u ^ 4 * L) =
      (256 * C ^ 3 * u ^ 2 * L ^ (2 * B + 1)) * (u ^ 4 / 8) ^ 2 := by
    ring
  have h5 : n * (u ^ 4 / 8) ^ 2 ≤
      (256 * C ^ 3 * u ^ 2 * L ^ (2 * B + 1)) * (u ^ 4 / 8) ^ 2 := by
    rw [← h4]
    exact h.trans h3
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- The same with `x = N`, `x^(3/4)` and `x^(1/2)` as real powers. -/
theorem package_algebra_x {n x L C S₁ S₂ : ℝ} (B : ℕ) (hx : 0 < x)
    (h : n * (x / 8) ^ 2 ≤ 2 * (C * x ^ (3 / 4 : ℝ) * L ^ B) ^ 2 * (S₁ + S₂))
    (h1 : S₁ ≤ C * x * L) (h2 : S₂ ≤ C * x * L) :
    n ≤ 256 * C ^ 3 * x ^ (1 / 2 : ℝ) * L ^ (2 * B + 1) := by
  have hu0 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have e4 : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    rw [rpow_quarter_pow x hx.le 4 1 (by norm_num), Real.rpow_one]
  have e3 : x ^ (3 / 4 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ 3 :=
    (rpow_quarter_pow x hx.le 3 (3 / 4) (by norm_num)).symm
  have e2 : x ^ (1 / 2 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ 2 :=
    (rpow_quarter_pow x hx.le 2 (1 / 2) (by norm_num)).symm
  rw [e2]
  rw [e3] at h
  refine package_algebra (S₁ := S₁) (S₂ := S₂) B hu0 ?_ ?_ ?_
  · rw [e4]
    exact h
  · rw [e4]
    exact h1
  · rw [e4]
    exact h2

/-- Monotonicity of the bound `C x^θ (log x)^A` for `x ≥ 2`. -/
theorem mono_bound {C x y θ : ℝ} {A : ℕ} (hC : 0 ≤ C) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hθ : 0 ≤ θ) : C * x ^ θ * (Real.log x) ^ A ≤ C * y ^ θ * (Real.log y) ^ A := by
  have hx0 : 0 < x := by linarith
  have h1 : x ^ θ ≤ y ^ θ := Real.rpow_le_rpow hx0.le hxy hθ
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h2 : (Real.log x) ^ A ≤ (Real.log y) ^ A :=
    pow_le_pow_left₀ hl0 (Real.log_le_log hx0 hxy) A
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 (pow_nonneg hl0 A)
    (mul_nonneg hC (Real.rpow_nonneg (by linarith) θ))

/-! ### A geometric sum, for the dyadic decomposition of the difference problem -/

theorem geom_sum_le {r : ℝ} (hr : 4 / 3 ≤ r) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), r ^ j ≤ 4 * r ^ J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hr0 : 0 < r := by linarith
    have hpow : 0 < r ^ J := pow_pos hr0 J
    have e : r ^ (J + 1) = r * r ^ J := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hr hpow.le
    linarith

theorem sqrt_two_ge : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
  have h0 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra h
  have h' : (2 : ℝ) ^ (1 / 2 : ℝ) < 4 / 3 := not_le.mp h
  nlinarith

theorem rpow_half_two_pow (j : ℕ) :
    (((2 ^ j : ℕ) : ℝ)) ^ (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j := by
  have h1 : (((2 ^ j : ℕ) : ℝ)) = (2 : ℝ) ^ j := by norm_num
  have e1 : ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((j : ℝ) * (1 / 2)) :=
    pow_rpow_eq 2 (by norm_num) j (1 / 2) _ rfl
  have e2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ j = (2 : ℝ) ^ ((1 / 2 : ℝ) * (j : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h1, e1, e2, mul_comm]

end Goldbach.Exc
