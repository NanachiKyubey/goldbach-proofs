import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

-- Upper-bound argument adapted from Apache-2.0 Goldbach MertensSmallRangeCert
-- (bz7777777, https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4807).
-- Adds a lower bound and uses precision 10^10.
open Finset

namespace ButheGridLog

def scale : ℕ := 10 ^ 10

def coreLower (u v : ℕ) : ℕ :=
  ∑ i ∈ range 11,
    (2 * scale * (u - v) ^ (2 * i + 1)) / ((2 * i + 1) * (u + v) ^ (2 * i + 1))

def coreUpper (u v : ℕ) : ℕ := coreLower u v + 12

def logLower (u v : ℕ) : ℕ :=
  let k := Nat.log 2 (u / v)
  k * coreLower 2 1 + coreLower u (v * 2 ^ k)

def logUpper (u v : ℕ) : ℕ :=
  let k := Nat.log 2 (u / v)
  k * coreUpper 2 1 + coreUpper u (v * 2 ^ k)

theorem log_le_coreUpper (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) (huv : u ≤ 2 * v) :
    Real.log ((u : ℝ) / (v : ℝ)) ≤ (coreUpper u v : ℝ) / (scale : ℝ) := by
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvuR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hvu
  have huR := hvR.trans_le hvuR
  have huvR : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast huv
  have hpos : 0 < (u : ℝ) + (v : ℝ) := by positivity
  let t : ℝ := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvuR) hpos.le
  have ht3 : t ≤ 1 / 3 := by
    apply (div_le_iff₀ hpos).2
    linarith only [huvR]
  have ht1 : t < 1 := ht3.trans_lt (by norm_num)
  have htRatio : (1 + t) / (1 - t) = (u : ℝ) / (v : ℝ) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr ht1.ne') hvR.ne').2
    dsimp [t]
    field_simp
    ring
  have htail : 2 * (scale : ℝ) * (t ^ (23 : ℕ) / (1 - t ^ 2)) ≤ 1 := by
    have htSq : t ^ (2 : ℕ) ≤ (1 / 3 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ ht0 ht3 2
    have hden : (0 : ℝ) < 1 - (1 / 3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hden_le : 1 - (1 / 3 : ℝ) ^ (2 : ℕ) ≤ 1 - t ^ (2 : ℕ) := by linarith
    calc
      _ ≤ 2 * (scale : ℝ) * ((1 / 3 : ℝ) ^ (23 : ℕ) / (1 - (1 / 3 : ℝ) ^ (2 : ℕ))) := by
        gcongr
      _ ≤ _ := by norm_num [scale]
  let term : ℕ → ℕ := fun i =>
    (2 * scale * (u - v) ^ (2 * i + 1)) / ((2 * i + 1) * (u + v) ^ (2 * i + 1))
  have hround (i : ℕ) :
      2 * (scale : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤ (term i : ℝ) + 1 := by
    let A : ℕ := 2 * scale * (u - v) ^ (2 * i + 1)
    let B : ℕ := (2 * i + 1) * (u + v) ^ (2 * i + 1)
    have hB : 0 < B := by dsimp [B]; positivity
    have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
    have hf : (A : ℝ) / (B : ℝ) ≤ (term i : ℝ) + 1 := by
      apply (div_le_iff₀ hBR).2
      have h := (Nat.lt_mul_div_succ A hB).le
      simpa [term, A, B, Nat.cast_mul, Nat.cast_add, mul_comm] using
        (show (A : ℝ) ≤ ((B * (A / B + 1) : ℕ) : ℝ) by exact_mod_cast h)
    have heq : 2 * (scale : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) =
        (A : ℝ) / (B : ℝ) := by
      dsimp [t, A, B]
      push_cast [Nat.cast_sub hvu]
      rw [div_pow]
      field_simp [hpos.ne']
    exact heq.le.trans hf
  have hsum : 2 * (scale : ℝ) * (∑ i ∈ range 11, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤
      (∑ i ∈ range 11, (term i : ℝ)) + 11 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ range 11, ((term i : ℝ) + 1) := sum_le_sum (fun i _ => hround i)
      _ = _ := by simp [sum_add_distrib]
  have hseries := Real.log_div_le_sum_range_add ht0 ht1 11
  rw [htRatio] at hseries
  have hscaled : Real.log ((u : ℝ) / (v : ℝ)) * (scale : ℝ) ≤
      2 * (scale : ℝ) * (∑ i ∈ range 11, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) +
        2 * (scale : ℝ) * (t ^ (23 : ℕ) / (1 - t ^ 2)) := by
    calc
      _ = (2 * (scale : ℝ)) * (1 / 2 * Real.log ((u : ℝ) / (v : ℝ))) := by ring
      _ ≤ _ := by
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one] using hseries
  apply (le_div_iff₀ hscale).2
  change _ ≤ (((∑ i ∈ range 11, term i) + 12 : ℕ) : ℝ)
  push_cast
  linarith only [hscaled, hsum, htail]

theorem coreLower_le_log (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) (huv : u ≤ 2 * v) :
    (coreLower u v : ℝ) / (scale : ℝ) ≤ Real.log ((u : ℝ) / (v : ℝ)) := by
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvuR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hvu
  have huR := hvR.trans_le hvuR
  have huvR : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast huv
  have hpos : 0 < (u : ℝ) + (v : ℝ) := by positivity
  let t : ℝ := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvuR) hpos.le
  have ht3 : t ≤ 1 / 3 := by
    apply (div_le_iff₀ hpos).2
    linarith only [huvR]
  have ht1 : t < 1 := ht3.trans_lt (by norm_num)
  have htRatio : (1 + t) / (1 - t) = (u : ℝ) / (v : ℝ) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr ht1.ne') hvR.ne').2
    dsimp [t]
    field_simp
    ring
  let term : ℕ → ℕ := fun i =>
    (2 * scale * (u - v) ^ (2 * i + 1)) / ((2 * i + 1) * (u + v) ^ (2 * i + 1))
  have hround (i : ℕ) :
      (term i : ℝ) ≤ 2 * (scale : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
    let A : ℕ := 2 * scale * (u - v) ^ (2 * i + 1)
    let B : ℕ := (2 * i + 1) * (u + v) ^ (2 * i + 1)
    have hB : 0 < B := by dsimp [B]; positivity
    have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
    have heq : 2 * (scale : ℝ) * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) =
        (A : ℝ) / (B : ℝ) := by
      dsimp [t, A, B]
      push_cast [Nat.cast_sub hvu]
      rw [div_pow]
      field_simp [hpos.ne']
    rw [heq]
    apply (le_div_iff₀ hBR).2
    exact_mod_cast Nat.div_mul_le_self A B
  have hseries := Real.sum_range_le_log_div ht0 ht1 11
  rw [htRatio] at hseries
  apply (div_le_iff₀ hscale).2
  change ((∑ i ∈ range 11, term i : ℕ) : ℝ) ≤ _
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ range 11, 2 * (scale : ℝ) *
        (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) :=
      sum_le_sum (fun i _ => hround i)
    _ = 2 * (scale : ℝ) * (∑ i ∈ range 11,
        t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by rw [mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hseries (show 0 ≤ 2*(scale : ℝ) by positivity)
      convert h using 1 <;> push_cast <;> ring

theorem log_le_logUpper (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) :
    Real.log ((u : ℝ) / (v : ℝ)) ≤ (logUpper u v : ℝ) / (scale : ℝ) := by
  let k := Nat.log 2 (u / v)
  have hquot : 0 < u / v := (Nat.le_div_iff_mul_le hv).2 (by simpa using hvu)
  have hlow : v * 2 ^ k ≤ u := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hv).1
      (Nat.pow_log_le_self 2 hquot.ne')
  have hhigh : u ≤ 2 * (v * 2 ^ k) := by
    have h := (Nat.div_lt_iff_lt_mul hv).1 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u / v))
    simpa [k, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h.le
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have huR : 0 < (u : ℝ) := by exact_mod_cast hv.trans_le hvu
  have hfactor : (u : ℝ) / (v : ℝ) = (2 : ℝ) ^ k * ((u : ℝ) / ((v * 2 ^ k : ℕ) : ℝ)) := by
    push_cast
    field_simp [hvR.ne']
  have hbase : Real.log 2 ≤ (coreUpper 2 1 : ℝ) / (scale : ℝ) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using log_le_coreUpper 2 1 (by decide) (by decide) (by decide)
  have hres := log_le_coreUpper u (v * 2 ^ k) (by positivity) hlow hhigh
  rw [hfactor, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  change _ ≤ ((k * coreUpper 2 1 + coreUpper u (v * 2 ^ k) : ℕ) : ℝ) / (scale : ℝ)
  push_cast
  push_cast at hres
  calc
    _ ≤ (k : ℝ) * ((coreUpper 2 1 : ℝ) / (scale : ℝ)) +
        (coreUpper u (v * 2 ^ k) : ℝ) / (scale : ℝ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg k)) hres
    _ = _ := by ring

theorem logLower_le_log (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) :
    (logLower u v : ℝ) / (scale : ℝ) ≤ Real.log ((u : ℝ) / (v : ℝ)) := by
  let k := Nat.log 2 (u / v)
  have hquot : 0 < u / v := (Nat.le_div_iff_mul_le hv).2 (by simpa using hvu)
  have hlow : v * 2 ^ k ≤ u := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hv).1
      (Nat.pow_log_le_self 2 hquot.ne')
  have hhigh : u ≤ 2 * (v * 2 ^ k) := by
    have h := (Nat.div_lt_iff_lt_mul hv).1 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u / v))
    simpa [k, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h.le
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have huR : 0 < (u : ℝ) := by exact_mod_cast hv.trans_le hvu
  have hfactor : (u : ℝ) / (v : ℝ) = (2 : ℝ) ^ k * ((u : ℝ) / ((v * 2 ^ k : ℕ) : ℝ)) := by
    push_cast
    field_simp [hvR.ne']
  have hbase : (coreLower 2 1 : ℝ) / (scale : ℝ) ≤ Real.log 2 := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using coreLower_le_log 2 1 (by decide) (by decide) (by decide)
  have hres := coreLower_le_log u (v * 2 ^ k) (by positivity) hlow hhigh
  rw [hfactor, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  change ((k * coreLower 2 1 + coreLower u (v * 2 ^ k) : ℕ) : ℝ) / (scale : ℝ) ≤ _
  push_cast
  push_cast at hres
  calc
    _ = (k : ℝ) * ((coreLower 2 1 : ℝ) / (scale : ℝ)) +
        (coreLower u (v * 2 ^ k) : ℝ) / (scale : ℝ) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg k)) hres

theorem logNatBounds (n : ℕ) (hn : 1 ≤ n) :
    (logLower n 1 : ℝ)/(scale : ℝ) ≤ Real.log n ∧
    Real.log n ≤ (logUpper n 1 : ℝ)/(scale : ℝ) := by
  simpa using And.intro (logLower_le_log n 1 (by decide) hn) (log_le_logUpper n 1 (by decide) hn)

end ButheGridLog
