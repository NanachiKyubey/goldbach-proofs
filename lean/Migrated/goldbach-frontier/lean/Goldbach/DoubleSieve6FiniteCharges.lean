import Goldbach.DoubleSieve6Finite

/-! Natural-number residual and mass charges for a common coefficient scale. -/

namespace Goldbach.DS6.Finite

open DS5Score (Lanes)

/-- Initial residual numerator when the prime indicator is stored in table units. -/
def startNumerator (start : Lanes) (prime : ℕ) : ℕ := start.pos - (start.neg + prime)

def subtractNumerator (old : ℕ) (table : Lanes) : ℕ := (old + table.neg) - table.pos

private theorem cast_sub_max (a b : ℕ) : ((a-b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h)))]

theorem startNumerator_sound (a : Lanes) (prime : ℕ) {d : ℝ} (hd : 0 < d) :
    (startNumerator a prime : ℝ) / d = max 0 ((a.value : ℝ) / d - (prime : ℝ) / d) := by
  simp only [startNumerator, cast_sub_max, Nat.cast_add, Lanes.value, Int.cast_sub, Int.cast_natCast]
  rw [← max_div_div_right hd.le, zero_div]
  congr 1
  rw [← sub_div]
  ring

theorem subtractNumerator_sound (a : ℕ) (score : Lanes) {d : ℝ} (hd : 0 < d) :
    (subtractNumerator a score : ℝ) / d = max 0 ((a : ℝ) / d - (score.value : ℝ) / d) := by
  simp only [subtractNumerator, cast_sub_max, Nat.cast_add, Lanes.value, Int.cast_sub, Int.cast_natCast]
  rw [← max_div_div_right hd.le, zero_div]
  congr 1
  rw [← sub_div]
  ring

/-- Endpoints for one scaled mass multiplied by a signed table entry. -/
def priceNumerators (low high : ℕ) (score : Lanes) : Lanes × Lanes :=
  if score.neg ≤ score.pos then (score.scale low, score.scale high)
  else (score.scale high, score.scale low)

theorem priceNumerators_sound (low high : ℕ) (h : low ≤ high) (score : Lanes) {q d : ℝ}
    (hq : 0 < q) (hd : 0 < d) :
    let mass : Interval := ⟨(low : ℝ) / q, (high : ℝ) / q⟩
    mass.charge ((score.value : ℝ) / d) =
      ⟨((priceNumerators low high score).1.value : ℝ) / (q*d),
        ((priceNumerators low high score).2.value : ℝ) / (q*d)⟩ := by
  let w := (score.value : ℝ) / d
  have hm : (low : ℝ) / q ≤ (high : ℝ) / q := div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hq.le
  change (⟨min ((low : ℝ) / q * w) ((high : ℝ) / q * w),
    max ((low : ℝ) / q * w) ((high : ℝ) / q * w)⟩ : Interval) = _
  by_cases hs : score.neg ≤ score.pos
  · have hw : 0 ≤ w := by
      unfold w Lanes.value
      push_cast
      exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs)) hd.le
    have hmul := mul_le_mul_of_nonneg_right hm hw
    rw [min_eq_left hmul, max_eq_right hmul]
    simp only [priceNumerators, if_pos hs, Lanes.value_scale, Int.cast_mul, Int.cast_natCast, w]
    congr 1 <;> ring
  · have hw : w ≤ 0 := by
      unfold w Lanes.value
      push_cast
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hs))) hd.le
    have hmul := mul_le_mul_of_nonpos_right hm hw
    rw [min_eq_right hmul, max_eq_left hmul]
    simp only [priceNumerators, if_neg hs, Lanes.value_scale, Int.cast_mul, Int.cast_natCast, w]
    congr 1 <;> ring

end Goldbach.DS6.Finite
