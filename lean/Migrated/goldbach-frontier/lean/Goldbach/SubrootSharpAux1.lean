import Goldbach.SubrootAux1

/-! # Real-variable estimates for the explicit sub-square-root exponent -/

namespace Goldbach.SubrootSharp

open Filter

/-- One threshold controls the two logarithmic losses and makes the sum of the
`t^η` and `t^(6η)` terms at most `t/2`. -/
theorem exists_threshold (c CE CP : ℝ) (BE BP : ℕ) {η : ℝ}
    (hc : 1 ≤ c) (hη : 0 < η) (hηsixth : η < 1 / 6) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      Real.log CE + BE * Real.log (t + Real.log 2) ≤ t ^ η ∧
      3 * Real.log CP + 3 * BP * Real.log (t + Real.log 2) ≤ t ^ η ∧
      (2 * c + 1) * t ^ η + (2 : ℝ) ^ 73 * (1 + 2 * c) ^ 5 * (1 + 31 * c) *
        t ^ (6 * η) ≤ t / 2 := by
  have hlogE := Subroot.eventually_log_le_rpow (Real.log CE) BE η (Nat.cast_nonneg _) hη
  have hlogP := Subroot.eventually_log_le_rpow (3 * Real.log CP) (3 * BP) η (by positivity) hη
  let C : ℝ := (2 : ℝ) ^ 73 * (1 + 2 * c) ^ 5 * (1 + 31 * c)
  have hdom : ∀ᶠ t : ℝ in atTop, 2 * (2 * c + 1 + C) ≤ t ^ (1 - 6 * η) :=
    (tendsto_rpow_atTop (by linarith only [hηsixth] : 0 < 1 - 6 * η)).eventually_ge_atTop _
  obtain ⟨u, hu⟩ := eventually_atTop.mp (hlogE.and (hlogP.and hdom))
  refine ⟨max 1 u, le_max_left _ _, fun t ht => ?_⟩
  have ht1 := (le_max_left (1 : ℝ) u).trans ht
  have ht0 := zero_lt_one.trans_le ht1
  obtain ⟨hE, hP, hpow⟩ := hu t ((le_max_right _ _).trans ht)
  refine ⟨hE, hP, ?_⟩
  change (2 * c + 1) * t ^ η + C * t ^ (6 * η) ≤ t / 2
  have hmono := Real.rpow_le_rpow_of_exponent_le ht1 (show η ≤ 6 * η by linarith only [hη])
  have hmul := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 * c + 1 by linarith only [hc])
  have hupper := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ht0.le (6 * η))
  rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one] at hupper
  calc
    _ ≤ (2 * c + 1) * t ^ (6 * η) + C * t ^ (6 * η) := add_le_add hmul le_rfl
    _ = (2 * c + 1 + C) * t ^ (6 * η) := (add_mul _ _ _).symm
    _ ≤ t / 2 := by linarith only [hupper]

/-- The fifth power of `1 + log D` and the single factor `1 + log H` give
the exponent `6η` when each logarithm is bounded by a multiple of `t^η`. -/
private theorem fifth_power_bound {c t η D H : ℝ} (hc : 1 ≤ c) (ht : 1 ≤ t) (hη : 0 < η)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hlogD : Real.log D ≤ 2 * c * t ^ η)
    (hlogH : Real.log H ≤ 31 * c * t ^ η) :
    (2 : ℝ) ^ 73 * (1 + Real.log D) ^ 5 * (1 + Real.log H) ≤
      (2 : ℝ) ^ 73 * (1 + 2 * c) ^ 5 * (1 + 31 * c) * t ^ (6 * η) := by
  have ht0 := zero_le_one.trans ht
  have hpow1 := Real.one_le_rpow ht hη.le
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hpow0 := zero_le_one.trans hpow1
  have hD0 : 0 ≤ 1 + Real.log D := by linarith only [Real.log_nonneg hD]
  have hH0 : 0 ≤ 1 + Real.log H := by linarith only [Real.log_nonneg hH]
  have hD' : 1 + Real.log D ≤ (1 + 2 * c) * t ^ η := by
    linarith only [hpow1, hlogD]
  have hH' : 1 + Real.log H ≤ (1 + 31 * c) * t ^ η := by
    linarith only [hpow1, hlogH]
  have hpow : (t ^ η) ^ (6 : ℕ) = t ^ (6 * η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num [mul_comm]
  calc
    _ ≤ (2 : ℝ) ^ 73 * ((1 + 2 * c) * t ^ η) ^ 5 * ((1 + 31 * c) * t ^ η) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hD' 5) (by positivity))
        hH' hH0 (by positivity)
    _ = (2 : ℝ) ^ 73 * (1 + 2 * c) ^ 5 * (1 + 31 * c) * (t ^ η) ^ (6 : ℕ) := by ring
    _ = _ := by rw [hpow]

/-- The energy parameter, the covered progression, and the fifth-power bound contradict
`M > S exp(-t^η)` beyond the threshold. Here `S = √X`, `t = log X`, and `b` is the
cardinality of the Balog–Szemerédi–Gowers subset. -/
theorem core_false {c η CP t S L M K H b : ℝ} {BP : ℕ}
    (hc : 1 ≤ c) (hη : 0 < η) (ht : 1 ≤ t) (hCP : 0 < CP) (hL : 0 < L)
    (hK : 2 ≤ K) (hH : 1 ≤ H) (hb : 0 < b) (hS : 0 < S) (hSlog : Real.log S = t / 2)
    (hM : S * Real.exp (-(t ^ η)) < M) (hKlog : Real.log K ≤ 2 * t ^ η)
    (hlogP : 3 * Real.log CP + 3 * BP * Real.log L ≤ t ^ η)
    (hdom : (2 * c + 1) * t ^ η + (2 : ℝ) ^ 73 * (1 + 2 * c) ^ 5 * (1 + 31 * c) *
      t ^ (6 * η) ≤ t / 2)
    (hsize : M ≤ K ^ c * b)
    (hcount : H ≤ (K ^ c) ^ 5 * (CP * H ^ (2 / 3 : ℝ) * L ^ BP))
    (hlogB : Real.log b ≤ (2 : ℝ) ^ 73 * (1 + Real.log (K ^ c)) ^ 5 * (1 + Real.log H)) :
    False := by
  have hc0 := zero_le_one.trans hc
  have hK1 : 1 ≤ K := by linarith only [hK]
  have hK0 := zero_lt_one.trans_le hK1
  have hD1 := Real.one_le_rpow hK1 hc0
  have hD0 := Real.rpow_pos_of_pos hK0 c
  have hlogD : Real.log (K ^ c) ≤ 2 * c * t ^ η := by
    rw [Real.log_rpow hK0]
    linarith only [mul_le_mul_of_nonneg_left hKlog hc0]
  have hHlog := Subroot.log_H_le (K := K ^ c) (c := ((5 : ℕ) : ℝ)) hCP hD0 hL hH (by
    simpa only [Real.rpow_natCast] using hcount)
  norm_num only [Nat.cast_ofNat] at hHlog
  have hlogH : Real.log H ≤ 31 * c * t ^ η := by
    have hu := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (zero_le_one.trans ht) η)
    rw [one_mul] at hu
    linarith only [hHlog, hlogD, hlogP, hu]
  have hBup := hlogB.trans (fifth_power_bound hc ht hη hD1 hH hlogD hlogH)
  have hbase := mul_pos hS (Real.exp_pos (-(t ^ η)))
  have hMup := Real.log_le_log (hbase.trans hM) hsize
  rw [Real.log_mul hD0.ne' hb.ne'] at hMup
  have hMlow := Real.log_lt_log hbase hM
  rw [Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp, hSlog] at hMlow
  linarith only [hMlow, hMup, hlogD, hBup, hdom]

end Goldbach.SubrootSharp
