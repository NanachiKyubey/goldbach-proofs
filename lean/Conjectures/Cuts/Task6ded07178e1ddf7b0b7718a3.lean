import Mathlib

/-!
Premise 1/2 of the cut of `L-goldbach-cut-9680c33cd29069180d668570`.

For an odd prime `x1 < 1024` we must exhibit an odd prime `x5` with
`x1 < x5 ≤ ⌊(2 x1 + 61 (log (2 x1))^2) / 2⌋`.

The witness is the prime given by Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`),
which satisfies `x1 < x5 ≤ 2 x1`; it is odd because it exceeds the odd prime `x1 ≥ 3`.
So it only remains to check `2 x1 ≤ ⌊(2 x1 + 61 (log (2 x1))^2) / 2⌋`, i.e.
`2 x1 ≤ 61 (log (2 x1))^2`.  This is a finite-range real inequality: on each dyadic block
`2^k ≤ 2 x1 < 2^(k+1)` (with `k ∈ {2,4,6,8,10}` for `x1 < 1024`) monotonicity of `log`
and `log 2 > 0.6931` give `log (2 x1) ≥ k log 2 > 0.6931 k`, and
`61 (0.6931 k)^2 ≥ 2^(k+1)` holds in every block.
-/

namespace Conjectures.Cuts.Task6ded07178e1ddf7b0b7718a3_aux

/-- Monotonicity of `log` on a dyadic block: if `2 ^ k ≤ 2 * x1` then `k * log 2 ≤ log (2 x1)`. -/
lemma log_lower (x1 k : ℕ) (h : 2 ^ k ≤ 2 * x1) :
    (k : ℝ) * Real.log 2 ≤ Real.log ((2 : ℝ) * (x1 : ℝ)) := by
  have hkpos : 0 < 2 ^ k := by positivity
  have hx1n : 0 < x1 := by omega
  have hx1 : (0 : ℝ) < (x1 : ℝ) := by exact_mod_cast hx1n
  have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hkpos
  have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) * (x1 : ℝ) := by exact_mod_cast h
  have h2 := Real.log_le_log hpos h1
  rw [Nat.cast_pow, Real.log_pow] at h2
  exact h2

/-- The finite-range estimate `2 x1 ≤ 61 (log (2 x1))^2` on one dyadic block. -/
lemma two_mul_le_log_sq (x1 k B : ℕ) (hk : 2 ^ k ≤ 2 * x1) (hB : 2 * x1 ≤ B)
    (hnum : (B : ℝ) ≤ 61 * ((0.6931 : ℝ) * (k : ℝ)) ^ 2) :
    (2 : ℝ) * (x1 : ℝ) ≤ 61 * Real.log ((2 : ℝ) * (x1 : ℝ)) ^ 2 := by
  have hL := log_lower x1 k hk
  have hlog2 : (0.6931 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (0.6931 : ℝ) * (k : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    nlinarith
  have h2 : (0.6931 : ℝ) * (k : ℝ) ≤ Real.log ((2 : ℝ) * (x1 : ℝ)) := h1.trans hL
  have h3 : ((0.6931 : ℝ) * (k : ℝ)) ^ 2 ≤ Real.log ((2 : ℝ) * (x1 : ℝ)) ^ 2 := by
    nlinarith [h2, mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤
      (0.6931 : ℝ) * (k : ℝ) + Real.log ((2 : ℝ) * (x1 : ℝ)))]
  have h4 : (2 : ℝ) * (x1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  linarith

end Conjectures.Cuts.Task6ded07178e1ddf7b0b7718a3_aux

theorem Conjectures.Cuts.Task6ded07178e1ddf7b0b7718a3 :
    ∀ (x1 : ℕ), Nat.Prime x1 → Odd x1 → x1 < (1024 : ℕ) → ∃ (x5 : ℕ), Nat.Prime x5 ∧ Odd x5 ∧ x1 < x5 ∧ x5 ≤ ⌊((2 : ℝ) * ↑x1 + (61 : ℝ) * Real.log ((2 : ℝ) * ↑x1) ^ (2 : ℕ)) / (2 : ℝ)⌋₊ := by
  intro x1 hp hodd hlt
  have hx2 : 2 ≤ x1 := hp.two_le
  have hx3 : 3 ≤ x1 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have hx0 : x1 ≠ 0 := by omega
  obtain ⟨p, hpp, hplt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul x1 hx0
  refine ⟨p, hpp, hpp.odd_of_ne_two (by omega), hplt, ?_⟩
  have hkey : (2 : ℝ) * (x1 : ℝ) ≤ 61 * Real.log ((2 : ℝ) * (x1 : ℝ)) ^ 2 := by
    have h3 : 3 ≤ x1 := hx3
    rcases Nat.lt_or_ge x1 8 with h | h
    · exact Conjectures.Cuts.Task6ded07178e1ddf7b0b7718a3_aux.two_mul_le_log_sq x1 2 16
        (by omega) (by omega) (by norm_num)
    · rcases Nat.lt_or_ge x1 32 with h' | h'
      · exact Conjectures.Cuts.Task6ded07178e1ddf7b0b7718a3_aux.two_mul_le_log_sq x1 4 64
          (by omega) (by omega) (by norm_num)
      · rcases Nat.lt_or_ge x1 128 with h'' | h''
        · exact Conjectures.Cuts.Task6ded07178e1ddf7b0b7718a3_aux.two_mul_le_log_sq x1 6 256
            (by omega) (by omega) (by norm_num)
        · rcases Nat.lt_or_ge x1 512 with h''' | h'''
          · exact Conjectures.Cuts.Task6ded07178e1ddf7b0b7718a3_aux.two_mul_le_log_sq x1 8 1024
              (by omega) (by omega) (by norm_num)
          · exact Conjectures.Cuts.Task6ded07178e1ddf7b0b7718a3_aux.two_mul_le_log_sq x1 10 2048
              (by omega) (by omega) (by norm_num)
  have hfloor : 2 * x1 ≤ ⌊((2 : ℝ) * ↑x1 + (61 : ℝ) * Real.log ((2 : ℝ) * ↑x1) ^ (2 : ℕ)) / (2 : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  omega
