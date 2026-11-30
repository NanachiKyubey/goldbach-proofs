import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem Conjectures.Cuts.Task27a5870a585f302e8f88a653 : ∀ n : ℕ, 16384 ≤ n →
      let k := Nat.log 2 n
      let L := 29 * k^2
      14 ≤ k ∧ (Real.log (n : ℝ))^2 ≤ (k : ℝ)^2 ∧
        ∃ j : ℕ, 2^k < j*L ∧ j*L < 2^(k+1) + L ∧
          n < j*L ∧ (j+1)*L ≤ ⌊(n : ℝ) + 123*(Real.log (n : ℝ))^2⌋₊ := by
  intro n hn
  let k := Nat.log 2 n
  let L := 29 * k^2
  have hk : 14 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn)
  have hlo : 2^k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hr : (14 : ℝ) ≤ k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hloR : (2 : ℝ)^k ≤ n := by exact_mod_cast hlo
  have hhiR : (n : ℝ) ≤ (2 : ℝ)^(k+1) := by exact_mod_cast hhi.le
  have hlogLo := Real.log_le_log (by positivity : (0 : ℝ) < 2^k) hloR
  have hlogHi := Real.log_le_log hnpos hhiR
  rw [Real.log_pow] at hlogLo hlogHi
  push_cast at hlogHi
  have hlow : (69/100 : ℝ) * k ≤ Real.log (n : ℝ) := by
    have htwo : (69/100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left htwo (by positivity : (0 : ℝ) ≤ k)]
  have hupp : Real.log (n : ℝ) ≤ k := by
    have htwo : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left htwo (by positivity : (0 : ℝ) ≤ (k : ℝ)+1)]
  have hnonneg : 0 ≤ Real.log (n : ℝ) := le_trans (by positivity) hlow
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (69/100 : ℝ)*k) hlow 2
  have hwidth : (58 : ℝ)*(k : ℝ)^2 ≤ 123*(Real.log (n : ℝ))^2 := by
    nlinarith [sq_nonneg (k : ℝ)]
  have hL : 0 < L := by
    have : 0 < k := by omega
    dsimp [L]
    positivity
  let j := n/L+1
  have hleft : n < j*L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (n/L))
  have hstep : j*L ≤ n+L := by
    dsimp [j]
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self n L) L
  refine ⟨hk, pow_le_pow_left₀ hnonneg hupp 2, j, hlo.trans_lt hleft,
    hstep.trans_lt (Nat.add_lt_add_right hhi L), hleft, Nat.le_floor ?_⟩
  have hend : (j+1)*L ≤ n + 2*L := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hendR : (((j+1)*L : ℕ) : ℝ) ≤ (n : ℝ) + 2*(L : ℝ) := by exact_mod_cast hend
  calc
    _ ≤ (n : ℝ) + 2*(L : ℝ) := hendR
    _ ≤ _ := by dsimp [L]; push_cast; linarith
