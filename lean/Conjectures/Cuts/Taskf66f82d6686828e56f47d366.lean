import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma lin_le_pow2 (q : ℕ) (hq : 15 ≤ q) : 160 * q + 176 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

theorem Conjectures.Cuts.Taskf66f82d6686828e56f47d366 :
    ∃ (x1 : ℕ), ∀ (x2 x3 x4 : ℕ),
      x1 ≤ x2 → x2 ≤ x3 → x3 ≤ (2 : ℕ) * x2 → (0 : ℕ) < x4 →
      (↑x2 : ℝ) ^ (1 / 10 : ℝ) / (2 : ℝ) ≤ (↑x4 : ℝ) →
      (↑(Nat.log (2 : ℕ) (x3 + (4 : ℕ)) * ((x3 + (2 : ℕ)) / x4 + (1 : ℕ)) + (1 : ℕ)) : ℝ) ≤
        (↑x2 : ℝ) ^ (19 / 20 : ℝ) := by
  refine ⟨2 ^ 300, fun x2 x3 x4 hx12 hx23 hx32 hx4pos hx4lb => ?_⟩
  have h2_300 : 4 ≤ 2 ^ 300 :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 300))
  have hx2_ge4 : 4 ≤ x2 := le_trans h2_300 hx12
  have hx2R_pos : (0 : ℝ) < (x2 : ℝ) := by exact_mod_cast (by omega : 0 < x2)
  have hL_ge : 300 ≤ Nat.log 2 x2 := Nat.le_log_of_pow_le (by decide : 1 < 2) hx12
  have hpowL : 2 ^ Nat.log 2 x2 ≤ x2 := Nat.pow_log_le_self 2 (by omega)
  have hlog_x3 : Nat.log 2 (x3 + 4) ≤ Nat.log 2 x2 + 2 := by
    have hle : x3 + 4 ≤ (x2 * 2) * 2 := by omega
    calc
      Nat.log 2 (x3 + 4) ≤ Nat.log 2 ((x2 * 2) * 2) := Nat.log_mono_right hle
      _ = Nat.log 2 (x2 * 2) + 1 := Nat.log_mul_base (by decide : 1 < 2) (by omega)
      _ = Nat.log 2 x2 + 1 + 1 := by rw [Nat.log_mul_base (by decide : 1 < 2) (by omega)]
      _ = Nat.log 2 x2 + 2 := by omega
  set L : ℕ := Nat.log 2 x2
  set q : ℕ := L / 20
  have hq : 15 ≤ q := by omega
  have hlin : 8 * (Nat.log 2 (x3 + 4) + 1) ≤ 2 ^ q := by
    have hqpow := lin_le_pow2 q hq
    omega
  have hpow20 : (8 * (Nat.log 2 (x3 + 4) + 1)) ^ 20 ≤ x2 := by
    calc
      (8 * (Nat.log 2 (x3 + 4) + 1)) ^ 20 ≤ (2 ^ q) ^ 20 := Nat.pow_le_pow_left hlin 20
      _ = 2 ^ (q * 20) := (pow_mul 2 q 20).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ x2 := hpowL
  have hpow20R : (((8 * (Nat.log 2 (x3 + 4) + 1) : ℕ) : ℝ)) ^ (20 : ℕ) ≤ (x2 : ℝ) := by
    exact_mod_cast hpow20
  have hk_rpow : (8 : ℝ) * ((Nat.log 2 (x3 + 4) : ℝ) + 1) ≤ (x2 : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : ((((8 * (Nat.log 2 (x3 + 4) + 1) : ℕ) : ℝ)) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) ≤
        (x2 : ℝ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpow20R (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    push_cast at h1
    exact h1
  have hdiv_nat : (x3 + 2) / x4 * x4 ≤ 3 * x2 := by
    calc
      (x3 + 2) / x4 * x4 ≤ x3 + 2 := Nat.div_mul_le_self (x3 + 2) x4
      _ ≤ 3 * x2 := by omega
  have hdiv_mul : (↑((x3 + 2) / x4) : ℝ) * (x4 : ℝ) ≤ 3 * (x2 : ℝ) := by
    exact_mod_cast hdiv_nat
  have hr10_pos : (0 : ℝ) < (x2 : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hx2R_pos _
  have hsplit1 : (x2 : ℝ) ^ (9 / 10 : ℝ) * (x2 : ℝ) ^ (1 / 10 : ℝ) = (x2 : ℝ) := by
    rw [← Real.rpow_add hx2R_pos]
    norm_num
  have hdiv_le : (↑((x3 + 2) / x4) : ℝ) ≤ 6 * (x2 : ℝ) ^ (9 / 10 : ℝ) := by
    have hmul : (↑((x3 + 2) / x4) : ℝ) * (x2 : ℝ) ^ (1 / 10 : ℝ) ≤
        (6 * (x2 : ℝ) ^ (9 / 10 : ℝ)) * (x2 : ℝ) ^ (1 / 10 : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (↑((x3 + 2) / x4) : ℝ) := Nat.cast_nonneg _
      have hstep : (↑((x3 + 2) / x4) : ℝ) * ((x2 : ℝ) ^ (1 / 10 : ℝ) / 2) ≤ 3 * (x2 : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hx4lb hnonneg) hdiv_mul
      linarith [hsplit1]
    exact le_of_mul_le_mul_right hmul hr10_pos
  have hy_ge1 : (1 : ℝ) ≤ (x2 : ℝ) ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x2)) (by norm_num)
  have hsplit2 : (x2 : ℝ) ^ (1 / 20 : ℝ) * (x2 : ℝ) ^ (9 / 10 : ℝ) = (x2 : ℝ) ^ (19 / 20 : ℝ) := by
    rw [← Real.rpow_add hx2R_pos]
    norm_num
  have hk_nonneg : (0 : ℝ) ≤ (Nat.log 2 (x3 + 4) : ℝ) := Nat.cast_nonneg _
  push_cast
  nlinarith [hk_rpow, hdiv_le, hy_ge1, hsplit2, hk_nonneg]
