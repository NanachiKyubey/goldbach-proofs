import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

private theorem goldbachTailBadBound (k : ℕ) :
    (∑ m : Fin k → Fin 4,
      if (∑ i : Fin k, (2 : ℕ) ^ ((m i : ℕ) + 1)) < 24 then (1 : ℕ) else 0) ≤ 4 ^ k := by
  calc
    _ ≤ ∑ _m : Fin k → Fin 4, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro m hm
      split <;> decide
    _ = 4 ^ k := by simp

private theorem goldbachTailLogBound (N L : ℕ) (hL : L = Nat.log 2 (101 * N / 800))
    (h140 : 140 ≤ L) : Real.log (N : ℝ) ≤ ((L - 2 : ℕ) : ℝ) := by
  by_cases hN : N = 0
  · simp [hN]
  have hdiv : 101 * N / 800 < 2 ^ (L + 1) := by
    simpa only [hL] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (101 * N / 800)
  have hmul : 101 * N < 2 ^ (L + 1) * 800 := (Nat.div_lt_iff_lt_mul (by decide)).mp hdiv
  have hcap : N ≤ (2 : ℕ) ^ (L + 4) := by
    rw [show L + 4 = (L + 1) + 3 by omega, pow_add]
    norm_num
    omega
  have hcapR : (N : ℝ) ≤ (2 : ℝ) ^ (L + 4) := by exact_mod_cast hcap
  have hlog := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN : (0 : ℝ) < N) hcapR
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hprod := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ ((L + 4 : ℕ) : ℝ))
  have hL2 : 2 ≤ L := by omega
  rw [Nat.cast_sub hL2]
  push_cast at hlog hprod ⊢
  have hlR : (140 : ℝ) ≤ L := by exact_mod_cast h140
  linarith

private lemma goldbachTailRatBound (d : ℕ) (hd : 7 ≤ d) (hd' : d ≤ 10) :
    ∑ r ∈ Finset.Icc 1 d, |(d.choose r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| *
      (4 : ℝ) ^ (12 - r) / (138 : ℝ) ^ (10 - r) ≤ 1 / 4000 := by
  interval_cases d
  · have hs : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hs]
    norm_num [Finset.sum_insert, Nat.choose]
  · have hs : Finset.Icc (1 : ℕ) 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hs]
    norm_num [Finset.sum_insert, Nat.choose]
  · have hs : Finset.Icc (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
    rw [hs]
    norm_num [Finset.sum_insert, Nat.choose]
  · have hs : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [hs]
    norm_num [Finset.sum_insert, Nat.choose]

private theorem goldbachTailSummand (a b n x y : ℝ) (r : ℕ) (hr : r ≤ 10)
    (ha : 0 ≤ a) (hb : b ≤ (4 : ℝ) ^ (12 - r)) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 138 ≤ y) :
    a * b * n * x ^ 2 / y ^ (12 - r) ≤
      a * (4 : ℝ) ^ (12 - r) / (138 : ℝ) ^ (10 - r) * n := by
  have hy0 : 0 < y := by linarith
  have hpow : (138 : ℝ) ^ (10 - r) ≤ y ^ (10 - r) := pow_le_pow_left₀ (by norm_num) hy _
  have hpow0 : 0 < (138 : ℝ) ^ (10 - r) := by positivity
  have hpowY : 0 ≤ y ^ (10 - r) := by positivity
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have hb' := mul_le_mul_of_nonneg_left hb ha
  have he : 12 - r = (10 - r) + 2 := by omega
  have h₁ : a * b * n * x ^ 2 ≤ (a * (4 : ℝ) ^ (12 - r) * n) * y ^ 2 := by
    calc
      _ ≤ (a * (4 : ℝ) ^ (12 - r) * n) * x ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' hn) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  calc
    _ ≤ (a * (4 : ℝ) ^ (12 - r) * n) * y ^ 2 / y ^ (12 - r) := div_le_div_of_nonneg_right h₁ (by positivity)
    _ = (a * (4 : ℝ) ^ (12 - r) * n) / y ^ (10-r) := by
      rw [show y^(12-r) = y^(10-r)*y^2 by rw [he,pow_add]]
      field_simp
    _ ≤ (a * (4 : ℝ) ^ (12 - r) * n) / (138 : ℝ) ^ (10-r) := div_le_div_of_nonneg_left (by positivity) hpow0 hpow
    _ = _ := by ring

theorem Conjectures.Cuts.Task1fa1483365e1686ae6061b20 : (∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     Even x1 →       (140 : ℕ) ≤ Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ)) →         ∀ (x5 : ℕ),           (7 : ℕ) ≤ x5 →             x5 ≤ (10 : ℕ) →               have x8 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));               have x9 : ℝ := ↑(x8 - (2 : ℕ));               have x10 : ℕ → ℝ := fun (x10 : ℕ) => ↑(x5.choose x10) * (-1 / 5 : ℝ) ^ x10 / (4 / 5 : ℝ) ^ x5;               have x11 : ℕ → ℕ := fun (x11 : ℕ) => ∑ x12 : Fin x11 → Fin (4 : ℕ), if ∑ x13 : Fin x11, (2 : ℕ) ^ (↑(x12 x13) + (1 : ℕ)) < (24 : ℕ) then (1 : ℕ) else (0 : ℕ);               have x12 : ℝ := ∑ x12 ∈ Finset.Icc (1 : ℕ) x5, |x10 x12| * ↑(x11 ((12 : ℕ) - x12)) * ↑x1 * Real.log ↑x1 ^ (2 : ℕ) / x9 ^ ((12 : ℕ) - x12);               x12 ≤ ↑x1 / (1000 : ℝ)) := by
  classical
  intro N hN _hEven h140 d hd hd'
  dsimp only
  let L := Nat.log 2 (101 * N / 800)
  let Y : ℝ := ((L - 2 : ℕ) : ℝ)
  let A (r : ℕ) := |(d.choose r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d|
  let B (k : ℕ) := ∑ m : Fin k → Fin 4, if (∑ i : Fin k, (2 : ℕ) ^ ((m i : ℕ) + 1)) < 24 then (1 : ℕ) else 0
  change (∑ r ∈ Finset.Icc 1 d, A r * (B (12-r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Y ^ (12-r)) ≤ (N : ℝ) / 1000
  have hY : 138 ≤ Y := by
    change (138 : ℝ) ≤ ((L - 2 : ℕ) : ℝ)
    exact_mod_cast (show 138 ≤ L - 2 by change 140 ≤ L at h140; omega)
  have hlog := goldbachTailLogBound N L rfl h140
  have hN1 : 1 ≤ N := by omega
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hS := goldbachTailRatBound d hd hd'
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 d, (A r * (4 : ℝ) ^ (12-r) / (138 : ℝ) ^ (10-r)) * N := by
      apply Finset.sum_le_sum
      intro r hr
      have hb : (B (12-r) : ℝ) ≤ (4 : ℝ) ^ (12-r) := by exact_mod_cast goldbachTailBadBound (12-r)
      exact goldbachTailSummand _ _ _ _ _ r ((Finset.mem_Icc.mp hr).2.trans hd') (abs_nonneg _) hb (Nat.cast_nonneg N) hlog0 hlog hY
    _ = (∑ r ∈ Finset.Icc 1 d, A r * (4 : ℝ) ^ (12-r) / (138 : ℝ) ^ (10-r)) * N := by rw [Finset.sum_mul]
    _ ≤ (1 / 4000 : ℝ) * N := mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg N)
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) N]
