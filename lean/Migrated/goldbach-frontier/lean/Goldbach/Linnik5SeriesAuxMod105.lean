import Goldbach.Linnik5Defs
import Goldbach.Linnik5SeriesAuxCheck

/-!
# Module 5T, part 2: the modulus-105 certificate `lk5_mod105`

`joint5 n` is rewritten as `(400 W₅ - 6192 W₃) / 1492992000` with `W_k = LkG.jointW k (n % 105)`,
exactly as `LkG.joint_eq` does for K = 4 (orders, weights and divisors of 105 from `LkG`).
The kernel check of `Linnik5SeriesAuxCheck` then gives the minimum `jointMin5` at residue 21.
-/

namespace Goldbach.Lk5T

open Finset Goldbach.Linnik Goldbach.Linnik5 Goldbach.LkG

/-- The joint signed orbit mean for `k = 5, 3` as an explicit rational combination of tables. -/
lemma joint5_eq (n : ℕ) : joint5 n =
    ((400 * jointW 5 (n % 105) : ℕ) - (6192 * jointW 3 (n % 105) : ℕ) : ℝ) / 1492992000 := by
  unfold joint5
  rw [divisors_105]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  have e1 := orbit_d_eq (d := 1) (o := 1) (by norm_num) (by norm_num) ord_1
  have e3 := orbit_d_eq (d := 3) (o := 2) (by norm_num) (by norm_num) ord_3
  have e5 := orbit_d_eq (d := 5) (o := 4) (by norm_num) (by norm_num) ord_5
  have e7 := orbit_d_eq (d := 7) (o := 3) (by norm_num) (by norm_num) ord_7
  have e15 := orbit_d_eq (d := 15) (o := 4) (by norm_num) (by norm_num) ord_15
  have e21 := orbit_d_eq (d := 21) (o := 6) (by norm_num) (by norm_num) ord_21
  have e35 := orbit_d_eq (d := 35) (o := 12) (by norm_num) (by norm_num) ord_35
  have e105 := orbit_d_eq (d := 105) (o := 12) (by norm_num) (by norm_num) ord_105
  simp only [e1, e3, e5, e7, e15, e21, e35, e105, hWeight_1', hWeight_3, hWeight_5, hWeight_7,
    hWeight_15, hWeight_21, hWeight_35, hWeight_105]
  unfold jointW coeff3
  push_cast
  ring

/-- The certificate `lk5_mod105`: minimum `19953401/15552000`, attained at residue 21. -/
theorem mod105_5 : lk5_mod105 := by
  refine ⟨fun n => ?_, ?_⟩
  · rw [joint5_eq, jointMin5]
    have h := jointW5_le (n % 105) (Nat.mod_lt _ (by norm_num))
    have h' : (6192 * jointW 3 (n % 105) + 1915526496 : ℝ) ≤ 400 * jointW 5 (n % 105) := by
      exact_mod_cast h
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [joint5_eq, jointMin5]
    have h' : (400 * jointW 5 21 : ℝ) = 6192 * jointW 3 21 + 1915526496 := by
      exact_mod_cast jointW5_21
    rw [show (21 : ℕ) % 105 = 21 by norm_num]
    push_cast
    rw [h']
    ring

end Goldbach.Lk5T
