import Mathlib

private def taskPowSq {P : ℕ} (x : ZMod P) : ZMod P := x * x

private def taskPowCb {P : ℕ} (x : ZMod P) : ZMod P := x * x * x

private lemma taskPowSq_iterate {P : ℕ} (k : ℕ) (x : ZMod P) :
    taskPowSq^[k] x = x ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    simp [taskPowSq, pow_two]

private lemma taskPowCb_iterate {P : ℕ} (k : ℕ) (x : ZMod P) :
    taskPowCb^[k] x = x ^ (3 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    simp [taskPowCb, pow_three, mul_assoc]

private lemma task_prime_witness : Nat.Prime 1253826625537 := by
  have hpow : (5 : ZMod 1253826625537) ^ (1253826625537 - 1) = 1 := by
    have hcalc : taskPowSq (taskPowCb (taskPowCb^[13] (taskPowSq^[17] (5 : ZMod 1253826625537)))) = 1 := by
      decide
    rw [taskPowSq_iterate, taskPowCb_iterate, taskPowCb, taskPowSq] at hcalc
    rw [← hcalc]
    have hexp : 1253826625537 - 1 = 2 ^ 17 * 3 ^ 13 * 3 * 2 := by norm_num
    rw [hexp, pow_mul, pow_mul, pow_mul]
    ring
  refine lucas_primality 1253826625537 5 hpow ?_
  intro q hq hqdvd
  have hfac : 1253826625537 - 1 = 2 ^ 18 * 3 ^ 14 := by norm_num
  rw [hfac] at hqdvd
  have hq23 : q = 2 ∨ q = 3 := by
    rcases hq.dvd_mul.mp hqdvd with hd2 | hd3
    · left
      exact ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd2))
    · right
      exact ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd3))
  rcases hq23 with rfl | rfl
  · have h2 : taskPowCb (taskPowCb^[13] (taskPowSq^[17] (5 : ZMod 1253826625537))) ≠ 1 := by
      decide
    rw [taskPowSq_iterate, taskPowCb_iterate, taskPowCb] at h2
    have he2 : (1253826625537 - 1) / 2 = 2 ^ 17 * 3 ^ 13 * 3 := by norm_num
    rw [he2]
    convert h2 using 1
    rw [pow_mul, pow_mul]
    ring
  · have h3 : taskPowSq (taskPowCb^[13] (taskPowSq^[17] (5 : ZMod 1253826625537))) ≠ 1 := by
      decide
    rw [taskPowSq_iterate, taskPowCb_iterate, taskPowSq] at h3
    have he3 : (1253826625537 - 1) / 3 = 2 ^ 17 * 3 ^ 13 * 2 := by norm_num
    rw [he3]
    convert h3 using 1
    rw [pow_mul, pow_mul]
    ring

theorem Conjectures.Cuts.Task808609f940c1d2a7e211c8e4 : (∀ (x1 : ℕ), x1 ≠ (0 : ℕ) → x1 ≤ (10 : ℕ) ^ (6 : ℕ) → ∃ (x4 : ℕ) (x5 : ℕ), x1 < x4 ∧ Nat.Prime x5 ∧ x5 ∣ x4 ^ (2 : ℕ) + (1 : ℕ) ∧ x4 ^ (331 : ℕ) < x5 ^ (250 : ℕ)) := by
  intro x1 _ hx1
  refine ⟨1119744, 1253826625537, by omega, task_prime_witness, dvd_rfl, ?_⟩
  calc (1119744 : ℕ) ^ 331
      < 1119744 ^ (2 * 250) := Nat.pow_lt_pow_right (by omega) (by omega)
    _ = (1119744 ^ 2) ^ 250 := by rw [Nat.pow_mul]
    _ < 1253826625537 ^ 250 := Nat.pow_lt_pow_left (by omega) (by omega)
