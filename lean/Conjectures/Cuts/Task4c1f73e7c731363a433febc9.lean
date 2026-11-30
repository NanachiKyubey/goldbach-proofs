import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private theorem pow_cardFactors_le (B : ℕ) :
    ∀ (k m : ℕ), m ≠ 0 → ArithmeticFunction.cardFactors m = k →
      (∀ p : ℕ, Nat.Prime p → p ∣ m → B ≤ p) → B ^ k ≤ m := by
  intro k
  induction k with
  | zero =>
    intro m hm0 _ _
    simp only [pow_zero]
    omega
  | succ k ih =>
    intro m hm0 hk hB
    have hpos : 0 < ArithmeticFunction.cardFactors m := by omega
    have hm1 : 1 < m := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp hpos
    let p : ℕ := m.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hdp : p ∣ m := Nat.minFac_dvd m
    let q : ℕ := m / p
    have hmul : p * q = m := Nat.mul_div_cancel' hdp
    have hq0 : q ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hmul
      exact hm0 hmul.symm
    have hkq : ArithmeticFunction.cardFactors q = k := by
      have h1 : ArithmeticFunction.cardFactors (p * q) = k + 1 := by rw [hmul, hk]
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq0,
          ArithmeticFunction.cardFactors_apply_prime hp] at h1
      omega
    have hBq : ∀ r : ℕ, Nat.Prime r → r ∣ q → B ≤ r := by
      intro r hr hrd
      exact hB r hr (dvd_trans hrd ⟨p, by rw [← hmul, mul_comm]⟩)
    have ihq : B ^ k ≤ q := ih q hq0 hkq hBq
    have hBp : B ≤ p := hB p hp hdp
    calc
      B ^ (k + 1) = B * B ^ k := by ring
      _ ≤ p * q := Nat.mul_le_mul hBp ihq
      _ = m := hmul

private theorem triple_iff_cardFactors_eq_three {m : ℕ} (hm1 : 1 < m) :
    (∃ u ∈ Finset.Icc (2 : ℕ) m, ∃ v ∈ Finset.Icc u m, ∃ w ∈ Finset.Icc v m,
      Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ m = u * v * w) ↔
      ArithmeticFunction.cardFactors m = 3 := by
  constructor
  · rintro ⟨u, _, v, _, w, _, hu, hv, hw, rfl⟩
    rw [ArithmeticFunction.cardFactors_mul (mul_ne_zero hu.ne_zero hv.ne_zero) hw.ne_zero,
        ArithmeticFunction.cardFactors_mul hu.ne_zero hv.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hu,
        ArithmeticFunction.cardFactors_apply_prime hv,
        ArithmeticFunction.cardFactors_apply_prime hw]
  · intro hk
    let u : ℕ := m.minFac
    have hu : Nat.Prime u := Nat.minFac_prime (by omega)
    have hdu : u ∣ m := Nat.minFac_dvd m
    let m1 : ℕ := m / u
    have hm_eq : u * m1 = m := Nat.mul_div_cancel' hdu
    have hm1_ne : m1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hm_eq
      omega
    have hk_m1 : ArithmeticFunction.cardFactors m1 = 2 := by
      have h1 : ArithmeticFunction.cardFactors (u * m1) = 3 := by rw [hm_eq, hk]
      rw [ArithmeticFunction.cardFactors_mul hu.ne_zero hm1_ne,
          ArithmeticFunction.cardFactors_apply_prime hu] at h1
      omega
    have hm1_gt1 : 1 < m1 := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
    let v : ℕ := m1.minFac
    have hv : Nat.Prime v := Nat.minFac_prime (by omega)
    have hdv : v ∣ m1 := Nat.minFac_dvd m1
    let w : ℕ := m1 / v
    have hm1_eq : v * w = m1 := Nat.mul_div_cancel' hdv
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hm1_eq
      omega
    have hk_w : ArithmeticFunction.cardFactors w = 1 := by
      have h1 : ArithmeticFunction.cardFactors (v * w) = 2 := by rw [hm1_eq, hk_m1]
      rw [ArithmeticFunction.cardFactors_mul hv.ne_zero hw_ne,
          ArithmeticFunction.cardFactors_apply_prime hv] at h1
      omega
    have hw : Nat.Prime w := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hk_w
    have hm_prod : m = u * v * w := by
      calc
        m = u * m1 := hm_eq.symm
        _ = u * (v * w) := by rw [hm1_eq]
        _ = u * v * w := by ring
    have hu2 : 2 ≤ u := hu.two_le
    have huv : u ≤ v :=
      Nat.minFac_le_of_dvd hv.two_le (dvd_trans hdv ⟨u, by rw [← hm_eq, mul_comm]⟩)
    have hvw : v ≤ w :=
      Nat.minFac_le_of_dvd hw.two_le ⟨v, by rw [← hm1_eq, mul_comm]⟩
    have hwm : w ≤ m := by
      have huv_pos : 1 ≤ u * v := by
        have h1 : 2 ≤ u := hu.two_le
        have h2 : 2 ≤ v := hv.two_le
        nlinarith
      nlinarith [hm_prod]
    have hum : u ≤ m := le_trans huv (le_trans hvw hwm)
    have hvm : v ≤ m := le_trans hvw hwm
    exact ⟨u, Finset.mem_Icc.mpr ⟨hu2, hum⟩,
           v, Finset.mem_Icc.mpr ⟨huv, hvm⟩,
           w, Finset.mem_Icc.mpr ⟨hvw, hwm⟩,
           hu, hv, hw, hm_prod⟩

theorem Conjectures.Cuts.Task4c1f73e7c731363a433febc9 : (∀ (x1 : ℕ), (1 : ℕ) < x1 → x1 < x1.minFac ^ (5 : ℕ) → (↑(ArithmeticFunction.liouville x1) + if Nat.Prime x1 then (2 : ℝ) else (0 : ℝ)) = (1 : ℝ) - if ∃ x4 ∈ Finset.Icc (2 : ℕ) x1, ∃ x5 ∈ Finset.Icc x4 x1, ∃ x6 ∈ Finset.Icc x5 x1, Nat.Prime x4 ∧ Nat.Prime x5 ∧ Nat.Prime x6 ∧ x1 = x4 * x5 * x6 then (2 : ℝ) else (0 : ℝ)) := by
  intro m hm1 hm5
  have hm0 : m ≠ 0 := by omega
  have hmin_prime : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
  have hmin_pos : 0 < m.minFac := hmin_prime.pos
  have hpow : m.minFac ^ ArithmeticFunction.cardFactors m ≤ m :=
    pow_cardFactors_le m.minFac (ArithmeticFunction.cardFactors m) m hm0 rfl
      (fun p hp hpd => Nat.minFac_le_of_dvd hp.two_le hpd)
  have hk_lt5 : ArithmeticFunction.cardFactors m < 5 := by
    by_contra hge
    have hle : 5 ≤ ArithmeticFunction.cardFactors m := by omega
    have hp5 : m.minFac ^ 5 ≤ m.minFac ^ ArithmeticFunction.cardFactors m :=
      Nat.pow_le_pow_right hmin_pos hle
    omega
  have hk_pos : 0 < ArithmeticFunction.cardFactors m :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm1
  have hliouv : ArithmeticFunction.liouville m = (-1 : ℤ) ^ ArithmeticFunction.cardFactors m :=
    ArithmeticFunction.liouville_apply hm0
  have hprime_iff : Nat.Prime m ↔ ArithmeticFunction.cardFactors m = 1 :=
    ArithmeticFunction.cardFactors_eq_one_iff_prime.symm
  have htriple_iff := triple_iff_cardFactors_eq_three hm1
  rcases (show ArithmeticFunction.cardFactors m = 1 ∨
               ArithmeticFunction.cardFactors m = 2 ∨
               ArithmeticFunction.cardFactors m = 3 ∨
               ArithmeticFunction.cardFactors m = 4 by omega) with hk | hk | hk | hk
  · have hp : Nat.Prime m := hprime_iff.mpr hk
    have hnt : ¬ ∃ x4 ∈ Finset.Icc (2 : ℕ) m, ∃ x5 ∈ Finset.Icc x4 m, ∃ x6 ∈ Finset.Icc x5 m,
        Nat.Prime x4 ∧ Nat.Prime x5 ∧ Nat.Prime x6 ∧ m = x4 * x5 * x6 := by
      rw [htriple_iff, hk]
      omega
    rw [hliouv, hk, if_pos hp, if_neg hnt]
    norm_num
  · have hnp : ¬ Nat.Prime m := by rw [hprime_iff, hk]; omega
    have hnt : ¬ ∃ x4 ∈ Finset.Icc (2 : ℕ) m, ∃ x5 ∈ Finset.Icc x4 m, ∃ x6 ∈ Finset.Icc x5 m,
        Nat.Prime x4 ∧ Nat.Prime x5 ∧ Nat.Prime x6 ∧ m = x4 * x5 * x6 := by
      rw [htriple_iff, hk]
      omega
    rw [hliouv, hk, if_neg hnp, if_neg hnt]
    norm_num
  · have hnp : ¬ Nat.Prime m := by rw [hprime_iff, hk]; omega
    have ht : ∃ x4 ∈ Finset.Icc (2 : ℕ) m, ∃ x5 ∈ Finset.Icc x4 m, ∃ x6 ∈ Finset.Icc x5 m,
        Nat.Prime x4 ∧ Nat.Prime x5 ∧ Nat.Prime x6 ∧ m = x4 * x5 * x6 :=
      htriple_iff.mpr hk
    rw [hliouv, hk, if_neg hnp, if_pos ht]
    norm_num
  · have hnp : ¬ Nat.Prime m := by rw [hprime_iff, hk]; omega
    have hnt : ¬ ∃ x4 ∈ Finset.Icc (2 : ℕ) m, ∃ x5 ∈ Finset.Icc x4 m, ∃ x6 ∈ Finset.Icc x5 m,
        Nat.Prime x4 ∧ Nat.Prime x5 ∧ Nat.Prime x6 ∧ m = x4 * x5 * x6 := by
      rw [htriple_iff, hk]
      omega
    rw [hliouv, hk, if_neg hnp, if_neg hnt]
    norm_num
