import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace TaskCf40Aux

open Finset

theorem E_nat_mul (x : ℝ) (b : ℕ) :
    Complex.exp (↑((2 : ℝ) * Real.pi * ((b : ℝ) * x)) * Complex.I) =
      Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I) ^ b := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem E_int (k : ℤ) : Complex.exp (↑((2 : ℝ) * Real.pi * (k : ℝ)) * Complex.I) = 1 := by
  have : (↑((2 : ℝ) * Real.pi * (k : ℝ)) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem geom_root (N m : ℕ) (hN : 1 ≤ N) :
    (∑ b ∈ range N, Complex.exp (↑((2 : ℝ) * Real.pi * -((m : ℝ) * b / N)) * Complex.I)) =
      if N ∣ m then (N : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set ζ := Complex.exp (↑((2 : ℝ) * Real.pi * (-(m : ℝ) / N)) * Complex.I) with hζ
  have hterm : ∀ b : ℕ, Complex.exp (↑((2 : ℝ) * Real.pi * -((m : ℝ) * b / N)) * Complex.I) = ζ ^ b := by
    intro b
    rw [hζ, ← E_nat_mul]
    congr 3
    ring
  simp_rw [hterm]
  by_cases hd : N ∣ m
  · obtain ⟨k, hk⟩ := hd
    have hz : ζ = 1 := by
      rw [hζ]
      have : (-(m : ℝ) / N) = ((-(k : ℤ) : ℤ) : ℝ) := by
        rw [hk]; push_cast; field_simp
      rw [this, E_int]
    rw [if_pos ⟨k, hk⟩, hz]
    simp
  · rw [if_neg hd]
    have hzN : ζ ^ N = 1 := by
      rw [hζ, ← E_nat_mul]
      have : ((N : ℝ) * (-(m : ℝ) / N)) = ((-(m : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, E_int]
    have hz1 : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have hk' : (2 * Real.pi * (-(m : ℝ) / N) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [← hk]; push_cast; ring
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : ((-(m : ℝ) / N : ℝ) : ℂ) = (k : ℂ) := by
        have := hk'
        apply mul_right_cancel₀ hpi
        push_cast at this ⊢
        linear_combination this
      have h3 : (-(m : ℝ) / N) = (k : ℝ) := by exact_mod_cast h2
      have h4 : (-(m : ℝ)) = (k : ℝ) * N := by
        field_simp at h3; linarith
      apply hd
      refine ⟨(-k).toNat, ?_⟩
      have h5 : (m : ℤ) = -k * N := by exact_mod_cast (by linarith : (m : ℝ) = -(k : ℝ) * N)
      have hk0 : 0 ≤ -k := by
        by_contra hneg
        simp only [not_le] at hneg
        have : (m : ℤ) < 0 := by nlinarith [show (0 : ℤ) < N from by exact_mod_cast hN]
        omega
      have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hk0
      zify
      rw [this, h5]; ring
    rw [geom_sum_eq hz1, hzN]
    simp

theorem mob_sum (g : ℕ) : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ)) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' : ((∑ d ∈ g.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) =
      ((if g = 1 then 1 else 0 : ℤ) : ℂ) := by rw [h]
  push_cast at h'
  rw [h']

theorem coprime_ind (a q : ℕ) (hq : 1 ≤ q) :
    (if a.Coprime q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors with d ∣ a, (ArithmeticFunction.moebius d : ℂ) := by
  have hg : Nat.gcd a q ≠ 0 := by
    intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
  have hset : (q.divisors.filter (fun d => d ∣ a)) = (Nat.gcd a q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, hg⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, by omega⟩, h1⟩
  rw [hset, mob_sum]

theorem reindex (q d : ℕ) (hd : d ∣ q) (hd1 : 1 ≤ d) (f : ℕ → ℂ) :
    (∑ a ∈ range q with d ∣ a, f a) = ∑ b ∈ range (q / d), f (d * b) := by
  have hset : (range q).filter (fun a => d ∣ a) = (range (q / d)).image (fun b => d * b) := by
    ext a
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h1, ⟨b, rfl⟩⟩
      refine ⟨b, ?_, rfl⟩
      obtain ⟨c, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (by omega)]
      exact lt_of_mul_lt_mul_left h1 (Nat.zero_le d)
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, ⟨b, rfl⟩⟩
      obtain ⟨c, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (by omega)] at hb
      exact Nat.mul_lt_mul_of_pos_left hb (by omega)
  rw [hset, sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

theorem ram (q m : ℕ) (hq : 1 ≤ q) :
    (∑ a ∈ range q with a.Coprime q,
      Complex.exp (↑((2 : ℝ) * Real.pi * -(↑m * ↑a / ↑q)) * Complex.I)) =
      ((∑ d ∈ q.divisors with d ∣ m, (d : ℤ) * ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
  set E : ℕ → ℂ := fun a => Complex.exp (↑((2 : ℝ) * Real.pi * -(↑m * ↑a / ↑q)) * Complex.I) with hE
  rw [sum_filter]
  have h1 : ∀ a ∈ range q, (if a.Coprime q then E a else 0) =
      ∑ d ∈ q.divisors, (if d ∣ a then (ArithmeticFunction.moebius d : ℂ) * E a else 0) := by
    intro a _
    have := coprime_ind a q hq
    rw [sum_filter] at this
    rw [show (if a.Coprime q then E a else 0) = (if a.Coprime q then (1 : ℂ) else 0) * E a by
      split_ifs <;> simp, this, sum_mul]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ d ∈ q.divisors, (∑ a ∈ range q, (if d ∣ a then (ArithmeticFunction.moebius d : ℂ) * E a else 0)) =
      (ArithmeticFunction.moebius d : ℂ) * (if (q / d) ∣ m then ((q / d : ℕ) : ℂ) else 0) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [← sum_filter, ← mul_sum, reindex q d hdq hd1]
    congr 1
    rw [← geom_root (q / d) m (Nat.div_pos (Nat.le_of_dvd (by omega) hdq) (by omega))]
    apply sum_congr rfl
    intro b _
    rw [hE]
    simp only
    congr 3
    have hqd : ((q / d : ℕ) : ℝ) = (q : ℝ) / d := Nat.cast_div hdq (by exact_mod_cast (by omega : d ≠ 0))
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [hqd]
    push_cast
    field_simp
  rw [sum_congr rfl h2]
  have h3 := Nat.sum_div_divisors q
    (fun k => (ArithmeticFunction.moebius (q / k) : ℂ) * (if k ∣ m then (k : ℂ) else 0))
  have h4 : ∀ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
      (if (q / d) ∣ m then ((q / d : ℕ) : ℂ) else 0) =
      (ArithmeticFunction.moebius (q / (q / d)) : ℂ) * (if (q / d) ∣ m then ((q / d : ℕ) : ℂ) else 0) := by
    intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)]
  rw [sum_congr rfl h4, h3]
  push_cast
  rw [sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs <;> ring

end TaskCf40Aux

open TaskCf40Aux in
theorem Conjectures.Cuts.Taskcf40ac5cc26b013c96456c4b : (∀ (x1 x2 : ℕ), (1 : ℕ) ≤ x1 → ∑ x4 ∈ Finset.range x1 with x4.Coprime x1, Complex.exp (↑((2 : ℝ) * Real.pi * -(↑x2 * ↑x4 / ↑x1)) * Complex.I) = ↑(∑ x4 ∈ x1.divisors with x4 ∣ x2, ↑x4 * ArithmeticFunction.moebius (x1 / x4))) := by
  intro q m hq
  exact ram q m hq
