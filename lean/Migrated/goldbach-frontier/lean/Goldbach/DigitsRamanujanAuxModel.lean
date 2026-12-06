import Goldbach.DigitsDefs

/-!
# Goldbach.DigitsRamanujanAuxModel (module M4, part 1)

Public copies, in the namespace `Goldbach.Digits.Ram`, of the private lemmas `ram_one`, `ram_prime`,
`ram_mul_of_coprime` and `coprime_ram_sum` of `Goldbach/PowerSavingGapAuxModel.lean`
(namespace `Goldbach.PowerSavingGap`).  The only change is the namespace and the removal of
`private`; the proofs are verbatim.

The Ramanujan sum `c_q(a) = ModelCount.ram q a` is multiplicative in `q`, equal to `1` at `q = 1`
and `[p ∣ a] p - 1` at primes, and the Möbius-weighted sum over all divisors of `t` is the
unit density: `∑_{q ∣ t} μ(q)/φ(q) c_q(res) = [gcd(res, t) = 1] t/φ(t)`.
-/

namespace Goldbach

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Digits
namespace Ram

open ModelCount

lemma ram_one (res : ℕ) : ram 1 res = 1 := by
  simpa using sum_ram_divisors res 1 Nat.one_pos

lemma ram_prime (res : ℕ) {p : ℕ} (hp : p.Prime) :
    ram p res = (if p ∣ res then (p : ℝ) else 0) - 1 := by
  have h := sum_ram_divisors res p hp.pos
  rw [hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton, ram_one] at h
  linarith

lemma ram_mul_of_coprime (res : ℕ) {d t : ℕ} (hdt : d.Coprime t) :
    ram (d * t) res = ram d res * ram t res := by
  let hit : ArithmeticFunction ℤ := ⟨fun n => if n ∣ res then (n : ℤ) else 0, by simp⟩
  have hh : hit.IsMultiplicative := by
    refine ⟨by simp [hit], ?_⟩
    intro m n hmn
    have hdiv : m * n ∣ res ↔ m ∣ res ∧ n ∣ res :=
      ⟨fun h => ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩,
        fun h => hmn.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases hm : m ∣ res <;> by_cases hn : n ∣ res <;> simp [hit, hdiv, hm, hn]
  have hram (q : ℕ) : ram q res = (((μ * hit) q : ℤ) : ℝ) := by
    rw [ram, ArithmeticFunction.mul_apply, Int.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [hit, ArithmeticFunction.coe_mk, Int.cast_mul]
    split_ifs <;> simp
  rw [hram (d * t), (isMultiplicative_moebius.mul hh).map_mul_of_coprime hdt,
    Int.cast_mul, ← hram d, ← hram t]

/-- The Möbius-weighted Ramanujan sum over all divisors of the modulus. -/
lemma coprime_ram_sum (t res : ℕ) :
    (∑ q ∈ t.divisors, (μ q : ℝ) / (q.totient : ℝ) * ram q res) =
      if res.Coprime t then (t : ℝ) / t.totient else 0 := by
  let coeff : ArithmeticFunction ℝ :=
    ⟨fun q => (μ q : ℝ) / (q.totient : ℝ) * ram q res, by simp⟩
  let total : ArithmeticFunction ℝ := coeff * (ζ : ArithmeticFunction ℝ)
  let units : ArithmeticFunction ℝ :=
    ⟨fun q => if res.Coprime q then (q : ℝ) / q.totient else 0, by simp⟩
  have hone : coeff 1 = 1 := by simp [coeff, ram_one]
  have hc : coeff.IsMultiplicative := by
    refine ⟨hone, ?_⟩
    intro d q h
    change (μ (d * q) : ℝ) / ((d * q).totient : ℝ) * ram (d * q) res = _
    rw [isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h,
      ram_mul_of_coprime res h, Int.cast_mul, Nat.cast_mul]
    simp only [coeff, ArithmeticFunction.coe_mk, div_eq_mul_inv, mul_inv]
    ring
  have htotal : total.IsMultiplicative := hc.mul (isMultiplicative_zeta.natCast (R := ℝ))
  have hu : units.IsMultiplicative := by
    refine ⟨by simp [units], ?_⟩
    intro d q h
    change (if res.Coprime (d * q) then (↑(d * q) : ℝ) / ((d * q).totient : ℝ) else 0) = _
    simp only [units, ArithmeticFunction.coe_mk, Nat.coprime_mul_iff_right]
    by_cases hd : res.Coprime d
    · by_cases hq : res.Coprime q
      · rw [if_pos ⟨hd, hq⟩, if_pos hd, if_pos hq, Nat.totient_mul h, Nat.cast_mul,
          Nat.cast_mul, mul_div_mul_comm]
      · rw [if_neg (fun h : res.Coprime d ∧ res.Coprime q => hq h.2), if_neg hq, mul_zero]
    · rw [if_neg (fun h : res.Coprime d ∧ res.Coprime q => hd h.1), if_neg hd, zero_mul]
  have heq : total = units := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers total htotal units hu).mpr ?_
    intro p k hp
    cases k with
    | zero => simp only [pow_zero, htotal.map_one, hu.map_one]
    | succ i =>
      have hzero : (∑ j ∈ range i, coeff (p ^ (j + 1 + 1))) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        have hne : j + 1 + 1 ≠ 0 := by omega
        simp [coeff, moebius_apply_prime_pow hp hne]
      have hsum : total (p ^ (i + 1)) = 1 + coeff p := by
        change (coeff * (ζ : ArithmeticFunction ℝ)) (p ^ (i + 1)) = _
        rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ',
          sum_range_succ', hzero, pow_zero, pow_one, hone]
        ring
      have hpower : (p : ℝ) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hunit : res.Coprime (p ^ (i + 1)) ↔ ¬ p ∣ res := by
        rw [Nat.coprime_pow_right_iff (by omega),
          (show res.Coprime p ↔ p.Coprime res from Nat.coprime_comm), hp.coprime_iff_not_dvd]
      have hpφ : (p : ℝ) - 1 ≠ 0 := by
        have h : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
        linarith
      change total (p ^ (i + 1)) =
        if res.Coprime (p ^ (i + 1)) then (↑(p ^ (i + 1)) : ℝ) / ((p ^ (i + 1)).totient : ℝ)
        else 0
      rw [hsum]
      simp only [hunit, Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow]
      rw [pow_succ, mul_div_mul_left _ _ hpower]
      change 1 + (μ p : ℝ) / (p.totient : ℝ) * ram p res = _
      rw [moebius_apply_prime hp, ram_prime res hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
      by_cases h : p ∣ res <;> simp [h] <;> field_simp <;> ring
  change (∑ q ∈ t.divisors, coeff q) = units t
  rw [← coe_mul_zeta_apply]
  exact congrArg (fun G : ArithmeticFunction ℝ => G t) heq

end Ram
end Digits

end Goldbach
