import Goldbach.PowerSavingDefs
import Goldbach.ModelCountAux2

namespace Goldbach

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace PowerSavingGap

open ModelCount

private lemma ram_one (res : ℕ) : ram 1 res = 1 := by
  simpa using sum_ram_divisors res 1 Nat.one_pos

private lemma ram_prime (res : ℕ) {p : ℕ} (hp : p.Prime) :
    ram p res = (if p ∣ res then (p : ℝ) else 0) - 1 := by
  have h := sum_ram_divisors res p hp.pos
  rw [hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton, ram_one] at h
  linarith

private lemma ram_mul_of_coprime (res : ℕ) {d t : ℕ} (hdt : d.Coprime t) :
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
private lemma coprime_ram_sum (t res : ℕ) :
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

/-- The main terms of the divisor-class counts sum to the normalized unit density. -/
private lemma model_class_density (R t res : ℕ) (ht : 0 < t) (htR : t ≤ R) :
    (∑ d ∈ Icc 1 R, modelWeight R d * gterm d t res) =
      if res.Coprime t then (1 : ℝ) / t.totient else 0 := by
  have ht₀ : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  apply mul_left_cancel₀ ht₀
  rw [mul_sum]
  calc
    _ = ∑ d ∈ Icc 1 R, ∑ q ∈ t.divisors.filter (fun q => q ∣ d),
        modelWeight R d / (d : ℝ) * ram q res := by
      refine sum_congr rfl fun d hd => ?_
      have hd₁ : 0 < d := (mem_Icc.mp hd).1
      have hd₀ : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
      have hg := Nat.gcd_pos_of_pos_left t hd₁
      have hdiv : (d.gcd t).divisors = t.divisors.filter (fun q => q ∣ d) := by
        ext q
        simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter]
        exact ⟨fun h => ⟨⟨h.1.2, ht.ne'⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, hg.ne'⟩⟩
      rw [gterm, ← sum_ram_divisors res _ hg, hdiv, ← mul_sum]
      field_simp
    _ = ∑ q ∈ t.divisors, ∑ d ∈ (Icc 1 R).filter (fun d => q ∣ d),
        modelWeight R d / (d : ℝ) * ram q res := by
      exact sum_comm' (h := by
        intro d q
        simp only [mem_filter]
        tauto)
    _ = ∑ q ∈ t.divisors, (μ q : ℝ) / (q.totient : ℝ) * ram q res := by
      refine sum_congr rfl fun q hq => ?_
      have hqt := (Nat.mem_divisors.mp hq).1
      have hqR : q ∈ Icc 1 R :=
        mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hqt ht, (Nat.le_of_dvd ht hqt).trans htR⟩
      rw [← sum_mul, weight_key R q hqR]
    _ = _ := by
      rw [coprime_ram_sum]
      split_ifs
      · rw [mul_one_div]
      · rw [mul_zero]

end PowerSavingGap

open PowerSavingGap ModelCount

/-- The model's class mass differs from its unit density by at most the total weight. -/
theorem ps_model_class_of : ps_model_class := by
  intro R t res lo hi ht htR hlo
  let T := (Ioc lo hi).filter (fun n => n ≡ res [MOD t])
  let count (d : ℕ) : ℝ := ((T.filter (fun n => n ≡ 0 [MOD d])).card : ℝ)
  let gap : ℝ := (hi : ℝ) - lo
  have hsum : classSum (model R) lo hi t res =
      ((∑ d ∈ Icc 1 R, modelWeight R d * count d : ℝ) : ℂ) := by
    change (∑ n ∈ T, model R n) = _
    simp only [model, ← Complex.ofReal_sum]
    congr 1
    simp only [modelR]
    rw [sum_comm' (t' := Icc 1 R) (s' := fun d => T.filter (fun n => n ≡ 0 [MOD d]))
      (h := by intro n d; simp only [mem_filter, Nat.modEq_zero_iff_dvd]; tauto)]
    refine sum_congr rfl fun d _ => ?_
    simp [count, sum_const, nsmul_eq_mul, mul_comm]
  have hdens : ((∑ d ∈ Icc 1 R, modelWeight R d * gterm d t res : ℝ) : ℂ) = dens t res := by
    rw [model_class_density R t res ht htR, dens]
    split_ifs <;> simp
  have hmain : ((hi - lo : ℕ) : ℂ) * dens t res =
      ((gap * ∑ d ∈ Icc 1 R, modelWeight R d * gterm d t res : ℝ) : ℂ) := by
    simp [gap, Nat.cast_sub hlo, hdens]
  rw [hsum, hmain, ← Complex.ofReal_sub, Complex.norm_real, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have herr : |count d - gap * gterm d t res| ≤ 1 := by
    simpa only [count, T, gap, filter_filter, and_comm] using
      card_pair_bound lo hi d t res (mem_Icc.mp hd).1 ht hlo
  rw [show modelWeight R d * count d - gap * (modelWeight R d * gterm d t res) =
    modelWeight R d * (count d - gap * gterm d t res) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) herr

end Goldbach
