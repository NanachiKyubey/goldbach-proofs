import GBLinnikMajorAnalyticCompactGauss
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace GBLinnikMajorAnalyticCompactRamanujan

/- The finite Ramanujan evaluation below reuses the proof from the Goldbach
   workspace module Conjectures.Goldbach.MajorArcAbelApproximation.
   The character-coefficient adapter is specific to the Linnik model. -/
noncomputable def abelE (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma class_split_aux_complete_phase_sum (m a : ℕ) (hm : 0 < m) :
    ∑ b ∈ Finset.range m, abelE ((a : ℝ) * (b : ℝ) / m) =
      if m ∣ a then (m : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * a / m)
  have hz : z = 1 ↔ m ∣ a :=
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hm.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow (b : ℕ) : abelE ((a : ℝ) * (b : ℝ) / m) = z ^ b := by
    rw [← Complex.exp_nat_mul]
    unfold abelE
    push_cast
    congr 1
    field_simp
  simp_rw [hpow]
  by_cases h : m ∣ a
  · simp [h, hz.mpr h]
  · simp only [h, ite_false]
    have hzm : z ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * a / m) =
          a * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I a
    have hsum := geom_sum_mul z m
    rw [hzm, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right
      (sub_ne_zero.mpr (fun hz1 => h (hz.mp hz1)))

lemma class_split_aux_coprime_indicator (q b : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if Nat.Coprime b q then 1 else 0 := by
  have hg : Nat.gcd b q ≠ 0 := (Nat.gcd_pos_of_pos_right b hq).ne'
  have hs : q.divisors.filter (fun d => d ∣ b) = (Nat.gcd b q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq.ne', hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hs]
  have h := DFunLike.congr_fun
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℂ)) (Nat.gcd b q)
  simpa only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply, Nat.Coprime] using h

lemma class_split_aux_multiples_phase_sum (q a d : ℕ) (hq : 0 < q) (hd : d ∣ q) :
    ∑ b ∈ (Finset.range q).filter (fun b => d ∣ b),
        abelE ((a : ℝ) * (b : ℝ) / q) =
      if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0 := by
  obtain ⟨m, rfl⟩ := hd
  have hd : 0 < d := Nat.pos_of_mul_pos_right hq
  have hm : 0 < m := Nat.pos_of_mul_pos_left hq
  rw [Nat.mul_div_cancel_left _ hd, ← class_split_aux_complete_phase_sum m a hm]
  symm
  apply Finset.sum_nbij' (d * ·) (· / d)
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hd),
        dvd_mul_right d j⟩
  · intro k hk
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hd).mpr
      (by simpa [Nat.mul_comm] using Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  · intro j _
    exact Nat.mul_div_cancel_left j hd
  · intro k hk
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
  · intro j _
    unfold abelE
    push_cast
    congr 1
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp

lemma class_split_aux_ramanujan_sum (q a : ℕ) (hq : 0 < q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        abelE ((a : ℝ) * (b : ℝ) / q) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0) := by
  calc
    _ = ∑ b ∈ Finset.range q,
        (∑ d ∈ q.divisors,
          if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
          abelE ((a : ℝ) * (b : ℝ) / q) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      rw [class_split_aux_coprime_indicator q b hq]
      by_cases h : Nat.Coprime b q <;> simp [h]
    _ = ∑ d ∈ q.divisors, ∑ b ∈ Finset.range q,
        (if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
          abelE ((a : ℝ) * (b : ℝ) / q) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← class_split_aux_multiples_phase_sum q a d hq (Nat.dvd_of_mem_divisors hd),
        Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : d ∣ b <;> simp [h]

lemma class_split_aux_ramanujan_divisor_formula (q a : ℕ) (hq : 0 < q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        abelE ((a : ℝ) * (b : ℝ) / q) =
      ∑ d ∈ q.divisors,
        if d ∣ a then
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
        else 0 := by
  rw [class_split_aux_ramanujan_sum q a hq]
  let f : ℕ → ℂ := fun d =>
    if d ∣ a then (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) else 0
  calc
    (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0)) =
        ∑ d ∈ q.divisors, f (q / d) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hcomp : q / (q / d) = d :=
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq.ne'
      unfold f
      rw [hcomp]
      by_cases ha : q / d ∣ a <;> simp [ha]
      ring
    _ = ∑ d ∈ q.divisors, f d := Nat.sum_div_divisors q f
    _ = ∑ d ∈ q.divisors,
        if d ∣ a then
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
        else 0 := rfl

lemma class_split_aux_ramanujan (q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        abelE ((r : ℝ) * (a : ℝ) / q) = (ArithmeticFunction.moebius q : ℂ) := by
  have hqpos : 0 < q := by omega
  have hcomm : ∀ r : ℕ, abelE ((r : ℝ) * (a : ℝ) / q) = abelE ((a : ℝ) * (r : ℝ) / q) := by
    intro r
    unfold abelE
    congr 1
    push_cast
    ring
  simp_rw [hcomm]
  rw [class_split_aux_ramanujan_divisor_formula q a hqpos]
  have h_one : 1 ∈ q.divisors := by
    simp [Nat.mem_divisors, hqpos.ne']
  rw [Finset.sum_eq_single_of_mem 1 h_one]
  · simp
  · intro d hd hne
    by_cases hdh : d ∣ a
    · have hd_one : d = 1 :=
        Nat.eq_one_of_dvd_coprimes ha hdh (Nat.dvd_of_mem_divisors hd)
      exact (hne hd_one).elim
    · simp [hdh]

open Finset GBLinnikFourier GBLinnikMajorAnalyticCompactGauss

theorem principal_gauss (q a : ℕ) [NeZero q] (ha : a.Coprime q) :
    gauss (phase q a) (1 : DirichletCharacter ℂ q) = (ArithmeticFunction.moebius q : ℂ) := by
  classical
  rw [← class_split_aux_ramanujan q a (Nat.pos_of_ne_zero (NeZero.ne q)) ha]
  unfold gauss
  apply Finset.sum_nbij' (fun u : (ZMod q)ˣ => (u : ZMod q).val)
    (fun n : ℕ => if h : IsUnit (n : ZMod q) then h.unit else 1)
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      (ZMod.isUnit_iff_coprime _ _).mp (by simp)⟩
  · intro n _
    exact mem_univ _
  · intro u _
    have hu : IsUnit (((u : ZMod q).val : ℕ) : ZMod q) := by simp
    rw [dite_eq_left hu]
    apply Units.ext
    rw [hu.unit_spec, ZMod.natCast_zmod_val]
  · intro n hn
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp hn).2
    rw [dite_eq_left hu,hu.unit_spec,ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hn).1)]
  · intro u _
    rw [ZMod.inv_coe_unit, MulChar.one_apply_coe, mul_one]
    unfold phase wave abelE
    push_cast
    congr 1
    ring

end GBLinnikMajorAnalyticCompactRamanujan

#print axioms GBLinnikMajorAnalyticCompactRamanujan.principal_gauss
