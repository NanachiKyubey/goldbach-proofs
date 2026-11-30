import GBLinnikMinorGaussNorm
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Basic

open Finset DirichletCharacter
open scoped BigOperators
noncomputable section

namespace GBLinnikMinorInducedPointwise
open GBLinnikMajorAnalyticCompactGauss (gauss)

/-- The largest divisor of q coprime to n contains every conductor on which
the primitive character can be nonzero at n. -/
theorem exists_good_level (q n : ℕ) [NeZero q] :
    ∃ e : ℕ, e ∣ q ∧ n.Coprime e ∧ ∀ d : ℕ, d ∣ q → n.Coprime d → d ∣ e := by
  classical
  let f := q.factorization.filter (fun p => ¬p ∣ n)
  have hf : f ≤ q.factorization := by
    intro p
    rw [Finsupp.filter_apply]
    split_ifs <;> simp
  let e := f.prod (fun p k => p^k)
  have ed : e ∣ q := Nat.prod_pow_dvd_of_le_factorization hf
  have e0 : e ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) ed
  have ef : e.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization hf
  refine ⟨e,ed,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpn hpe
    have hn := (hp.factorization_pos_of_dvd e0 hpe).ne'
    rw [ef] at hn
    simp [f,hpn] at hn
  · intro d hd hnd
    have d0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) hd
    apply (Nat.factorization_le_iff_dvd d0 e0).mp
    rw [ef]
    intro p
    by_cases hpn : p∣n
    · have hyp : d.factorization p = 0 := by
        by_contra hc
        have hp := Nat.prime_of_mem_primeFactors (show p ∈ d.primeFactors by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hc)
        have hpd := Nat.dvd_of_factorization_pos hc
        exact (hp.coprime_iff_not_dvd.mp (hnd.of_dvd_left hpn)) hpd
      simp [hyp]
    · simpa [f, hpn] using (Nat.factorization_le_iff_dvd d0 (NeZero.ne q)).mpr hd p

theorem uniform_fiber_card {q e : ℕ} [NeZero q] [NeZero e] (h : e ∣ q)
    (v : (ZMod e)ˣ) :
    (univ.filter (fun u : (ZMod q)ˣ => ZMod.unitsMap h u = v)).card * e.totient =
      q.totient := by
  classical
  let f := ZMod.unitsMap h
  have hf := ZMod.unitsMap_surjective h
  have E (b : (ZMod e)ˣ) : (univ.filter (fun u : (ZMod q)ˣ => f u = b)).card =
      (univ.filter (fun u : (ZMod q)ˣ => f u = v)).card :=
    MonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf v)
  have H := Finset.sum_card_fiberwise_eq_card_filter
    (s := (univ : Finset (ZMod q)ˣ)) (t := (univ : Finset (ZMod e)ˣ)) (g := f)
  simp only [E, mem_univ, filter_true, sum_const, card_univ, nsmul_eq_mul,
    ZMod.card_units_eq_totient] at H
  exact (mul_comm ..).trans H

private theorem inv_lift_at_unit {q e : ℕ} [NeZero q] (h : e∣q)
    (χ : DirichletCharacter ℂ e) (u : (ZMod q)ˣ) :
    (changeLevel h χ) ((u : ZMod q)⁻¹) = χ ((ZMod.unitsMap h u : ZMod e)⁻¹) := by
  rw [ZMod.inv_coe_unit, changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val, map_inv, ← ZMod.inv_coe_unit]

private theorem induced_at_good_level {q e n : ℕ} [NeZero q] (h : e∣q)
    (hc : n.Coprime e) (χ : DirichletCharacter ℂ e) :
    (changeLevel h χ).primitiveCharacter (n : ZMod (changeLevel h χ).conductor) = χ (n : ZMod e) := by
  have E := DirichletCharacter.primitiveCharacter_changeLevel_apply h χ (n:ℤ)
  have H := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ
    (show IsCoprime (n:ℤ) (e:ℤ) from hc.cast)
  push_cast at E H
  exact E.trans H

theorem numerator_fiber {q e n : ℕ} [NeZero q] [NeZero e]
    (h : e∣q) (hc : n.Coprime e)
    (hmax : ∀ d : ℕ, d∣q → n.Coprime d → d∣e)
    (P : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, gauss P χ * χ.primitiveCharacter (n : ZMod χ.conductor)) =
      (e.totient:ℂ) * ∑ u ∈ (univ.filter (fun u : (ZMod q)ˣ =>
        ZMod.unitsMap h u = (ZMod.isUnit_iff_coprime n e |>.mpr hc).unit)), P (u:ZMod q) := by
  classical
  let lift : DirichletCharacter ℂ e ↪ DirichletCharacter ℂ q :=
    ⟨changeLevel h, changeLevel_injective h⟩
  let row (χ : DirichletCharacter ℂ q) :=
    gauss P χ * χ.primitiveCharacter (n : ZMod χ.conductor)
  let v := (ZMod.isUnit_iff_coprime n e |>.mpr hc).unit
  have hv : (v : ZMod e) = (n : ZMod e) := (ZMod.isUnit_iff_coprime n e |>.mpr hc).unit_spec
  have E : (univ.map lift : Finset (DirichletCharacter ℂ q)) =
      univ.filter (fun χ => χ.conductor ∣ e) := by
    ext χ
    simp only [mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨χ0,rfl⟩
      rw [show lift χ0 = changeLevel h χ0 by rfl,conductor_changeLevel]
      exact χ0.conductor_dvd_level
    · intro hχ
      refine ⟨changeLevel hχ χ.primitiveCharacter,?_⟩
      change changeLevel h (changeLevel hχ χ.primitiveCharacter) = χ
      rw [← changeLevel_trans,changeLevel_primitiveCharacter]
  have hzero (χ : DirichletCharacter ℂ q) (hn : ¬χ.conductor∣e) : row χ = 0 := by
    have hc' : ¬ n.Coprime χ.conductor := fun c => hn (hmax _ χ.conductor_dvd_level c)
    have hu : ¬ IsUnit (n:ZMod χ.conductor) := mt (ZMod.isUnit_iff_coprime ..).mp hc'
    simpa only [row, MulChar.map_nonunit _ hu,mul_zero]
  have hsum :
      (∑ χ : DirichletCharacter ℂ q, row χ) =
        ∑ χ : DirichletCharacter ℂ e, gauss P (changeLevel h χ) * χ (n : ZMod e) := by
    calc
      _ = ∑ χ ∈ univ.map lift, row χ := by
        symm
        rw [E]
        apply Finset.sum_subset (filter_subset _ _)
        intro χ _ hx
        exact hzero χ (fun K => hx (mem_filter.mpr ⟨mem_univ _,K⟩))
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro χ _
        change gauss P (changeLevel h χ) *
          (changeLevel h χ).primitiveCharacter (n : ZMod (changeLevel h χ).conductor) = _
        rw [induced_at_good_level h hc]
  change (∑ χ, row χ) = _
  rw [hsum]
  unfold gauss
  simp_rw [inv_lift_at_unit h, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have orth (u : (ZMod q)ˣ) :
      (∑ χ : DirichletCharacter ℂ e, χ ((ZMod.unitsMap h u : ZMod e)⁻¹) * χ (n:ZMod e)) =
        if ZMod.unitsMap h u = v then (e.totient:ℂ) else 0 := by
    rw [sum_char_inv_mul_char_eq ℂ (ZMod.unitsMap h u).isUnit, ← hv]
    simp only [Units.val_inj]
  simp_rw [← Finset.mul_sum,orth]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> simp [mul_comm]

theorem primitive_unit_average_bound {q : ℕ} [NeZero q] (n : ℕ) (P : ZMod q → ℂ)
    (hP : ∀ x, ‖P x‖ ≤ 1) :
    ‖(∑ χ : DirichletCharacter ℂ q, gauss P χ * χ.primitiveCharacter (n : ZMod χ.conductor)) /
      (q.totient:ℂ)‖ ≤ 1 := by
  classical
  obtain ⟨e,ed,hc,hmax⟩ := exists_good_level q n
  let _ : NeZero e := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) ed⟩
  let v := (ZMod.isUnit_iff_coprime n e |>.mpr hc).unit
  let fiber := univ.filter (fun u : (ZMod q)ˣ => ZMod.unitsMap ed u = v)
  have fcard : fiber.card * e.totient = q.totient := uniform_fiber_card ed v
  rw [numerator_fiber ed hc hmax, norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  have hqpos : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply (div_le_one hqpos).mpr
  change (e.totient:ℝ) * ‖∑ u ∈ fiber, P (u:ZMod q)‖ ≤ (q.totient:ℝ)
  have hC : ‖∑ u ∈ fiber, P (u:ZMod q)‖ ≤ (fiber.card:ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ u ∈ fiber, (1:ℝ) := Finset.sum_le_sum (fun u _ => hP u)
      _ = _ := by simp
  calc
    _ ≤ (e.totient:ℝ)*(fiber.card:ℝ) := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    _ = _ := by rw [mul_comm,← Nat.cast_mul,fcard]

#print axioms primitive_unit_average_bound

end GBLinnikMinorInducedPointwise
