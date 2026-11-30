import Mathlib
import Conjectures.Goldbach.MajorArcResidueSplit
import Conjectures.Goldbach.RamanujanSumBasics
import Conjectures.Goldbach.WeightArcSplit

/-!
# Local major arc model in residue classes

On a single rational arc around `a / q` the integrand
`fU n u t = (S n u t) ^ 2 * E (-(n : ℝ) * t)` of the circle method is rewritten in
terms of the residue class sums `Sres n q r u β` and the additive character `E`.
The reusable statements live in `Conjectures.Goldbach.MajorArcResidueModel_aux`.

* `integral_arc_shift_fU`, `integral_arc_shift`: the arc integral in the variable
  `t` equals the integral over `β = t - a / q` of the integrand read at `a / q + β`.
* `integrand_residue_expand`: at `a / q + β` the integrand is the class phase
  `E (-n a / q)` times a double sum over the residue classes `r`, `s` modulo `q`.
* `integral_arc_residue_model`: the two previous facts combined, which is the
  usual local model of a major arc.
* `phase_sum_range`, `phase_sum_coprime`, `phase_sum_ramanujan`: the phase sum over
  a full residue system is `q` when `q ∣ n * a` and `0` otherwise, and the phase
  sum over the reduced residue classes is the Ramanujan-type sum `cR q k`.
* `norm_Sres_class_le`, `norm_Sres_mul_le_class`, `norm_Sres_sq_le`, `norm_fU_le`:
  the class sums and the integrand are bounded by the ℓ¹ mass of the weights.

Caveat on the modulus `q = 1`. In `Finset.range 1` the reduced residue classes
modulo `1` consist of `0` alone, while `cR 1 k = 2`, because `cR` runs over
`Finset.Icc 0 1`. Hence `phase_sum_coprime` carries the hypothesis `2 ≤ q`, and
the unconditional form is `phase_sum_coprime_ite`. No coprimality of `k` with `q`
is needed for these two phase sums.

The three community modules define their own `E` and `S`. The constants are
definitionally equal, which `E_eq_weight`, `E_eq_ramanujan` and `S_eq_weight`
record. The statements below use the `E`, `S`, `Sres` of
`MajorArcResidueSplit_aux`, the `fU` of `WeightArcSplit_aux` and the `cR` of
`RamanujanSumBasics_aux`.
-/

open Conjectures.Goldbach.MajorArcResidueSplit_aux (E S Sres)
open Conjectures.Goldbach.WeightArcSplit_aux (fU)
open Conjectures.Goldbach.RamanujanSumBasics_aux (cR)

namespace Conjectures.Goldbach.MajorArcResidueModel_aux

/-- The character of `MajorArcResidueSplit_aux` and the one of
`WeightArcSplit_aux` are the same function. -/
theorem E_eq_weight (x : ℝ) : E x = Conjectures.Goldbach.WeightArcSplit_aux.E x := rfl

/-- The character of `MajorArcResidueSplit_aux` and the one of
`RamanujanSumBasics_aux` are the same function. -/
theorem E_eq_ramanujan (x : ℝ) :
    E x = Conjectures.Goldbach.RamanujanSumBasics_aux.E x := rfl

/-- The exponential sum of `MajorArcResidueSplit_aux` and the one of
`WeightArcSplit_aux` are the same function. -/
theorem S_eq_weight (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    S n u t = Conjectures.Goldbach.WeightArcSplit_aux.S n u t := rfl

/-- The character is a group homomorphism, so it inverts at the opposite point. -/
theorem E_neg (x : ℝ) : E (-x) = (E x)⁻¹ := by
  have h : E x * E (-x) = 1 := by
    have h2 := Conjectures.Goldbach.MajorArcResidueSplit_aux.E_add x (-x)
    rw [add_neg_cancel, Conjectures.Goldbach.MajorArcResidueSplit_aux.E_zero] at h2
    exact h2.symm
  exact (inv_eq_of_mul_eq_one_right h).symm

/-- Change of variables on one rational arc: the integral of `fU n u` over `[c, d]`
is the integral of the translated integrand over `[c - a / q, d - a / q]`. -/
theorem integral_arc_shift_fU (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (c d : ℝ) :
    intervalIntegral (fun t => fU n u t) c d MeasureTheory.volume =
      intervalIntegral (fun β => fU n u ((a : ℝ) / (q : ℝ) + β))
        (c - (a : ℝ) / (q : ℝ)) (d - (a : ℝ) / (q : ℝ)) MeasureTheory.volume := by
  have h : intervalIntegral (fun x => fU n u (x + (a : ℝ) / (q : ℝ)))
      (c - (a : ℝ) / (q : ℝ)) (d - (a : ℝ) / (q : ℝ)) MeasureTheory.volume =
      intervalIntegral (fun x => fU n u x) c d MeasureTheory.volume := by
    simpa only [sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (fU n u) ((a : ℝ) / (q : ℝ))
        (a := c - (a : ℝ) / (q : ℝ)) (b := d - (a : ℝ) / (q : ℝ)))
  rw [← h]
  apply intervalIntegral.integral_congr
  intro β _
  dsimp only
  rw [add_comm β ((a : ℝ) / (q : ℝ))]

/-- The same change of variables with the integrand spelled out. The hypotheses
`1 ≤ q`, `a ≤ q` and `c ≤ d` are the usual side conditions of a rational arc and
are not needed by the proof. -/
theorem integral_arc_shift (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (c d : ℝ)
    (_hq : 1 ≤ q) (_ha : a ≤ q) (_hcd : c ≤ d) :
    intervalIntegral (fun t => fU n u t) c d MeasureTheory.volume =
      intervalIntegral (fun β => (S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 *
        E (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
        (c - (a : ℝ) / (q : ℝ)) (d - (a : ℝ) / (q : ℝ)) MeasureTheory.volume := by
  rw [integral_arc_shift_fU n u q a c d]
  apply intervalIntegral.integral_congr
  intro β _
  rfl

/-- The integrand at `a / q + β` is the class phase `E (-n a / q)` times a double
sum over the residue classes modulo `q`. -/
theorem integrand_residue_expand (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (β : ℝ) (hq : 1 ≤ q) :
    (S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 * E (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
      E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
        ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
          E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
            (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)) := by
  have hS : S n u ((a : ℝ) / (q : ℝ) + β) =
      ∑ r ∈ Finset.range q, E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * Sres n q r u β :=
    Conjectures.Goldbach.MajorArcResidueSplit_aux.S_shift n u q a β hq
  have hE : E (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
      E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) * E (-(n : ℝ) * β) := by
    rw [← Conjectures.Goldbach.MajorArcResidueSplit_aux.E_add]
    exact congrArg E (by ring)
  rw [hS, hE, sq, Finset.sum_mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- The phase sum over a full residue system: it is `q` when `q ∣ n * a` and `0`
otherwise. -/
theorem phase_sum_range (q n a : ℕ) (hq : 1 ≤ q) :
    (∑ r ∈ Finset.range q, E ((r : ℝ) * (n : ℝ) * (a : ℝ) / (q : ℝ))) =
      if q ∣ n * a then (q : ℂ) else 0 := by
  have h := Conjectures.Goldbach.RamanujanSumBasics_aux.sum_E_range_mul q (n * a) hq
  rw [← h]
  apply Finset.sum_congr rfl
  intro r _
  have harg : (r : ℝ) * (n : ℝ) * (a : ℝ) / (q : ℝ) =
      (r : ℝ) * ((n * a : ℕ) : ℝ) / (q : ℝ) := by
    push_cast
    ring
  rw [harg]
  rfl

/-- The phase sum over the reduced residue classes is the Ramanujan-type sum.
The modulus has to be at least `2`, see `phase_sum_coprime_ite` for `q = 1`. -/
theorem phase_sum_coprime (q k : ℕ) (hq : 2 ≤ q) :
    (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      E ((r : ℝ) * (k : ℝ) / (q : ℝ))) = cR q k := by
  unfold cR
  rw [Conjectures.Goldbach.RamanujanSumBasics_aux.filter_coprime_Icc_eq_range q hq]
  rfl

/-- At the modulus `1` the reduced residue classes in `Finset.range 1` consist of
`0` alone, so the phase sum is `1`, while `cR 1 k = 2`. -/
theorem phase_sum_coprime_one (k : ℕ) :
    (∑ r ∈ (Finset.range 1).filter (fun r => Nat.Coprime r 1),
      E ((r : ℝ) * (k : ℝ) / ((1 : ℕ) : ℝ))) = 1 := by
  simp [Conjectures.Goldbach.MajorArcResidueSplit_aux.E_zero]

/-- The unconditional form of `phase_sum_coprime` for `1 ≤ q`. -/
theorem phase_sum_coprime_ite (q k : ℕ) (hq : 1 ≤ q) :
    (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      E ((r : ℝ) * (k : ℝ) / (q : ℝ))) = if q = 1 then 1 else cR q k := by
  split_ifs with hq1
  · subst hq1
    exact phase_sum_coprime_one k
  · exact phase_sum_coprime q k (by omega)

/-- The two phase sums of the local model. -/
theorem phase_sum_ramanujan (q n a k : ℕ) (hq : 1 ≤ q) :
    ((∑ r ∈ Finset.range q, E ((r : ℝ) * (n : ℝ) * (a : ℝ) / (q : ℝ))) =
        if q ∣ n * a then (q : ℂ) else 0) ∧
      (q ≠ 1 →
        (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          E ((r : ℝ) * (k : ℝ) / (q : ℝ))) = cR q k) :=
  ⟨phase_sum_range q n a hq, fun hq1 => phase_sum_coprime q k (by omega)⟩

/-- The ℓ¹ mass of the weights carried by one residue class is at most the total
ℓ¹ mass. -/
theorem classMass_le (n q r : ℕ) (u : ℕ → ℝ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = r), |u k|) ≤
      ∑ k ∈ Finset.range (n + 1), |u k| :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun k _ _ => abs_nonneg (u k))

/-- A class sum is bounded by the ℓ¹ mass of the weights on that class. -/
theorem norm_Sres_class_le (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖Sres n q r u β‖ ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = r), |u k| :=
  Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_Sres_le n q r u β

/-- The product of two class sums is bounded by the product of the two class
masses. -/
theorem norm_Sres_mul_le_class (n q r s : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖Sres n q r u β * Sres n q s u β‖ ≤
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = r), |u k|) *
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = s), |u k|) := by
  have h1 := norm_Sres_class_le n q r u β
  have h2 := norm_Sres_class_le n q s u β
  have hn : 0 ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = r), |u k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg (u k))
  rw [norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) hn

/-- The product of two class sums is bounded by the square of the total ℓ¹ mass
of the weights. -/
theorem norm_Sres_sq_le (n q r s : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖Sres n q r u β * Sres n q s u β‖ ≤ (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
  have h := norm_Sres_mul_le_class n q r s u β
  have h1 := classMass_le n q r u
  have h2 := classMass_le n q s u
  have hn : 0 ≤ ∑ k ∈ Finset.range (n + 1), |u k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg (u k))
  have hn2 : 0 ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = s), |u k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg (u k))
  calc ‖Sres n q r u β * Sres n q s u β‖ ≤
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = r), |u k|) *
          (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = s), |u k|) := h
    _ ≤ (∑ k ∈ Finset.range (n + 1), |u k|) * (∑ k ∈ Finset.range (n + 1), |u k|) :=
        mul_le_mul h1 h2 hn2 hn
    _ = (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by ring

/-- The integrand itself is bounded by the square of the total ℓ¹ mass. -/
theorem norm_fU_le (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    ‖fU n u t‖ ≤ (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
  have hS : ‖S n u t‖ ≤ ∑ k ∈ Finset.range (n + 1), |u k| :=
    Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_S_le n u t
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), |u k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg (u k))
  have h1 : ‖fU n u t‖ = ‖S n u t‖ ^ 2 := by
    unfold fU
    rw [norm_mul, norm_pow, ← S_eq_weight, ← E_eq_weight,
      Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_E, mul_one]
  rw [h1]
  nlinarith [norm_nonneg (S n u t)]

/-- The local model of a rational arc: the arc integral is the class phase
`E (-n a / q)` times the integral over `β` of the double sum over residue
classes. -/
theorem integral_arc_residue_model (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (c d : ℝ) (hq : 1 ≤ q) :
    intervalIntegral (fun t => fU n u t) c d MeasureTheory.volume =
      E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
        intervalIntegral
          (fun β => ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
            E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
              (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
          (c - (a : ℝ) / (q : ℝ)) (d - (a : ℝ) / (q : ℝ)) MeasureTheory.volume := by
  rw [integral_arc_shift_fU n u q a c d]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro β _
  exact integrand_residue_expand n u q a β hq

end Conjectures.Goldbach.MajorArcResidueModel_aux

/-- Bundle of the local major arc model: the change of variables on a rational
arc, the residue expansion of the integrand, the two phase sums and the bounds
for the class sums. -/
theorem Conjectures.Goldbach.MajorArcResidueModel :
    (∀ (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (c d : ℝ), 1 ≤ q → a ≤ q → c ≤ d →
      intervalIntegral (fun t => fU n u t) c d MeasureTheory.volume =
        intervalIntegral (fun β => (S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 *
          E (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (c - (a : ℝ) / (q : ℝ)) (d - (a : ℝ) / (q : ℝ)) MeasureTheory.volume) ∧
    (∀ (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (β : ℝ), 1 ≤ q →
      (S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 * E (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
        E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
          ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
            E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
              (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) ∧
    (∀ (q n a : ℕ), 1 ≤ q →
      (∑ r ∈ Finset.range q, E ((r : ℝ) * (n : ℝ) * (a : ℝ) / (q : ℝ))) =
        if q ∣ n * a then (q : ℂ) else 0) ∧
    (∀ (q k : ℕ), 1 ≤ q → q ≠ 1 →
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        E ((r : ℝ) * (k : ℝ) / (q : ℝ))) = cR q k) ∧
    (∀ (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ),
      ‖Sres n q r u β‖ ≤
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = r), |u k|) ∧
    (∀ (n q r s : ℕ) (u : ℕ → ℝ) (β : ℝ),
      ‖Sres n q r u β * Sres n q s u β‖ ≤ (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) := by
  refine ⟨fun n u q a c d hq ha hcd =>
      Conjectures.Goldbach.MajorArcResidueModel_aux.integral_arc_shift n u q a c d hq ha hcd,
    fun n u q a β hq =>
      Conjectures.Goldbach.MajorArcResidueModel_aux.integrand_residue_expand n u q a β hq,
    fun q n a hq => Conjectures.Goldbach.MajorArcResidueModel_aux.phase_sum_range q n a hq,
    fun q k hq hq1 =>
      Conjectures.Goldbach.MajorArcResidueModel_aux.phase_sum_coprime q k (by omega),
    fun n q r u β => Conjectures.Goldbach.MajorArcResidueModel_aux.norm_Sres_class_le n q r u β,
    fun n q r s u β =>
      Conjectures.Goldbach.MajorArcResidueModel_aux.norm_Sres_sq_le n q r s u β⟩
