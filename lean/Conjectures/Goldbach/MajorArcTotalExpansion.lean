import Mathlib
import Conjectures.Goldbach.MajorArcLocalModel
import Conjectures.Goldbach.MajorArcResidueModel

/-!
# Total major arc expansion in residue classes

This module composes the arc decomposition of `Conjectures.Goldbach.MajorArcLocalModel`
with the per-arc residue model of `Conjectures.Goldbach.MajorArcResidueModel`. The
major-arc integral `majorU n u` is written as an explicit finite sum, over the
denominators `q` up to `Q n` and the reduced numerators `a` of `redRange q`, of
integrals of the residue-class expansion of the integrand in the local variable
`β = t - a / q`.

The reusable statements live in `Conjectures.Goldbach.MajorArcTotalExpansion_aux`:

* `resIntegrand`, `classMass`: the residue-class expansion of the integrand on the arc
  around `a / q` and the ℓ¹ mass of the weight on one residue class modulo `q`.
* `arc_residue_model`, `sum_residue_eq_sum_fU`: the residue model on one arc and its
  term by term version over all arcs.
* `majorU_eq_residue_sum`: the whole major-arc integral as the finite sum of the residue
  expansions over the clipped arcs.
* `sum_unclipped_residue_eq`, `sum_unclipped_residue_eq_centered`,
  `norm_sum_unclipped_residue_sub_majorU_le`: the unclipped model, which is the same sum
  over the symmetric intervals of half width `Q n / (q * n)`, equals `majorU n u` plus
  the two boundary pieces and differs from `majorU n u` by at most
  `2 * Q n / n` times the squared ℓ¹ mass of the weight.
* `norm_resIntegrand_le`, `norm_residue_arc_le`, `norm_arc_residue_le_width`,
  `norm_arc_residue_le_clipped`, `norm_majorU_le_class`, `norm_majorU_le_clipped_class`,
  `norm_majorU_le`, `norm_majorU_le_clipped`, `norm_majorU_le_arc_count`: the norm
  bounds, with the unclipped lengths `2 * Q n / (q * n)` or with the exact lengths of
  the clipped arcs.

Caveats. The clipped half widths `arcLo1 n q a - a / q` and `arcHi1 n q a - a / q` are
not symmetric in general, and only the arcs around `0` and `1` with denominator `1` are
clipped at all. The per-class bound `norm_majorU_le_class` keeps the masses of the
residue classes separate, but summed over all classes it is the same number as
`norm_majorU_le`, because the classes partition `Finset.range (n + 1)`, see
`classMass_double_sum`.
-/

open MeasureTheory
open Conjectures.Goldbach.MajorArcResidueSplit_aux (E Sres)
open Conjectures.Goldbach.WeightArcSplit_aux (Q fU majorU)
open Conjectures.Goldbach.MajorArcLocalModel_aux (arcLo arcHi arcLo1 arcHi1 redRange)

namespace Conjectures.Goldbach.MajorArcTotalExpansion_aux

/-- The residue-class expansion of the integrand on the arc around `a / q`, read in the
local variable `β = t - a / q`. -/
noncomputable def resIntegrand (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (β : ℝ) : ℂ :=
  E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
    ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
      E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
        (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))

/-- The ℓ¹ mass of the weight on the residue class `r` modulo `q`. -/
noncomputable def classMass (n q r : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = r), |u k|

theorem classMass_nonneg (n q r : ℕ) (u : ℕ → ℝ) : 0 ≤ classMass n q r u :=
  Finset.sum_nonneg fun k _ => abs_nonneg (u k)

theorem classMass_double_sum_nonneg (n q : ℕ) (u : ℕ → ℝ) :
    0 ≤ ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
      classMass n q r u * classMass n q s u :=
  Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
    mul_nonneg (classMass_nonneg n q r u) (classMass_nonneg n q s u)

/-- One rational arc in the residue model: the integral of the integrand over `[c, d]`
is the integral of `resIntegrand` over `[c - a / q, d - a / q]`. -/
theorem arc_residue_model (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (c d : ℝ) (hq : 1 ≤ q) :
    intervalIntegral (fU n u) c d volume =
      intervalIntegral (resIntegrand n u q a) (c - (a : ℝ) / (q : ℝ))
        (d - (a : ℝ) / (q : ℝ)) volume := by
  have h := Conjectures.Goldbach.MajorArcResidueModel_aux.integral_arc_residue_model
    n u q a c d hq
  rw [← intervalIntegral.integral_const_mul] at h
  exact h

/-- The term by term version of `arc_residue_model` over all arcs, for any choice of the
endpoints. -/
theorem sum_residue_eq_sum_fU (n : ℕ) (u : ℕ → ℝ) (lo hi : ℕ → ℕ → ℕ → ℝ) :
    (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (resIntegrand n u q a) (lo n q a - (a : ℝ) / (q : ℝ))
          (hi n q a - (a : ℝ) / (q : ℝ)) volume) =
      ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (fU n u) (lo n q a) (hi n q a) volume := by
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a _ => ?_
  exact (arc_residue_model n u q a (lo n q a) (hi n q a) (Finset.mem_Icc.mp hq).1).symm

/-- The major-arc integral as the finite sum of the residue models over the clipped
arcs. -/
theorem majorU_eq_residue_sum_res (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) :
    majorU n u = ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      intervalIntegral (resIntegrand n u q a) (arcLo1 n q a - (a : ℝ) / (q : ℝ))
        (arcHi1 n q a - (a : ℝ) / (q : ℝ)) volume := by
  rw [sum_residue_eq_sum_fU n u arcLo1 arcHi1]
  exact Conjectures.Goldbach.MajorArcLocalModel_aux.majorU_eq_sum n u hn

/-- The major-arc integral as the finite sum of the residue models over the clipped
arcs, with the integrand spelled out. -/
theorem majorU_eq_residue_sum (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) :
    majorU n u = ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      intervalIntegral
        (fun β => E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
          ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
            E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
              (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
        (arcLo1 n q a - (a : ℝ) / (q : ℝ)) (arcHi1 n q a - (a : ℝ) / (q : ℝ)) volume :=
  majorU_eq_residue_sum_res n u hn

/-- The unclipped model equals the major-arc integral plus the two boundary pieces. -/
theorem sum_unclipped_residue_eq_res (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n)
    (hn : 2 * (Q n) ^ 2 < n) :
    (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (resIntegrand n u q a) (arcLo n q a - (a : ℝ) / (q : ℝ))
          (arcHi n q a - (a : ℝ) / (q : ℝ)) volume) =
      majorU n u + intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume +
        intervalIntegral (fU n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) volume := by
  rw [sum_residue_eq_sum_fU n u arcLo arcHi]
  exact Conjectures.Goldbach.MajorArcLocalModel_aux.sum_unclipped_eq n u hn1 hn

/-- The unclipped model with the integrand spelled out. -/
theorem sum_unclipped_residue_eq (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n)
    (hn : 2 * (Q n) ^ 2 < n) :
    (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral
          (fun β => E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
            ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
              E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
                (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
          (arcLo n q a - (a : ℝ) / (q : ℝ)) (arcHi n q a - (a : ℝ) / (q : ℝ)) volume) =
      majorU n u + intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume +
        intervalIntegral (fU n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) volume :=
  sum_unclipped_residue_eq_res n u hn1 hn

/-- The unclipped model differs from the major-arc integral by at most the width of the
two boundary arcs times the squared ℓ¹ mass of the weight. -/
theorem norm_sum_unclipped_residue_sub_majorU_le (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n)
    (hn : 2 * (Q n) ^ 2 < n) :
    ‖(∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (resIntegrand n u q a) (arcLo n q a - (a : ℝ) / (q : ℝ))
          (arcHi n q a - (a : ℝ) / (q : ℝ)) volume) - majorU n u‖ ≤
      2 * (Q n : ℝ) / (n : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
  rw [sum_residue_eq_sum_fU n u arcLo arcHi]
  exact Conjectures.Goldbach.MajorArcLocalModel_aux.norm_sum_unclipped_sub_majorU_le n u hn1 hn

theorem arcLo_sub (n q a : ℕ) :
    arcLo n q a - (a : ℝ) / (q : ℝ) = -(Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
  unfold arcLo
  ring

theorem arcHi_sub (n q a : ℕ) :
    arcHi n q a - (a : ℝ) / (q : ℝ) = (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
  unfold arcHi
  ring

/-- The unclipped model is the same sum over the symmetric intervals of half width
`Q n / (q * n)`. -/
theorem sum_unclipped_residue_eq_centered (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n)
    (hn : 2 * (Q n) ^ 2 < n) :
    (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (resIntegrand n u q a) (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume) =
      majorU n u + intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume +
        intervalIntegral (fU n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) volume := by
  have h : (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (resIntegrand n u q a) (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume) =
      (∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral (resIntegrand n u q a) (arcLo n q a - (a : ℝ) / (q : ℝ))
          (arcHi n q a - (a : ℝ) / (q : ℝ)) volume) := by
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
    rw [arcLo_sub, arcHi_sub]
  rw [h]
  exact sum_unclipped_residue_eq_res n u hn1 hn

theorem arcLo_le_arcLo1 (n q a : ℕ) : arcLo n q a ≤ arcLo1 n q a :=
  le_max_right 0 _

theorem arcHi1_le_arcHi (n q a : ℕ) : arcHi1 n q a ≤ arcHi n q a :=
  min_le_right 1 _

theorem arcHi_sub_arcLo (n q a : ℕ) :
    arcHi n q a - arcLo n q a = 2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
  unfold arcHi arcLo
  ring

/-- The clipped arc is at most as long as the unclipped one. -/
theorem arcHi1_sub_arcLo1_le (n q a : ℕ) :
    arcHi1 n q a - arcLo1 n q a ≤ 2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
  have h1 := arcLo_le_arcLo1 n q a
  have h2 := arcHi1_le_arcHi n q a
  rw [← arcHi_sub_arcLo n q a]
  linarith

/-- The residue expansion is bounded by the products of the class masses. -/
theorem norm_resIntegrand_le (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖resIntegrand n u q a β‖ ≤
      ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q, classMass n q r u * classMass n q s u := by
  unfold resIntegrand
  rw [norm_mul, Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_E, one_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
  simp only [norm_mul, Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_E, mul_one, one_mul]
  have h1 := Conjectures.Goldbach.MajorArcResidueModel_aux.norm_Sres_class_le n q r u β
  have h2 := Conjectures.Goldbach.MajorArcResidueModel_aux.norm_Sres_class_le n q s u β
  exact mul_le_mul h1 h2 (norm_nonneg _) (classMass_nonneg n q r u)

/-- Any interval integral of the residue expansion is bounded by the length times the
double sum of the products of the class masses. -/
theorem norm_residue_arc_le (n q a : ℕ) (u : ℕ → ℝ) (c d : ℝ) (hcd : c ≤ d) :
    ‖intervalIntegral (resIntegrand n u q a) c d volume‖ ≤
      (d - c) * ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
        classMass n q r u * classMass n q s u := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
      classMass n q r u * classMass n q s u) ?_).trans_eq ?_
  · intro x _
    exact norm_resIntegrand_le n q a u x
  · rw [abs_of_nonneg (sub_nonneg.mpr hcd), mul_comm]

/-- The clipped arc integral in the residue model, bounded by the length of the
unclipped arc times the double sum of the products of the class masses. -/
theorem norm_arc_residue_le_width (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (hq1 : 1 ≤ q) (haq : a ≤ q)
    (hnpos : 0 < n) :
    ‖intervalIntegral (resIntegrand n u q a) (arcLo1 n q a - (a : ℝ) / (q : ℝ))
        (arcHi1 n q a - (a : ℝ) / (q : ℝ)) volume‖ ≤
      (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) *
        ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
          classMass n q r u * classMass n q s u := by
  have hcd : arcLo1 n q a - (a : ℝ) / (q : ℝ) ≤ arcHi1 n q a - (a : ℝ) / (q : ℝ) := by
    linarith [Conjectures.Goldbach.MajorArcLocalModel_aux.arcLo1_le_arcHi1 n q a hq1 haq hnpos]
  have h := norm_residue_arc_le n q a u _ _ hcd
  have hlen : (arcHi1 n q a - (a : ℝ) / (q : ℝ)) - (arcLo1 n q a - (a : ℝ) / (q : ℝ)) =
      arcHi1 n q a - arcLo1 n q a := by ring
  rw [hlen] at h
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_right (arcHi1_sub_arcLo1_le n q a) (classMass_double_sum_nonneg n q u)

/-- The clipped arc integral in the residue model, bounded by the length of the clipped
arc times the double sum of the products of the class masses. -/
theorem norm_arc_residue_le_clipped (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (hq1 : 1 ≤ q)
    (haq : a ≤ q) (hnpos : 0 < n) :
    ‖intervalIntegral (resIntegrand n u q a) (arcLo1 n q a - (a : ℝ) / (q : ℝ))
        (arcHi1 n q a - (a : ℝ) / (q : ℝ)) volume‖ ≤
      (arcHi1 n q a - arcLo1 n q a) *
        ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
          classMass n q r u * classMass n q s u := by
  have hcd : arcLo1 n q a - (a : ℝ) / (q : ℝ) ≤ arcHi1 n q a - (a : ℝ) / (q : ℝ) := by
    linarith [Conjectures.Goldbach.MajorArcLocalModel_aux.arcLo1_le_arcHi1 n q a hq1 haq hnpos]
  have h := norm_residue_arc_le n q a u _ _ hcd
  have hlen : (arcHi1 n q a - (a : ℝ) / (q : ℝ)) - (arcLo1 n q a - (a : ℝ) / (q : ℝ)) =
      arcHi1 n q a - arcLo1 n q a := by ring
  rw [hlen] at h
  exact h

/-- The norm of the whole major-arc integral with the exact lengths of the clipped arcs
and the per-class masses. -/
theorem norm_majorU_le_clipped_class (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) :
    ‖majorU n u‖ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      (arcHi1 n q a - arcLo1 n q a) *
        ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
          classMass n q r u * classMass n q s u := by
  have hnpos : 0 < n := by omega
  rw [majorU_eq_residue_sum_res n u hn]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun q _ => norm_sum_le _ _) ?_
  exact Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha =>
    norm_arc_residue_le_clipped n u q a (Finset.mem_Icc.mp hq).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2 hnpos

/-- The norm of the whole major-arc integral, with the per-class masses kept separate. -/
theorem norm_majorU_le_class (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) :
    ‖majorU n u‖ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) *
        ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
          classMass n q r u * classMass n q s u := by
  have hnpos : 0 < n := by omega
  rw [majorU_eq_residue_sum_res n u hn]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun q _ => norm_sum_le _ _) ?_
  exact Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha =>
    norm_arc_residue_le_width n u q a (Finset.mem_Icc.mp hq).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2 hnpos

/-- The residue classes partition `Finset.range (n + 1)`, so the class masses add up to
the ℓ¹ mass of the weight. -/
theorem sum_classMass (n q : ℕ) (u : ℕ → ℝ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range q, classMass n q r u = ∑ k ∈ Finset.range (n + 1), |u k| := by
  unfold classMass
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.mod k q) (t := Finset.range q)]
  intro k _
  exact Finset.mem_range.mpr (Nat.mod_lt k hq)

/-- The double sum of the products of the class masses is the squared ℓ¹ mass. -/
theorem classMass_double_sum (n q : ℕ) (u : ℕ → ℝ) (hq : 1 ≤ q) :
    (∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q, classMass n q r u * classMass n q s u) =
      (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
  rw [← Finset.sum_mul_sum, sum_classMass n q u hq]
  ring

/-- The norm of the whole major-arc integral in terms of the ℓ¹ mass of the weight. -/
theorem norm_majorU_le (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) :
    ‖majorU n u‖ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
  refine (norm_majorU_le_class n u hn).trans ?_
  refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a _ => ?_
  rw [classMass_double_sum n q u (Finset.mem_Icc.mp hq).1]

/-- The same bound with the exact lengths of the clipped arcs, which is at most the
bound of `norm_majorU_le` by `arcHi1_sub_arcLo1_le`. -/
theorem norm_majorU_le_clipped (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) :
    ‖majorU n u‖ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      (arcHi1 n q a - arcLo1 n q a) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
  refine (norm_majorU_le_clipped_class n u hn).trans ?_
  refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a _ => ?_
  rw [classMass_double_sum n q u (Finset.mem_Icc.mp hq).1]

/-- The coarse bound obtained by counting the arcs. -/
theorem norm_majorU_le_arc_count (n : ℕ) (u : ℕ → ℝ) (hn : 2 * (Q n) ^ 2 < n) :
    ‖majorU n u‖ ≤ 4 * (Q n : ℝ) ^ 2 / (n : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
  have hnpos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  refine le_trans (norm_majorU_le n u hn) ?_
  set L : ℝ := ∑ k ∈ Finset.range (n + 1), |u k|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun k _ => abs_nonneg (u k))
  calc ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * L ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 (Q n), ((q : ℝ) + 1) *
          ((2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * L ^ 2) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hcard : ((redRange q).card : ℝ) ≤ (q : ℝ) + 1 := by
          have hsub : redRange q ⊆ Finset.Icc 0 q := Finset.filter_subset _ _
          calc ((redRange q).card : ℝ) ≤ ((Finset.Icc 0 q).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
            _ = (q : ℝ) + 1 := by simp
        have hnonneg : 0 ≤ (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * L ^ 2 := by positivity
        calc ∑ _a ∈ redRange q, (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * L ^ 2
            = ((redRange q).card : ℝ) * ((2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * L ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((q : ℝ) + 1) * ((2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * L ^ 2) :=
              mul_le_mul_of_nonneg_right hcard hnonneg
    _ ≤ ∑ q ∈ Finset.Icc 1 (Q n), (4 * (Q n : ℝ) / (n : ℝ)) * L ^ 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq'
        have h1 : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by linarith
        have hnonneg : 0 ≤ (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * L ^ 2 := by positivity
        have heq : (2 * (q : ℝ)) * (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) =
            4 * (Q n : ℝ) / (n : ℝ) := by
          field_simp [hq0, hn0]
          ring
        calc ((q : ℝ) + 1) * ((2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * L ^ 2)
            ≤ (2 * (q : ℝ)) * ((2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * L ^ 2) :=
              mul_le_mul_of_nonneg_right h1 hnonneg
          _ = ((2 * (q : ℝ)) * (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))) * L ^ 2 := by ring
          _ = (4 * (Q n : ℝ) / (n : ℝ)) * L ^ 2 := by rw [heq]
    _ = ((Finset.Icc 1 (Q n)).card : ℝ) * ((4 * (Q n : ℝ) / (n : ℝ)) * L ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Q n : ℕ) : ℝ) * ((4 * (Q n : ℝ) / (n : ℝ)) * L ^ 2) := by
        have hcardQ : (Finset.Icc 1 (Q n)).card ≤ Q n := by
          rw [Nat.card_Icc]
          omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardQ) (by positivity)
    _ = 4 * (Q n : ℝ) ^ 2 / (n : ℝ) * L ^ 2 := by ring

/-- The facts collected for the statement of the module. -/
theorem main (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    (majorU n u = ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      intervalIntegral
        (fun β => E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
          ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
            E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
              (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
        (arcLo1 n q a - (a : ℝ) / (q : ℝ)) (arcHi1 n q a - (a : ℝ) / (q : ℝ)) volume) ∧
    ((∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral
          (fun β => E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
            ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
              E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
                (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
          (arcLo n q a - (a : ℝ) / (q : ℝ)) (arcHi n q a - (a : ℝ) / (q : ℝ)) volume) =
      majorU n u + intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume +
        intervalIntegral (fU n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) volume) ∧
    (‖(∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral
          (fun β => E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
            ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
              E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
                (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
          (arcLo n q a - (a : ℝ) / (q : ℝ)) (arcHi n q a - (a : ℝ) / (q : ℝ)) volume) -
        majorU n u‖ ≤
      2 * (Q n : ℝ) / (n : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) ∧
    (‖majorU n u‖ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) ∧
    (‖majorU n u‖ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
      (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) *
        ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
          classMass n q r u * classMass n q s u) ∧
    (‖majorU n u‖ ≤
      4 * (Q n : ℝ) ^ 2 / (n : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) :=
  ⟨majorU_eq_residue_sum n u hn, sum_unclipped_residue_eq n u hn1 hn,
   norm_sum_unclipped_residue_sub_majorU_le n u hn1 hn, norm_majorU_le n u hn,
   norm_majorU_le_class n u hn, norm_majorU_le_arc_count n u hn⟩

end Conjectures.Goldbach.MajorArcTotalExpansion_aux

open Conjectures.Goldbach.MajorArcTotalExpansion_aux

/-- The total major arc expansion: the major-arc integral as a finite sum of residue
models, the unclipped version with its two boundary pieces, and the norm bounds. -/
theorem Conjectures.Goldbach.MajorArcTotalExpansion :
    ∀ (n : ℕ) (u : ℕ → ℝ), 1 ≤ n → 2 * ((Nat.log 2 (n + 2)) ^ 2) ^ 2 < n →
      (majorU n u = ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        intervalIntegral
          (fun β => E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
            ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
              E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
                (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
          (arcLo1 n q a - (a : ℝ) / (q : ℝ)) (arcHi1 n q a - (a : ℝ) / (q : ℝ)) volume) ∧
      ((∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
          intervalIntegral
            (fun β => E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
              ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
                E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
                  (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
            (arcLo n q a - (a : ℝ) / (q : ℝ)) (arcHi n q a - (a : ℝ) / (q : ℝ)) volume) =
        majorU n u + intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume +
          intervalIntegral (fU n u) 1 (1 + (Q n : ℝ) / (n : ℝ)) volume) ∧
      (‖(∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
          intervalIntegral
            (fun β => E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
              ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
                E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
                  (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
            (arcLo n q a - (a : ℝ) / (q : ℝ)) (arcHi n q a - (a : ℝ) / (q : ℝ)) volume) -
          majorU n u‖ ≤
        2 * (Q n : ℝ) / (n : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) ∧
      (‖majorU n u‖ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) ∧
      (‖majorU n u‖ ≤ ∑ q ∈ Finset.Icc 1 (Q n), ∑ a ∈ redRange q,
        (2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) *
          ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
            classMass n q r u * classMass n q s u) ∧
      (‖majorU n u‖ ≤
        4 * (Q n : ℝ) ^ 2 / (n : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) := by
  intro n u hn1 hn
  exact Conjectures.Goldbach.MajorArcTotalExpansion_aux.main n u hn1 hn
