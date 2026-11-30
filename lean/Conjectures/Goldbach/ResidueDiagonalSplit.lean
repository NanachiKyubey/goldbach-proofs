import Mathlib
import Conjectures.Goldbach.MajorArcResidueSplit

/-!
# Diagonal and off-diagonal residue pairs in the local major arc model

`E x = exp (2 π x i)` is the additive character and `Sres n q r u β` is the part of the
truncated exponential sum `S n u β` carried by the residue class `Nat.mod k q = r`, both from
the residue split module.

At the major arc point `a / q + β` the square of the sum splits into residue classes, so the
local model is the double sum `pairSum` over all pairs of classes `(r, s)`, each pair carrying
the phase `E (r a / q) E (s a / q)` and the factor `E (- n β)`. This module separates that
double sum into its diagonal `diagSum`, which is the main term, and its off-diagonal
`offDiagSum`, which is the error.

* `pairSum_eq_diag_add_offDiag`: `pairSum = diagSum + offDiagSum`, splitting each inner sum
  with `Finset.sum_erase_add`.
* `norm_diagSum_le` and `norm_diagSum_le_coarse`: the diagonal is bounded by the squared norms
  of the class sums, and coarsely by the squared per class mass of the weights.
* `norm_offDiagSum_le` and `norm_offDiagSum_le_sq`: the off-diagonal is bounded by the sum over
  `r` of `‖Sres r‖` times the sum of `‖Sres s‖` over `s ≠ r`, and coarsely by the square of the
  sum of the norms.
* `norm_pairSum_le`: the whole double sum is bounded by the square of the sum of the norms.
* `diagSum_eq_of_real`: on the diagonal the two class phases merge into `E (2 r a / q)` and the
  product of the two class sums becomes a square.
* `pairSum_eq_sum_sq` and `pairSum_eq_S_sq`: the double sum is the square of the residue split
  sum times the phase `E (- n β)`, hence the square of `S n u (a / q + β)` times that phase.
* `sum_norm_Sres_le_weights`, `norm_pairSum_le_weights`, `norm_offDiagSum_le_weights`: weight
  level bounds by the square of the total mass of the weights.

Caveat: every bound here is the trivial one. Nothing in this module shows that the off-diagonal
part is small; that is exactly the hard input of the major arc analysis, and `norm_offDiagSum_le`
only reduces it to a sum over distinct pairs of residue classes.
-/

open Conjectures.Goldbach.MajorArcResidueSplit_aux

namespace Conjectures.Goldbach.ResidueDiagonalSplit_aux

/-- The local major arc model: the sum over all pairs of residue classes `(r, s)` of the phase
`E (r a / q) E (s a / q)` times the two class sums and the factor `E (- n β)`. -/
noncomputable def pairSum (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) : ℂ :=
  Finset.sum (Finset.range q) (fun r =>
    Finset.sum (Finset.range q) (fun s =>
      E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
        (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))))

/-- The diagonal part of `pairSum`: the pairs `r = s`. -/
noncomputable def diagSum (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) : ℂ :=
  Finset.sum (Finset.range q) (fun r =>
    E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((r : ℝ) * (a : ℝ) / (q : ℝ)) *
      (Sres n q r u β * Sres n q r u β * E (-(n : ℝ) * β)))

/-- The off-diagonal part of `pairSum`: the pairs `r ≠ s`. -/
noncomputable def offDiagSum (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) : ℂ :=
  Finset.sum (Finset.range q) (fun r =>
    Finset.sum ((Finset.range q).erase r) (fun s =>
      E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
        (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))))

/-- The diagonal and the off-diagonal pairs make up the whole double sum. -/
theorem pairSum_eq_diag_add_offDiag (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    pairSum n q a u β = diagSum n q a u β + offDiagSum n q a u β := by
  unfold pairSum diagSum offDiagSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_erase_add (Finset.range q)
    (fun s => E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
      (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
    hr]
  rw [add_comm]

/-- The diagonal is bounded by the squared norms of the class sums. -/
theorem norm_diagSum_le (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖diagSum n q a u β‖ ≤
      Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖ ^ 2) := by
  unfold diagSum
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro r _
  simp only [norm_mul, norm_E, mul_one, one_mul, sq]
  exact le_rfl

/-- The diagonal is bounded by the squared per class mass of the weights. -/
theorem norm_diagSum_le_coarse (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖diagSum n q a u β‖ ≤
      Finset.sum (Finset.range q) (fun r =>
        (Finset.sum ((Finset.range (n + 1)).filter (fun k => Nat.mod k q = r))
          (fun k => |u k|)) ^ 2) := by
  refine (norm_diagSum_le n q a u β).trans ?_
  apply Finset.sum_le_sum
  intro r _
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_Sres_le n q r u β) 2

/-- The off-diagonal is bounded by the sum over `r` of `‖Sres r‖` times the sum of `‖Sres s‖`
over the classes `s ≠ r`. -/
theorem norm_offDiagSum_le (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖offDiagSum n q a u β‖ ≤
      Finset.sum (Finset.range q) (fun r =>
        ‖Sres n q r u β‖ *
          Finset.sum ((Finset.range q).erase r) (fun s => ‖Sres n q s u β‖)) := by
  unfold offDiagSum
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro r _
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  simp only [norm_mul, norm_E, mul_one, one_mul]
  exact le_rfl

/-- The off-diagonal is bounded by the square of the sum of the norms of the class sums. -/
theorem norm_offDiagSum_le_sq (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖offDiagSum n q a u β‖ ≤
      (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2 := by
  refine (norm_offDiagSum_le n q a u β).trans ?_
  have hsub : ∀ r ∈ Finset.range q,
      Finset.sum ((Finset.range q).erase r) (fun s => ‖Sres n q s u β‖) ≤
        Finset.sum (Finset.range q) (fun s => ‖Sres n q s u β‖) := by
    intro r _
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r (Finset.range q))
      (fun s _ _ => norm_nonneg _)
  calc Finset.sum (Finset.range q) (fun r =>
        ‖Sres n q r u β‖ * Finset.sum ((Finset.range q).erase r)
          (fun s => ‖Sres n q s u β‖))
      ≤ Finset.sum (Finset.range q) (fun r =>
          ‖Sres n q r u β‖ * Finset.sum (Finset.range q) (fun s => ‖Sres n q s u β‖)) :=
        Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (hsub r hr) (norm_nonneg _))
    _ = (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) *
          Finset.sum (Finset.range q) (fun s => ‖Sres n q s u β‖) := by
        rw [Finset.sum_mul]
    _ = (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2 := by ring

/-- The whole double sum is bounded by the square of the sum of the norms of the class sums. -/
theorem norm_pairSum_le (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖pairSum n q a u β‖ ≤
      (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2 := by
  unfold pairSum
  calc ‖Finset.sum (Finset.range q) (fun r =>
          Finset.sum (Finset.range q) (fun s =>
            E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
              (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))))‖
      ≤ Finset.sum (Finset.range q) (fun r =>
          ‖Finset.sum (Finset.range q) (fun s =>
            E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
              (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))‖) :=
        norm_sum_le _ _
    _ ≤ Finset.sum (Finset.range q) (fun r =>
          Finset.sum (Finset.range q) (fun s => ‖Sres n q r u β‖ * ‖Sres n q s u β‖)) := by
        apply Finset.sum_le_sum
        intro r _
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro s _
        simp only [norm_mul, norm_E, mul_one, one_mul]
        exact le_rfl
    _ = (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) *
          Finset.sum (Finset.range q) (fun s => ‖Sres n q s u β‖) := by
        rw [Finset.sum_mul_sum]
    _ = (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2 := by ring

/-- On the diagonal the two class phases merge and the product of the two class sums is a
square, so the main term reads `E (2 r a / q) * (Sres r ^ 2 * E (- n β))`. -/
theorem diagSum_eq_of_real (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    diagSum n q a u β =
      Finset.sum (Finset.range q) (fun r =>
        E ((2 * (r : ℝ) * (a : ℝ)) / (q : ℝ)) *
          ((Sres n q r u β) ^ 2 * E (-(n : ℝ) * β))) := by
  unfold diagSum
  apply Finset.sum_congr rfl
  intro r _
  have hx : (2 * (r : ℝ) * (a : ℝ)) / (q : ℝ) =
      (r : ℝ) * (a : ℝ) / (q : ℝ) + (r : ℝ) * (a : ℝ) / (q : ℝ) := by ring
  rw [hx, ← E_add, sq]

/-- The double sum is the square of the residue split sum times the phase `E (- n β)`. -/
theorem pairSum_eq_sum_sq (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    pairSum n q a u β =
      (Finset.sum (Finset.range q)
        (fun r => E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * Sres n q r u β)) ^ 2 *
        E (-(n : ℝ) * β) := by
  unfold pairSum
  have hA : ∀ r s : ℕ,
      E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
        (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)) =
      (E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * Sres n q r u β) *
        (E ((s : ℝ) * (a : ℝ) / (q : ℝ)) * Sres n q s u β) * E (-(n : ℝ) * β) := by
    intro r s
    ring
  have hcongr : Finset.sum (Finset.range q) (fun r =>
        Finset.sum (Finset.range q) (fun s =>
          E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
            (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))) =
      Finset.sum (Finset.range q) (fun r =>
        Finset.sum (Finset.range q) (fun s =>
          (E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * Sres n q r u β) *
            (E ((s : ℝ) * (a : ℝ) / (q : ℝ)) * Sres n q s u β) * E (-(n : ℝ) * β))) := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    exact hA r s
  rw [hcongr, sq, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]

/-- The double sum is the square of the truncated exponential sum at the major arc point
`a / q + β`, times the phase `E (- n β)`. -/
theorem pairSum_eq_S_sq (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 1 ≤ q) :
    pairSum n q a u β = (S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 * E (-(n : ℝ) * β) := by
  rw [pairSum_eq_sum_sq, S_shift n u q a β hq]

/-- The residue classes partition a real valued sum over `Finset.range (n + 1)`. -/
theorem sum_residue_fiberwise_real (n q : ℕ) (f : ℕ → ℝ) (hq : 1 ≤ q) :
    Finset.sum (Finset.range q)
        (fun r => Finset.sum ((Finset.range (n + 1)).filter (fun k => Nat.mod k q = r)) f) =
      Finset.sum (Finset.range (n + 1)) f := by
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.mod k q) (t := Finset.range q)]
  intro k _
  exact Finset.mem_range.mpr (Nat.mod_lt k hq)

/-- The sum of the norms of the class sums is bounded by the total mass of the weights. -/
theorem sum_norm_Sres_le_weights (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 1 ≤ q) :
    Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖) ≤
      Finset.sum (Finset.range (n + 1)) (fun k => |u k|) := by
  calc Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)
      ≤ Finset.sum (Finset.range q) (fun r =>
          Finset.sum ((Finset.range (n + 1)).filter (fun k => Nat.mod k q = r))
            (fun k => |u k|)) :=
        Finset.sum_le_sum (fun r _ => norm_Sres_le n q r u β)
    _ = Finset.sum (Finset.range (n + 1)) (fun k => |u k|) :=
        sum_residue_fiberwise_real n q (fun k => |u k|) hq

/-- Weight level bound for the whole double sum. -/
theorem norm_pairSum_le_weights (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 1 ≤ q) :
    ‖pairSum n q a u β‖ ≤
      (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2 := by
  refine (norm_pairSum_le n q a u β).trans ?_
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun r _ => norm_nonneg _))
    (sum_norm_Sres_le_weights n q u β hq) 2

/-- Weight level bound for the off-diagonal part. -/
theorem norm_offDiagSum_le_weights (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 1 ≤ q) :
    ‖offDiagSum n q a u β‖ ≤
      (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ^ 2 := by
  refine (norm_offDiagSum_le_sq n q a u β).trans ?_
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun r _ => norm_nonneg _))
    (sum_norm_Sres_le_weights n q u β hq) 2

end Conjectures.Goldbach.ResidueDiagonalSplit_aux

open Conjectures.Goldbach.ResidueDiagonalSplit_aux

/-- Bundle of the diagonal and off-diagonal separation facts for the local major arc model. -/
theorem Conjectures.Goldbach.ResidueDiagonalSplit :
    (∀ (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ),
      pairSum n q a u β = diagSum n q a u β + offDiagSum n q a u β) ∧
    (∀ (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ),
      ‖diagSum n q a u β‖ ≤
        Finset.sum (Finset.range q) (fun r =>
          (Finset.sum ((Finset.range (n + 1)).filter (fun k => Nat.mod k q = r))
            (fun k => |u k|)) ^ 2)) ∧
    (∀ (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ),
      ‖offDiagSum n q a u β‖ ≤
        (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2) ∧
    (∀ (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ),
      ‖pairSum n q a u β‖ ≤
        (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2) ∧
    (∀ (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ),
      diagSum n q a u β =
        Finset.sum (Finset.range q) (fun r =>
          E ((2 * (r : ℝ) * (a : ℝ)) / (q : ℝ)) *
            ((Sres n q r u β) ^ 2 * E (-(n : ℝ) * β)))) ∧
    (∀ (n q a : ℕ) (u : ℕ → ℝ) (β : ℝ), 1 ≤ q →
      pairSum n q a u β = (S n u ((a : ℝ) / (q : ℝ) + β)) ^ 2 * E (-(n : ℝ) * β)) := by
  refine ⟨pairSum_eq_diag_add_offDiag, norm_diagSum_le_coarse, norm_offDiagSum_le_sq,
    norm_pairSum_le, diagSum_eq_of_real, ?_⟩
  intro n q a u β hq
  exact pairSum_eq_S_sq n q a u β hq
