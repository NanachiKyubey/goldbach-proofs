import Mathlib

/-!
# Cut `L-goldbach-cut-294c6326d452dc4491628bac`

Exact 2D-to-1D dyadic-grid flattening identity: the diagonal double sum over
`range B × range H` of the Goldbach weight `w k * w (n - k)` at
`k = n / 2 + a * H + b` equals the single sum over the interval
`[n / 2, n / 2 + B * H)`.

The map `(a, b) ↦ a * H + b` is a bijection `range B × range H → range (B * H)`
(`sum_range_mul_sum_range`, adapted from the accepted proof of
`L-goldbach-cut-1181504451851151c09a4be6`), and translating a `range` by `n / 2`
gives the `Ico` interval (`Finset.sum_Ico_eq_sum_range`).  No arithmetic on the
dyadic parameters is needed: the identity holds for every `n`, `H`, `B`, in
particular for all `x2 : ℕ`.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Cuts.Task294c6326d452dc4491628bac_aux

/-- Prime logarithmic weight. -/
noncomputable def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- Flattening a `range C × range H` grid into `range (C * H)`.
Adapted from `Conjectures.Cuts.Task1181504451851151c09a4be6_aux.sum_range_mul_sum_range`. -/
theorem sum_range_mul_sum_range (g : ℕ → ℝ) (C H : ℕ) :
    ∑ a ∈ Finset.range C, ∑ b ∈ Finset.range H, g (a * H + b) =
      ∑ k ∈ Finset.range (C * H), g k := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

/-- The same flattening with a base point. -/
theorem sum_cell (g : ℕ → ℝ) (base H C : ℕ) :
    ∑ a ∈ Finset.range C, ∑ b ∈ Finset.range H, g (base + a * H + b) =
      ∑ k ∈ Finset.range (C * H), g (base + k) := by
  simpa only [Nat.add_assoc] using sum_range_mul_sum_range (fun k => g (base + k)) C H

end Conjectures.Cuts.Task294c6326d452dc4491628bac_aux

open Conjectures.Cuts.Task294c6326d452dc4491628bac_aux

theorem Conjectures.Cuts.Task294c6326d452dc4491628bac :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∀ (x2 : ℕ),   have x3 : ℕ := (2 : ℕ) ^ x2;   have x4 : ℕ := (2 : ℕ) ^ (x2 - x2 / (4 : ℕ));   have x5 : ℕ := (2 : ℕ) ^ (x2 / (4 : ℕ) - (3 : ℕ));   have x6 : ℕ → ℕ → ℕ := fun (x6 x7 : ℕ) => x3 / (2 : ℕ) + x6 * x4 + x7;   have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 (x6 x7 x8);   have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => x1 (x3 - x6 x8 x9);   ∑ x9 ∈ Finset.range x5, ∑ x10 ∈ Finset.range x4, x7 x9 x10 * x8 x9 x10 = ∑ x9 ∈ Finset.Ico (x3 / (2 : ℕ)) (x3 / (2 : ℕ) + x5 * x4), x1 x9 * x1 (x3 - x9) := by
  intro x1 x2
  dsimp only
  set N : ℕ := (2 : ℕ) ^ x2
  set H : ℕ := (2 : ℕ) ^ (x2 - x2 / (4 : ℕ))
  set B : ℕ := (2 : ℕ) ^ (x2 / (4 : ℕ) - (3 : ℕ))
  change (∑ a ∈ Finset.range B, ∑ b ∈ Finset.range H,
      x1 (N / 2 + a * H + b) * x1 (N - (N / 2 + a * H + b))) =
    ∑ k ∈ Finset.Ico (N / 2) (N / 2 + B * H), x1 k * x1 (N - k)
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact sum_cell (fun k => x1 k * x1 (N - k)) (N / 2) H B
