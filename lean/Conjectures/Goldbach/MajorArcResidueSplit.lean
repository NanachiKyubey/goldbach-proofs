import Mathlib

/-!
# Major arc residue split

`E x = exp (2 π x i)` is the additive character of the real line, `S n u t` is the
truncated exponential sum with real weights `u`, and `Sres n q r u β` is the part of
`S n u β` carried by the residue class of `k` with `Nat.mod k q = r`.

This module proves the standard first step of major arc analysis.

* `E_add`, `E_int_mul`: `E` is additive and trivial on integer multiples of integers.
* `S_shift`: at a major arc point `a / q + β` the sum splits into residue classes, class
  `r` carrying the phase `E (r * a / q)` and the class sum taken at `β`.
* `Sres_sum`: the residue classes partition `S`.
* `norm_Sres_le`: each class sum is bounded by the corresponding ℓ¹ mass of the weights.
* `Sres_eq_ite`: for `q ≤ r` the class sum is zero, so on the range `r < q` the split is
  indexed by `Nat.mod r q`.

Caveat on the last item: the naive equality `Sres n q r u β = Sres n q (Nat.mod r q) u β`
is false when `q ≤ r`, because the left side is then the empty sum while the right side
is the class sum of `Nat.mod r q`. The true statement is `Sres_eq_ite`; `Sres_periodic`
is the `r < q` case, and `SresMod` is the wrapper that makes the naive equality hold for
every `r` (see `SresMod_periodic`).
-/

namespace Conjectures.Goldbach.MajorArcResidueSplit_aux

/-- The additive character `x ↦ exp (2 π x i)`. -/
noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The truncated exponential sum `∑ k ≤ n, u k * E (k * t)`. -/
noncomputable def S (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))

/-- The part of `S n u β` supported on the residue class `Nat.mod k q = r`. -/
noncomputable def Sres (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ) : ℂ :=
  Finset.sum ((Finset.range (n + 1)).filter (fun k => Nat.mod k q = r))
    (fun k => (u k : ℂ) * E ((k : ℝ) * β))

theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem E_zero : E 0 = 1 := by
  simp [E]

theorem E_int_mul (k : ℕ) (m : ℤ) : E ((k : ℝ) * (m : ℝ)) = 1 := by
  unfold E
  have harg : (((2 * Real.pi * ((k : ℝ) * (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((k : ℤ) * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

theorem E_nat_mul (j k : ℕ) : E ((j : ℝ) * (k : ℝ)) = 1 := by
  have h := E_int_mul j (k : ℤ)
  simpa using h

theorem E_int (m : ℤ) : E (m : ℝ) = 1 := by
  have h := E_int_mul 1 m
  simpa using h

theorem norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have hre : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.exp_zero]

/-- The phase of the term `k` at the major arc point `a / q + β`, for `k` in the class
`r` modulo `q`, factors as the class phase times the phase at `β`. -/
theorem E_residue_shift (k q r a : ℕ) (β : ℝ) (hq : 1 ≤ q) (h : Nat.mod k q = r) :
    E ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
      E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((k : ℝ) * β) := by
  have hk : k = r + q * (k / q) := by
    have h2 : Nat.mod k q + q * (k / q) = k := Nat.mod_add_div k q
    rw [h] at h2
    exact h2.symm
  have hkR : (k : ℝ) = (r : ℝ) + (q : ℝ) * ((k / q : ℕ) : ℝ) := by
    have h4 : (k : ℝ) = ((r + q * (k / q) : ℕ) : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hk
    rw [Nat.cast_add, Nat.cast_mul] at h4
    exact h4
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (k : ℝ) * ((a : ℝ) / (q : ℝ) + β) =
      ((r : ℝ) * (a : ℝ) / (q : ℝ) + (k : ℝ) * β) + ((k / q : ℕ) : ℝ) * (a : ℝ) := by
    rw [hkR]
    field_simp [hq0]
    ring
  rw [hexp, E_add, E_add, E_nat_mul, mul_one]

/-- The residue classes `0, …, q - 1` partition a sum over `Finset.range (n + 1)`. -/
theorem sum_residue_fiberwise (n q : ℕ) (f : ℕ → ℂ) (hq : 1 ≤ q) :
    Finset.sum (Finset.range q)
        (fun r => Finset.sum ((Finset.range (n + 1)).filter (fun k => Nat.mod k q = r)) f) =
      Finset.sum (Finset.range (n + 1)) f := by
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.mod k q) (t := Finset.range q)]
  intro k _
  exact Finset.mem_range.mpr (Nat.mod_lt k hq)

/-- The first step of major arc analysis: at `a / q + β` the sum splits into residue
classes modulo `q`, each carrying the phase `E (r * a / q)`. -/
theorem S_shift (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (β : ℝ) (hq : 1 ≤ q) :
    S n u ((a : ℝ) / (q : ℝ) + β) =
      Finset.sum (Finset.range q)
        (fun r => E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * Sres n q r u β) := by
  unfold S Sres
  rw [← sum_residue_fiberwise n q
    (fun k => (u k : ℂ) * E ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) hq]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hmod : Nat.mod k q = r := (Finset.mem_filter.mp hk).2
  rw [E_residue_shift k q r a β hq hmod]
  ring

/-- The residue classes partition the sum. -/
theorem Sres_sum (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 1 ≤ q) :
    Finset.sum (Finset.range q) (fun r => Sres n q r u β) = S n u β := by
  unfold Sres S
  exact sum_residue_fiberwise n q (fun k => (u k : ℂ) * E ((k : ℝ) * β)) hq

/-- A class sum is bounded by the ℓ¹ mass of the weights on that class. -/
theorem norm_Sres_le (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    ‖Sres n q r u β‖ ≤
      Finset.sum ((Finset.range (n + 1)).filter (fun k => Nat.mod k q = r))
        (fun k => |u k|) := by
  unfold Sres
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The whole sum is bounded by the ℓ¹ mass of the weights. -/
theorem norm_S_le (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    ‖S n u t‖ ≤ Finset.sum (Finset.range (n + 1)) (fun k => |u k|) := by
  unfold S
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- No index has residue `r ≥ q` modulo `q`, so that class sum is empty. -/
theorem Sres_eq_zero_of_le (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 1 ≤ q) (hr : q ≤ r) :
    Sres n q r u β = 0 := by
  unfold Sres
  apply Finset.sum_eq_zero
  intro k hk
  have hmod : Nat.mod k q = r := (Finset.mem_filter.mp hk).2
  have hlt : Nat.mod k q < q := Nat.mod_lt k (by omega)
  exfalso
  omega

/-- On the range `r < q` the class sum depends on `r` only through `Nat.mod r q`. -/
theorem Sres_periodic (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ) (hr : r < q) :
    Sres n q r u β = Sres n q (Nat.mod r q) u β := by
  have h : Nat.mod r q = r := Nat.mod_eq_of_lt hr
  rw [h]

/-- The correct unconditional form: outside `r < q` the class sum is zero. -/
theorem Sres_eq_ite (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 1 ≤ q) :
    Sres n q r u β = if r < q then Sres n q (Nat.mod r q) u β else 0 := by
  split_ifs with hr
  · exact Sres_periodic n q r u β hr
  · exact Sres_eq_zero_of_le n q r u β hq (by omega)

/-- The class sum normalised to the range `r < q`, so that it depends on `r` only
through `Nat.mod r q` for every `r`. -/
noncomputable def SresMod (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ) : ℂ :=
  Sres n q (Nat.mod r q) u β

theorem SresMod_eq (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ) (hr : r < q) :
    SresMod n q r u β = Sres n q r u β := by
  unfold SresMod
  have h : Nat.mod r q = r := Nat.mod_eq_of_lt hr
  rw [h]

theorem SresMod_periodic (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    SresMod n q r u β = SresMod n q (Nat.mod r q) u β := by
  unfold SresMod
  have h : Nat.mod (Nat.mod r q) q = Nat.mod r q := Nat.mod_mod r q
  rw [h]

end Conjectures.Goldbach.MajorArcResidueSplit_aux

open Conjectures.Goldbach.MajorArcResidueSplit_aux

/-- Bundle of the residue split facts for the exponential sum `S` with real weights. -/
theorem Conjectures.Goldbach.MajorArcResidueSplit :
    (∀ x y : ℝ, E (x + y) = E x * E y) ∧
    (∀ (k : ℕ) (m : ℤ), E ((k : ℝ) * (m : ℝ)) = 1) ∧
    (∀ (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) (β : ℝ), 1 ≤ q →
      S n u ((a : ℝ) / (q : ℝ) + β) =
        Finset.sum (Finset.range q)
          (fun r => E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * Sres n q r u β)) ∧
    (∀ (n q : ℕ) (u : ℕ → ℝ) (β : ℝ), 1 ≤ q →
      Finset.sum (Finset.range q) (fun r => Sres n q r u β) = S n u β) ∧
    (∀ (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ),
      ‖Sres n q r u β‖ ≤
        Finset.sum ((Finset.range (n + 1)).filter (fun k => Nat.mod k q = r))
          (fun k => |u k|)) ∧
    (∀ (n q r : ℕ) (u : ℕ → ℝ) (β : ℝ), 1 ≤ q →
      Sres n q r u β = if r < q then Sres n q (Nat.mod r q) u β else 0) := by
  refine ⟨E_add, E_int_mul, S_shift, Sres_sum, norm_Sres_le, ?_⟩
  intro n q r u β hq
  exact Sres_eq_ite n q r u β hq
