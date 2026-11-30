import Mathlib

/-!
# Phase periodicity and conjugation for the additive character

This module collects the elementary identities for the additive character
`E x = Complex.exp (2 * Real.pi * x * I)` and for the truncated exponential sum
`S n u t = sum over k <= n of u k * E (k * t)` that appears throughout the circle
method:

* the group law `E (x + y) = E x * E y`, the value `E 0 = 1`, and `E (-x) = (E x)⁻¹`;
* the values on integers and natural numbers, hence periodicity of `E` under
  integer shifts of its argument;
* the norm identity `‖E x‖ = 1`;
* periodicity of `S` under integer shifts of `t`;
* the conjugation identity `S n u (-t) = star (S n u t)`;
* additivity and homogeneity of `S` in the weight;
* the trivial bound `‖S n u t‖ <= sum over k <= n of |u k|`.

All reusable definitions and lemmas live in the namespace
`Conjectures.Goldbach.PhasePeriodicity_aux`; the main theorem
`Conjectures.Goldbach.PhasePeriodicity` bundles the principal identities.
-/

namespace Conjectures.Goldbach.PhasePeriodicity_aux

/-- The additive character `x ↦ exp (2 * pi * x * I)`, of period one. -/
noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The truncated exponential sum `sum_{k <= n} u k * E (k * t)`. -/
noncomputable def S (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))

theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem E_zero : E 0 = 1 := by
  unfold E
  simp

theorem E_neg (x : ℝ) : E (-x) = (E x)⁻¹ := by
  unfold E
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem E_mul_neg (x : ℝ) : E x * E (-x) = 1 := by
  have h : E x ≠ 0 := by
    unfold E
    exact Complex.exp_ne_zero _
  rw [E_neg, mul_inv_cancel₀ h]

theorem E_int (m : ℤ) : E (m : ℝ) = 1 := by
  unfold E
  have harg : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

theorem E_nat (k : ℕ) : E (k : ℝ) = 1 := by
  simpa using E_int (k : ℤ)

theorem E_periodic_int (m : ℤ) (x : ℝ) : E (x + (m : ℝ)) = E x := by
  rw [E_add, E_int, mul_one]

theorem E_periodic_one (x : ℝ) : E (x + 1) = E x := by
  simpa using E_periodic_int 1 x

theorem norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have hre : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

theorem star_ofReal_cast (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

theorem E_neg_star (x : ℝ) : E (-x) = star (E x) := by
  unfold E
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem S_periodic_int (n : ℕ) (u : ℕ → ℝ) (m : ℤ) (t : ℝ) :
    S n u (t + (m : ℝ)) = S n u t := by
  unfold S
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((k : ℝ) * (t + (m : ℝ))) = ((k : ℝ) * t) + (((k : ℤ) * m : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hk, E_add, E_int, mul_one]

theorem S_periodic_one (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : S n u (t + 1) = S n u t := by
  simpa using S_periodic_int n u 1 t

theorem S_neg (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : S n u (-t) = star (S n u t) := by
  unfold S
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((k : ℝ) * -t) = -((k : ℝ) * t) := by ring
  rw [hk, E_neg_star, star_mul', star_ofReal_cast]

theorem S_add (n : ℕ) (u₁ u₂ : ℕ → ℝ) (t : ℝ) :
    S n (fun k => u₁ k + u₂ k) t = S n u₁ t + S n u₂ t := by
  unfold S
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem S_sub (n : ℕ) (u₁ u₂ : ℕ → ℝ) (t : ℝ) :
    S n (fun k => u₁ k - u₂ k) t = S n u₁ t - S n u₂ t := by
  unfold S
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem S_smul (n : ℕ) (c : ℝ) (u : ℕ → ℝ) (t : ℝ) :
    S n (fun k => c * u k) t = (c : ℂ) * S n u t := by
  unfold S
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem S_zero (n : ℕ) (t : ℝ) : S n (fun _ => 0) t = 0 := by
  unfold S
  simp

theorem norm_S_le (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    ‖S n u t‖ ≤ Finset.sum (Finset.range (n + 1)) (fun k => |u k|) := by
  unfold S
  calc
    ‖Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))‖
        ≤ Finset.sum (Finset.range (n + 1)) (fun k => ‖(u k : ℂ) * E ((k : ℝ) * t)‖) :=
      norm_sum_le _ _
    _ = Finset.sum (Finset.range (n + 1)) (fun k => |u k|) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]

end Conjectures.Goldbach.PhasePeriodicity_aux

namespace Conjectures.Goldbach

open PhasePeriodicity_aux

/-- Periodicity, conjugation, additivity and the trivial bound for the additive
character `E` and the truncated exponential sum `S`. -/
theorem PhasePeriodicity :
    (∀ x y : ℝ, E (x + y) = E x * E y) ∧
      (∀ x : ℝ, E x * E (-x) = 1) ∧
      (∀ m : ℤ, E (m : ℝ) = 1) ∧
      (∀ (m : ℤ) (x : ℝ), E (x + (m : ℝ)) = E x) ∧
      (∀ x : ℝ, ‖E x‖ = 1) ∧
      (∀ (n : ℕ) (u : ℕ → ℝ) (m : ℤ) (t : ℝ), S n u (t + (m : ℝ)) = S n u t) ∧
      (∀ (n : ℕ) (u : ℕ → ℝ) (t : ℝ), S n u (-t) = star (S n u t)) ∧
      (∀ (n : ℕ) (u₁ u₂ : ℕ → ℝ) (t : ℝ),
        S n (fun k => u₁ k + u₂ k) t = S n u₁ t + S n u₂ t) ∧
      (∀ (n : ℕ) (u : ℕ → ℝ) (t : ℝ),
        ‖S n u t‖ ≤ Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) := by
  refine ⟨E_add, E_mul_neg, E_int, E_periodic_int, norm_E, S_periodic_int, S_neg, S_add,
    norm_S_le⟩

end Conjectures.Goldbach
