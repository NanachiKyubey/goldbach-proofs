import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Totient

/-! The classical complete Kloosterman sum for every positive modulus. -/

namespace Goldbach.Kloosterman

open scoped BigOperators

variable {q : ℕ} [NeZero q]

/-- The complete sum `S(a,b;q)` over the unit group of `ZMod q`. -/
noncomputable def sum (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * (↑x⁻¹ : ZMod q))

/-- The complete sum with integer coefficients reduced modulo `q`. -/
noncomputable def sumInt (q : ℕ) [NeZero q] (a b : ℤ) : ℂ :=
  sum (a : ZMod q) (b : ZMod q)

theorem sumInt_eq_exp (a b : ℤ) :
    sumInt q a b = ∑ x : (ZMod q)ˣ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((a : ℂ) * (x : ZMod q).val + (b : ℂ) * (↑x⁻¹ : ZMod q).val) / q) := by
  unfold sumInt sum
  refine Finset.sum_congr rfl fun x _ => ?_
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using
    (ZMod.stdAddChar_coe (N := q) (a * (x : ZMod q).val + b * (↑x⁻¹ : ZMod q).val))

/-- Inverting the summation variable interchanges the coefficients. -/
theorem sum_swap (a b : ZMod q) : sum a b = sum b a := by
  unfold sum
  refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ fun x => ?_
  simp only [Equiv.inv_apply, inv_inv, add_comm]

/-- Multiplying the summation variable by a unit scales the two coefficients inversely. -/
theorem sum_scale (a b : ZMod q) (u : (ZMod q)ˣ) :
    sum (a * (u : ZMod q)) (b * (↑u⁻¹ : ZMod q)) = sum a b := by
  unfold sum
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => ?_
  change _ = ZMod.stdAddChar (a * (↑(u * x) : ZMod q) + b * (↑((u * x)⁻¹) : ZMod q))
  simp only [mul_inv_rev, Units.val_mul]
  congr 1
  ring

theorem sum_neg (a b : ZMod q) : sum (-a) (-b) = sum a b := by
  simpa only [← ZMod.inv_coe_unit, Units.coe_neg_one, ZMod.inv_neg_one, mul_neg, mul_one]
    using sum_scale a b (-1)

/-- The complete Kloosterman sum is real, even at composite moduli. -/
theorem sum_eq_conj (a b : ZMod q) : sum a b = starRingEnd ℂ (sum a b) := by
  calc
    sum a b = sum (-a) (-b) := (sum_neg a b).symm
    _ = starRingEnd ℂ (sum a b) := by
      unfold sum
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [neg_mul, neg_mul, ← neg_add, AddChar.map_neg_eq_conj]

/-- Additive orthogonality for the standard character, valid at composite moduli as well. -/
theorem sum_addChar_mul (c : ZMod q) :
    ∑ t : ZMod q, ZMod.stdAddChar (c * t) = if c = 0 then (q : ℂ) else 0 := by
  by_cases h : c = 0
  · simp [h, ZMod.card]
  · rw [if_neg h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

end Goldbach.Kloosterman
