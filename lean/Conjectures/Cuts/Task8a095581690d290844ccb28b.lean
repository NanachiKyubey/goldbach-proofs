import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Squaring bridge: a nonnegative real bounded by the half-exponent power is squared into the
full-exponent power.

Given `0 ≤ x3`, `1 ≤ x4` and `x3 ≤ x4 ^ ((1 + x1) / 2)`, raising the bound to the second power is
monotone on the nonnegative reals.  The natural-number square is rewritten as a real-exponent
power, the two half-exponents multiply back to the full exponent, and the cast of the natural base
is nonnegative so the power law applies.
-/

theorem Conjectures.Cuts.Task8a095581690d290844ccb28b : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) ≤ x3 → (1 : ℕ) ≤ x4 → x3 ≤ ↑x4 ^ (((1 : ℝ) + x1) / (2 : ℝ)) → x3 ^ (2 : ℕ) ≤ ↑x4 ^ ((1 : ℝ) + x1)) := by
  intro x1 _hx1 x3 x4 hx3 _hx4 h
  have hsq : x3 ^ (2 : ℕ) ≤ ((↑x4 : ℝ) ^ (((1 : ℝ) + x1) / (2 : ℝ))) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hx3 h 2
  have hcast : ((↑x4 : ℝ) ^ (((1 : ℝ) + x1) / (2 : ℝ))) ^ (2 : ℕ)
      = ((↑x4 : ℝ) ^ (((1 : ℝ) + x1) / (2 : ℝ))) ^ ((2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
  have hmul : ((↑x4 : ℝ) ^ (((1 : ℝ) + x1) / (2 : ℝ))) ^ ((2 : ℕ) : ℝ)
      = (↑x4 : ℝ) ^ ((((1 : ℝ) + x1) / (2 : ℝ)) * ((2 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul (Nat.cast_nonneg _)]
  have hexp : (((1 : ℝ) + x1) / (2 : ℝ)) * ((2 : ℕ) : ℝ) = (1 : ℝ) + x1 := by
    push_cast
    ring
  rw [hcast, hmul, hexp] at hsq
  exact hsq
