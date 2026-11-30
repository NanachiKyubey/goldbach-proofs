import Mathlib

theorem Conjectures.Cuts.Task92cf3df0b69859ea4694c5a5 : (∀ (x1 : ℕ → Bool) (x2 x3 : ℝ), (0 : ℝ) < x2 → x2 < (1 : ℝ) → (0 : ℝ) < x3 → ∀ (x7 : ℕ), (∀ (x8 x9 : ℕ), x7 ≤ x8 → x9 ≤ x8 ^ (3 : ℕ) → ↑{x12 ∈ Finset.Icc x9 (x9 + x8) | x1 x12 = Bool.true}.card ≤ x3 * ↑x8 ^ ((1 : ℝ) - x2)) → ∃ (x9 : ℕ), ∀ (x10 x11 : ℕ), x9 ≤ x11 → x11 ≤ x10 → x10 ≤ x11 ^ (2 : ℕ) → ↑{x15 ∈ Finset.Icc (x10 - x11) x10 | x1 x15 = Bool.true}.card ≤ (4 : ℝ) * x3 * ↑x11 ^ ((1 : ℝ) - x2 / (2 : ℝ))) := by
  intro b d C hd _ hC K hfixed
  refine ⟨max K 1, ?_⟩
  intro X H hH hHX hX
  have hK : K ≤ H := (le_max_left _ _).trans hH
  have h1 : 1 ≤ H := (le_max_right _ _).trans hH
  have hstart : X - H ≤ H ^ 3 := by
    calc
      X - H ≤ X := Nat.sub_le _ _
      _ ≤ H ^ 2 := hX
      _ ≤ H ^ 3 := Nat.pow_le_pow_right h1 (by decide)
  have hcount := hfixed H (X - H) hK hstart
  rw [Nat.sub_add_cancel hHX] at hcount
  refine hcount.trans (mul_le_mul (by linarith : C ≤ 4 * C) ?_ (by positivity) (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by linarith)
