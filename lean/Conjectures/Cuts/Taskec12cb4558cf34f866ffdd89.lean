import Mathlib

/-!
# `Conjectures.Cuts.Taskec12cb4558cf34f866ffdd89`

Clipped residual identity (route `minor-truncation`, program `correlation`).

Writing `t = x12 x14 > 0` for the threshold and `u = 1 - x10 x14 x15` for the phase
excess, the statement is `u - max (-t) (min t u) = max 0 (u - t)`.  The key input is
`u ≥ 0`, i.e. `x10 x14 x15 ≤ 1`: the kernel `x10` is an average of `x9 x14 ≥ 1` cosines,
each at most `1`.  Then `-t < 0 ≤ u`, so the outer `max` is inactive and the identity
reduces to `u - min t u = max 0 (u - t)`, split on `u ≤ t`.  No analytic estimate on
the kernel beyond `cos ≤ 1` and no property of the major-arc set `x5` is needed; the
integrals `x8`, `x11` and the definitions `x1`–`x7` never enter.
-/

theorem Conjectures.Cuts.Taskec12cb4558cf34f866ffdd89 :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x8 : ℕ) (x9 x10 : ℕ → ℝ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x12 : ℝ) => x3 x8 x9 x12 * x3 x8 x10 x12 * x2 (-↑x8 * x12)) x11; have x9 : ℕ → ℕ := fun (x9 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x9 / (2 : ℕ)); have x10 : ℕ → ℝ → ℝ := fun (x10 : ℕ) (x11 : ℝ) => (∑ x12 ∈ Finset.range (x9 x10), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x12 + (1 : ℕ)) * x11)) / ↑(x9 x10); have x11 : ℕ → (ℝ → ℝ) → ℝ := fun (x11 : ℕ) (x12 : ℝ → ℝ) => (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x11)ᶜ.indicator (fun (x14 : ℝ) => ↑(x12 x14) * x3 x11 (x7 x11) x14 * x3 x11 (x7 x11) x14 * x2 (-↑x11 * x14)) x13).re; have x12 : ℕ → ℝ := fun (x12 : ℕ) => (1 : ℝ) / ((2304 : ℝ) * ((1 : ℝ) + Real.log ↑x12 ^ (2 : ℕ))); have x13 : ℕ → ℝ → ℝ := fun (x13 : ℕ) (x14 : ℝ) => Max.max (-x12 x13) (Min.min (x12 x13) ((1 : ℝ) - x10 x13 x14)); ∀ (x14 : ℕ) (x15 : ℝ), (1 : ℝ) - x10 x14 x15 - x13 x14 x15 = Max.max (0 : ℝ) ((1 : ℝ) - x10 x14 x15 - x12 x14) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  have hn : (1 : ℕ) ≤ x9 x14 := le_max_left _ _
  have hn' : (0 : ℝ) < (x9 x14 : ℝ) := by exact_mod_cast (by omega : 0 < x9 x14)
  have ht : (0 : ℝ) < x12 x14 := by unfold x12; positivity
  have hsum : (∑ x16 ∈ Finset.range (x9 x14), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x16 + (1 : ℕ)) * x15)) ≤ (x9 x14 : ℝ) := by
    calc _ ≤ ∑ _x16 ∈ Finset.range (x9 x14), (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => Real.cos_le_one _)
      _ = (x9 x14 : ℝ) := by simp
  have hK : x10 x14 x15 ≤ 1 := by
    unfold x10
    rw [div_le_one hn']
    exact hsum
  have hu : (0 : ℝ) ≤ 1 - x10 x14 x15 := by linarith
  have hmin : (0 : ℝ) ≤ Min.min (x12 x14) (1 - x10 x14 x15) := le_min (le_of_lt ht) hu
  have hmax : Max.max (-x12 x14) (Min.min (x12 x14) (1 - x10 x14 x15)) =
      Min.min (x12 x14) (1 - x10 x14 x15) := max_eq_right (by linarith)
  unfold x13
  rw [hmax]
  rcases le_total (1 - x10 x14 x15) (x12 x14) with h | h
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  · rw [min_eq_left h, max_eq_right (by linarith)]
