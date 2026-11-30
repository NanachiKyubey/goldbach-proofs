/-
Copyright (c) 2026 Ember Edison <NanachiKyubey@users.noreply.github.com>.
Released under the Apache License 2.0 license as described in the file LICENSE.
Authored by: Ember Edison <NanachiKyubey@users.noreply.github.com>
Co-authored by: MiniMax <model@minimax.io>
-/

import Main
import TernaryGoldbach.MainTheorems
import RSBounds.Targets

/-!
# Adapter: supply calr3's hypotheses from the unconditional GRH of `grh-lean/grh_show_term`

`lsernau/grh-lean/grh_show_term` proves RH and GRH for Dirichlet `L`-functions with **no hypothesis**
(`src/Main.lean`; verified by `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound`).
Every bounded-height verification that `calr3/ternary-goldbach` and RSBounds assume is therefore a
corollary, so this file provides:

* `TernaryGoldbach.PlattGRH` — Platt's bounded GRH verification — as `plattGRH_of_grh`;
* `TernaryGoldbach.RSBounds.Goals.FiniteRH A` for **every** `A` — RSBounds' finite-RH premise — as
  `finiteRH_of_grh`, and in particular `finiteRH_rs75` at the height `1894438.5122` that RSBounds'
  results actually need (this replaces the deleted `zeta-bridge` project);
* the two ternary Goldbach theorems of `TernaryGoldbach.MainTheorems` with `PlattGRH` discharged.

`BinaryGoldbachInput` (binary Goldbach up to `4·10¹⁸`, Oliveira e Silva–Herzog–Pardi) is a
computation and is **not** supplied here; it stays an explicit argument.
-/

namespace TernaryGoldbach

/-- Platt's bounded verification of GRH, from the unconditional GRH of `grh`. -/
theorem plattGRH_of_grh : PlattGRH := by
  intro q inst χ hPrimitive
  have onLine := @_root_.LFunction_eq_zero_re_of_isPrimitive q inst χ hPrimitive
  constructor
  · intro _ _ ρ hZero hPos hBelow _
    exact onLine ρ hPos hBelow hZero
  · intro _ _ ρ hZero hPos hBelow _
    exact onLine ρ hPos hBelow hZero

/-- RSBounds' finite-RH premise at any height, from the unconditional RH of `grh`. -/
theorem finiteRH_of_grh (A : ℝ) : RSBounds.Goals.FiniteRH A := by
  intro ρ hz h0 h1 _
  refine _root_.riemannZeta_eq_zero_re ρ hz ?_ ?_
  · rintro ⟨n, rfl⟩
    have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp [Complex.mul_re, Complex.add_re]
    rw [hre] at h0
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro h
    rw [h] at h1
    norm_num at h1

/-- The height RSBounds' finite-RH results actually assume. -/
theorem finiteRH_rs75 : RSBounds.Goals.FiniteRH 1894438.5122 := finiteRH_of_grh _

theorem ternary_goldbach_large_of_grh : TernaryGoldbachFrom (10 ^ 27) :=
  ternary_goldbach_large_of_hypotheses plattGRH_of_grh

theorem ternary_goldbach_of_grh (hBG : BinaryGoldbachInput) : Statement :=
  ternary_goldbach_of_hypotheses plattGRH_of_grh hBG

end TernaryGoldbach

#print axioms TernaryGoldbach.plattGRH_of_grh
#print axioms TernaryGoldbach.finiteRH_of_grh
#print axioms TernaryGoldbach.finiteRH_rs75
#print axioms TernaryGoldbach.ternary_goldbach_large_of_grh
#print axioms TernaryGoldbach.ternary_goldbach_of_grh
