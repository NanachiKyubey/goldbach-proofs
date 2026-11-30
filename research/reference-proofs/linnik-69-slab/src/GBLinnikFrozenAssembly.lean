import GBLinnikFrozenUpper
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Defs

open Finset
namespace GBLinnikFrozenAssembly
open GBLinnikSlabs GBLinnikFrozenUpper

def printedGRH : Prop := (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ))

noncomputable def W (x2 x6 : ℕ) : ℝ :=
  have x7 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));                 have x8 : ℝ := ↑(x7 - (2 : ℕ));                 have x9 : ℕ → ℝ := fun (x9 : ℕ) => if x9 = (1 : ℕ) ∨ x9 = x7 then (1 / 3 : ℝ) else if x9 = (2 : ℕ) ∨ x9 + (1 : ℕ) = x7 then (2 / 3 : ℝ) else (1 : ℝ);                 have x10 : ℕ → ℝ := fun (x10 : ℕ) => if Nat.Prime x10 then Real.log ↑x10 else (0 : ℝ);                 have x11 : ℕ → ℝ := fun (x11 : ℕ) => Real.sin (Real.pi * ↑x11 / ↑x2) ^ (2 : ℕ);                 have x12 : ℕ → ℝ := fun (x12 : ℕ) => ∑ x13 ∈ Finset.Ico (1 : ℕ) x12, x10 x13 * x10 (x12 - x13) * x11 x13 * x11 (x12 - x13);                 have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑(x6.choose x13) * (-1 / 5 : ℝ) ^ x13 / (4 / 5 : ℝ) ^ x6;                 have x14 : ℝ := ∑ x14 ∈ Finset.range (x6 + (1 : ℕ)), x13 x14 * ∑ x15 : Fin ((12 : ℕ) - x14) → Fin x7, (∏ x16 : Fin ((12 : ℕ) - x14), x9 (↑(x15 x16) + (1 : ℕ)) / x8) * if ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ)) < x2 then x12 (x2 - ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ))) else (0 : ℝ);
  x14

def frozen : Prop :=
  (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) ≤ (139 : ℕ) →           ∃ (x6 : ℕ),             (7 : ℕ) ≤ x6 ∧               x6 ≤ (10 : ℕ) ∧                 have x7 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));                 have x8 : ℝ := ↑(x7 - (2 : ℕ));                 have x9 : ℕ → ℝ := fun (x9 : ℕ) => if x9 = (1 : ℕ) ∨ x9 = x7 then (1 / 3 : ℝ) else if x9 = (2 : ℕ) ∨ x9 + (1 : ℕ) = x7 then (2 / 3 : ℝ) else (1 : ℝ);                 have x10 : ℕ → ℝ := fun (x10 : ℕ) => if Nat.Prime x10 then Real.log ↑x10 else (0 : ℝ);                 have x11 : ℕ → ℝ := fun (x11 : ℕ) => Real.sin (Real.pi * ↑x11 / ↑x2) ^ (2 : ℕ);                 have x12 : ℕ → ℝ := fun (x12 : ℕ) => ∑ x13 ∈ Finset.Ico (1 : ℕ) x12, x10 x13 * x10 (x12 - x13) * x11 x13 * x11 (x12 - x13);                 have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑(x6.choose x13) * (-1 / 5 : ℝ) ^ x13 / (4 / 5 : ℝ) ^ x6;                 have x14 : ℝ := ∑ x14 ∈ Finset.range (x6 + (1 : ℕ)), x13 x14 * ∑ x15 : Fin ((12 : ℕ) - x14) → Fin x7, (∏ x16 : Fin ((12 : ℕ) - x14), x9 (↑(x15 x16) + (1 : ℕ)) / x8) * if ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ)) < x2 then x12 (x2 - ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ))) else (0 : ℝ);                 have x15 : ℕ → ℕ := fun (x15 : ℕ) => ∑ x16 : Fin x15 → Fin (4 : ℕ), if ∑ x17 : Fin x15, (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ)) < (24 : ℕ) then (1 : ℕ) else (0 : ℕ);                 have x16 : ℝ := ∑ x16 ∈ Finset.Icc (1 : ℕ) x6, |x13 x16| * ↑(x15 ((12 : ℕ) - x16)) * ↑x2 * Real.log ↑x2 ^ (2 : ℕ) / x8 ^ ((12 : ℕ) - x16);                 x16 < x14

theorem frozen_from_lower
    (h : printedGRH → ∀ N : ℕ, baseN < N → Even N →
      slab N ∈ Finset.Icc 71 139 → ∃ d, 7 ≤ d ∧ d ≤ 10 ∧ (N : ℝ)/10000 < W N d) :
    frozen := by
  intro grh N hn he hl
  change baseN < N at hn
  change slab N ≤ 139 at hl
  obtain ⟨d,hd,hD,hW⟩ := h grh N hn he (finiteSlabs hn hl)
  refine ⟨d,hd,hD,?_⟩
  change U N d < W N d
  exact lt_of_le_of_lt (U_upper hn hd hD) hW

end GBLinnikFrozenAssembly
#print axioms GBLinnikFrozenAssembly.frozen_from_lower
