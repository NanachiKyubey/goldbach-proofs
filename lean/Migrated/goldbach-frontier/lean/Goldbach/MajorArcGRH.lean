import GRHCharacterSum
import Goldbach.Defs
import Goldbach.MajorArcGRHAux

/-!
# Goldbach.MajorArcGRH

The von Mangoldt function on a major arc, under the Riemann hypothesis for Dirichlet
L-functions (interface statement `Goldbach.MajorArcBound`).

The hypothesis `DirichletLZerosOnLine` is used only through
`GoldbachBridge.GRHTransfer.vonMangoldt_character_bound`, which gives one constant `K` with
`‖∑_{n ≤ u} Λ(n) χ(n) − [χ = 1]·u‖ ≤ K √u log²(2qu)` for every modulus `q`, every character
`χ` mod `q` and every real `u ≥ 2`.  The unconditional part of the argument (expansion of
`e(am/q)` on the reduced residues in characters with Parseval and Cauchy–Schwarz, the sum of
the primitive roots of unity, the prime powers dividing a power of `q`, and Abel summation
against `e(mβ)`) is in `Goldbach.MajorArcGRHAux`.
-/

namespace Goldbach

/-- The uniform character-sum bound of `Goldbach.MajorArcGRHAux`, from GRH. -/
theorem charSumBound_of_GRH (H : DirichletLZerosOnLine) : ∃ K : ℝ, 0 < K ∧ CharSumBound K := by
  obtain ⟨K, hK, hχ⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_character_bound H
  refine ⟨K, hK, ?_⟩
  intro q _ χ M hM
  have h := hχ q χ (M : ℝ) (by exact_mod_cast hM)
  rw [Nat.floor_natCast] at h
  exact h

/-- I4: `Λ` on a major arc, from the Riemann hypothesis for Dirichlet L-functions. -/
theorem majorArcBound (H : DirichletLZerosOnLine) : MajorArcBound := by
  obtain ⟨K, hK, hχ⟩ := charSumBound_of_GRH H
  exact majorArcBound_of_charSumBound hK hχ

end Goldbach
