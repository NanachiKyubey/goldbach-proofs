import Goldbach.BarrierDefs

/-!
# B4a: the number of Dirichlet characters to moduli up to `M`

`Σ_{q=1}^{M} #{χ mod q} = Σ φ(q) ≤ Σ q ≤ M²` (Plan, Lemma 6).  The count of characters mod `q` is
`φ(q)` (`DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity`), and `φ(q) ≤ q ≤ M` for
`1 ≤ q ≤ M`, so the sum of `M` terms each at most `M` is at most `M²`.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- B4a (`BarrierCount`): the number of Dirichlet characters to moduli `1 ≤ q ≤ M` is at most `M²`. -/
theorem barrier_char_count_of : barrier_char_count := by
  intro M
  have h : ∀ q ∈ Icc 1 M, Nat.card (DirichletCharacter ℂ q) ≤ M := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have : NeZero q := ⟨by omega⟩
    rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    exact (Nat.totient_le q).trans hq.2
  calc ∑ q ∈ Icc 1 M, Nat.card (DirichletCharacter ℂ q)
      ≤ (Icc 1 M).card • M := Finset.sum_le_card_nsmul _ _ _ h
    _ = M * M := by simp
    _ = M ^ 2 := by ring

end Goldbach
