import Mathlib

/-!
Cut `L-goldbach-cut-a452cf993b26506692d592bb`: the total number of admissible shifts is positive.

Method.  The witness `x5 = 1` lies in `Finset.Icc 1 x2` as soon as `x2 ≥ 1`, and the size condition
`((2 : ℕ) ^ 1) ^ 2 = 4 ≤ x2` holds as soon as `x2 ≥ 4`.  Hence for every `x2 ≥ 4` the filtered
finset is nonempty, so its cardinality is positive; the parity hypothesis `Even x2` is not needed.
The threshold `x1 = 4` is therefore admissible.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Taska452cf993b26506692d592bb_aux

end Conjectures.Cuts.Taska452cf993b26506692d592bb_aux

theorem Conjectures.Cuts.Taska452cf993b26506692d592bb :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → (0 : ℕ) < {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card := by
  refine ⟨4, ?_⟩
  intro x2 hx2 _
  refine Finset.card_pos.mpr ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨le_rfl, by omega⟩, le_rfl, ?_⟩
  have h4 : ((2 : ℕ) ^ (1 : ℕ)) ^ (2 : ℕ) = 4 := by norm_num
  omega
