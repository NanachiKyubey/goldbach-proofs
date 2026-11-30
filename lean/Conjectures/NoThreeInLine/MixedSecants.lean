import Mathlib

namespace Conjectures.NoThreeInLine.MixedSecants_aux

theorem det_cyclic (a b c : ℤ × ℤ) :
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) =
      (c.1 - b.1) * (a.2 - b.2) - (c.2 - b.2) * (a.1 - b.1) := by
  ring

end Conjectures.NoThreeInLine.MixedSecants_aux

theorem Conjectures.NoThreeInLine.MixedSecants :
    let det := fun (a b c : ℤ × ℤ) => (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1); let safe := fun (S : Finset (ℤ × ℤ)) => ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0; let mixed := fun (A B : Finset (ℤ × ℤ)) => ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∈ B, det a b c ≠ 0; ∀ (A U : Finset (ℤ × ℤ)), Disjoint A U → safe A → safe U → (safe (A ∪ U) ↔ mixed A U ∧ mixed U A) := by
  dsimp only
  intro A U hD hA hU
  have hne : ∀ x ∈ A, ∀ y ∈ U, x ≠ y := by
    intro x hx y hy hxy
    exact Finset.disjoint_left.mp hD hx (hxy ▸ hy)
  constructor
  · intro hS
    constructor
    · intro a ha b hb hab c hc
      exact hS a (Finset.mem_union_left U ha) b (Finset.mem_union_left U hb)
        c (Finset.mem_union_right A hc) hab (hne a ha c hc) (hne b hb c hc)
    · intro a ha b hb hab c hc
      exact hS a (Finset.mem_union_right A ha) b (Finset.mem_union_right A hb)
        c (Finset.mem_union_left U hc) hab (hne c hc a ha).symm (hne c hc b hb).symm
  · rintro ⟨hAU, hUA⟩ a ha b hb c hc hab hac hbc
    rcases Finset.mem_union.mp ha with ha | ha <;>
      rcases Finset.mem_union.mp hb with hb | hb <;>
      rcases Finset.mem_union.mp hc with hc | hc
    · exact hA a ha b hb c hc hab hac hbc
    · exact hAU a ha b hb hab c hc
    · rw [Conjectures.NoThreeInLine.MixedSecants_aux.det_cyclic,
        Conjectures.NoThreeInLine.MixedSecants_aux.det_cyclic]
      exact hAU c hc a ha hac.symm b hb
    · rw [Conjectures.NoThreeInLine.MixedSecants_aux.det_cyclic]
      exact hUA b hb c hc hbc a ha
    · rw [Conjectures.NoThreeInLine.MixedSecants_aux.det_cyclic]
      exact hAU b hb c hc hbc a ha
    · rw [Conjectures.NoThreeInLine.MixedSecants_aux.det_cyclic,
        Conjectures.NoThreeInLine.MixedSecants_aux.det_cyclic]
      exact hUA c hc a ha hac.symm b hb
    · exact hUA a ha b hb hab c hc
    · exact hU a ha b hb c hc hab hac hbc
