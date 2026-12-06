import MellinGridCover

namespace GoldbachBridge.GRHTransfer

open Finset Filter
open scoped Classical

/-- The two partner windows use the same geometric sampling scale. -/
theorem mellin_center_geometry {X y : ℕ} (hX : 128 ≤ X)
    (hy : y ∈ Ioc (7*X/16) (15*X/32)) :
    let Z := 4*X/5
    y ≤ X ∧ (y ≤ Z ∧ (Z:ℝ)/2 ≤ y ∧ (y:ℝ) ≤ 3*(Z:ℝ)/4) ∧
    (X-y ≤ Z ∧ (Z:ℝ)/2 ≤ (X-y:ℕ) ∧ ((X-y:ℕ):ℝ) ≤ 3*(Z:ℝ)/4) := by
  let Z := 4*X/5
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hy
  have key (w : ℕ) (h₁ : Z ≤ 2*w) (h₂ : 4*w ≤ 3*Z) :
      w ≤ Z ∧ (Z:ℝ)/2 ≤ w ∧ (w:ℝ) ≤ 3*(Z:ℝ)/4 := by
    have hh₁ : (Z:ℝ) ≤ 2*(w:ℝ) := by exact_mod_cast h₁
    have hh₂ : 4*(w:ℝ) ≤ 3*(Z:ℝ) := by exact_mod_cast h₂
    exact ⟨by omega,by linarith,by linarith⟩
  exact ⟨by omega,key y (by dsimp [Z]; omega) (by dsimp [Z]; omega),
    key (X-y) (by dsimp [Z]; omega) (by dsimp [Z]; omega)⟩

/-- A small set of excluded centers can spoil at most twice its cardinality
when both members of a reflected pair must survive. -/
theorem mellin_many_reflected_centers {X : ℕ} (hX : 256 ≤ X) (B : Finset ℕ)
    (hB : (B.card:ℝ) ≤ (1/256:ℝ)*(X:ℝ)) :
    ∃ G : Finset ℕ, G ⊆ Ioc (7*X/16) (15*X/32) ∧ (X:ℝ)/200 ≤ (G.card:ℝ) ∧
      ∀ y ∈ G, y ∉ B ∧ X-y ∉ B := by
  let D := Ioc (7*X/16) (15*X/32)
  let U := D.filter (fun y => y∈B)
  let V := D.filter (fun y => X-y∈B)
  let E := U∪V
  let G := D \ E
  have hE : E ⊆ D := union_subset (filter_subset ..) (filter_subset ..)
  have hU : U ⊆ B := fun y hy => (mem_filter.mp hy).2
  have hV : V.card ≤ B.card := by
    apply card_le_card_of_injOn (fun y : ℕ => X-y)
    · intro y hy
      exact (mem_filter.mp hy).2
    · intro y hy w hw he
      have hy₁ := (mem_Ioc.mp (mem_filter.mp hy).1).2
      have hw₁ := (mem_Ioc.mp (mem_filter.mp hw).1).2
      dsimp at he
      omega
  have hbad : E.card ≤ 2*B.card := (card_union_le U V).trans (by have := card_le_card hU; omega)
  have hpartition : G.card+E.card=D.card := card_sdiff_add_card_eq_card hE
  have hD : X ≤ 32*D.card+32 := by simp only [D,Nat.card_Ioc]; omega
  have hg : (X:ℝ)/200 ≤ (G.card:ℝ) := by
    have hp : (G.card:ℝ)+E.card=D.card := by exact_mod_cast hpartition
    have hd : (X:ℝ) ≤ 32*(D.card:ℝ)+32 := by exact_mod_cast hD
    have he : (E.card:ℝ) ≤ 2*(B.card:ℝ) := by exact_mod_cast hbad
    have hx : (256:ℝ) ≤ X := by exact_mod_cast hX
    linarith
  refine ⟨G,sdiff_subset,hg,?_⟩
  intro y hy
  obtain ⟨hyD,hn⟩ := mem_sdiff.mp hy
  exact ⟨fun h => hn (mem_union_left _ (mem_filter.mpr ⟨hyD,h⟩)),
    fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hyD,h⟩))⟩

end GoldbachBridge.GRHTransfer
