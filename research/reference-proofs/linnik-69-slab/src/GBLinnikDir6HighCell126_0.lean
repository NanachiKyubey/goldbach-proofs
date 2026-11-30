import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High126_0
def row : Array (ℕ×ℕ) := #[(1,378361478025),(1,379393587145),(1,380435514020),(1,381473280776),(1,382520919103),(1,383564374508),(1,384617755597),(1,385674029581),(1,386726086163),(1,387788150246),(1,388845973808),(1,389913859729),(1,390977481884),(1,392051221555),(0,584286001904),(0,585882961579),(0,587484286036),(0,589089987202),(0,590700077041),(0,592328625931),(0,593947567558),(0,595570934046),(0,597198737489),(0,598845203062),(0,600481955677)]
def nums : Array ℕ := #[24107312783405521985251770862825644231859035485863241178082257203006124,2261778710746344785534907054827061975703582787050,22476419099863711845987112993007739243141949623449949388990758091864528483011201991544514852567040]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(124:ℚ)*((certified126_0.layers[j.val]!).hs direction).c)
      certified126_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified126_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 122 =
      List.ofFn (fun i : Fin 126 => t j * GBLinnikShortDirection.wfQ 126 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified126_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 122⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=126) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified126_0.layers[j.val]!) direction)).toReal ≤
      (certified126_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 24107312783405521985251770862825644231859035485863241178082257203006124 by simp only [U,h]; decide]
    exact highMoment_0_126
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 2261778710746344785534907054827061975703582787050 by simp only [U,h]; decide]
    exact highMoment_1_126
end High126_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High126_0.probability
