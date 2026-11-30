import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High114_0
def row : Array (ℕ×ℕ) := #[(1,336079860233),(1,336997432284),(1,337923127433),(1,338845732009),(1,339776504237),(1,340704168940),(1,341640046090),(1,342572798673),(1,343513808745),(0,492702631733),(0,494056464363),(0,495403396688),(0,496764650394),(0,498118965971),(0,499487681432),(0,500849420732),(0,502225638850),(0,503605638497),(0,504978604468),(0,506366168626),(0,507746660553),(0,509141830687),(0,510529889824),(0,511932707628),(0,513328375454)]
def nums : Array ℕ := #[3596724962254944043229766903010765768404743649681836461561437760,45464037145894602703617368469215155085380151,8337320856782663107064709073981243912860903933838486847732379482447596700455512939282952]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(112:ℚ)*((certified114_0.layers[j.val]!).hs direction).c)
      certified114_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified114_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 110 =
      List.ofFn (fun i : Fin 114 => t j * GBLinnikShortDirection.wfQ 114 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified114_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 110⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=114) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified114_0.layers[j.val]!) direction)).toReal ≤
      (certified114_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 3596724962254944043229766903010765768404743649681836461561437760 by simp only [U,h]; decide]
    exact highMoment_0_114
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 45464037145894602703617368469215155085380151 by simp only [U,h]; decide]
    exact highMoment_1_114
end High114_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High114_0.probability
