import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High88_0
def row : Array (ℕ×ℕ) := #[(0,342893363862),(0,343831606634),(0,344772416676),(0,345715801011),(0,346661766683),(0,347616042795),(0,348567208009),(0,349520975850),(0,350477353441),(0,351436347923),(0,352397966455),(0,353362216218),(0,354329104413),(0,355298638257),(2,498945773927),(2,500308998598),(2,501675947885),(2,503057109593),(2,504431567296),(2,505809780307),(2,507202322849),(2,508588106146),(2,509977675694),(2,511371041839)]
def nums : Array ℕ := #[5830892272385410957906070165361494908207050651457,3029062772104961788399906805988859,30754138770399285217273206396700295719521168489689741295706824660044]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(86:ℚ)*((certified88_0.layers[j.val]!).hs direction).c)
      certified88_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified88_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 84 =
      List.ofFn (fun i : Fin 88 => t j * GBLinnikShortDirection.wfQ 88 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified88_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 84⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=88) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified88_0.layers[j.val]!) direction)).toReal ≤
      (certified88_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 5830892272385410957906070165361494908207050651457 by simp only [U,h]; decide]
    exact highMoment_0_88
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 30754138770399285217273206396700295719521168489689741295706824660044 by simp only [U,h]; decide]
    exact highMoment_2_88
end High88_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High88_0.probability
