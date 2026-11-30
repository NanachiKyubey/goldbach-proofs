import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High88_1
def row : Array (ℕ×ℕ) := #[(0,343435649461),(0,344375376064),(0,345317673995),(0,346262550292),(0,347210012008),(0,348160066219),(0,349112720018),(0,350073743012),(0,351031633114),(0,351992144244),(0,352955283576),(0,353921058299),(0,354889475626),(0,355860542788),(2,499736199335),(2,501101583615),(2,502470698410),(2,503843553916),(2,505230683249),(2,506611079612),(2,507995247509),(2,509393806850),(2,510785577742),(2,512181151244)]
def nums : Array ℕ := #[5830892272385410957906070165361494908207050651457,3029062772104961788399906805988859,30754138770399285217273206396700295719521168489689741295706824660044]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(86:ℚ)*((certified88_1.layers[j.val]!).hs direction).c)
      certified88_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified88_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 84 =
      List.ofFn (fun i : Fin 88 => t j * GBLinnikShortDirection.wfQ 88 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified88_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 84⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=88) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified88_1.layers[j.val]!) direction)).toReal ≤
      (certified88_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 5830892272385410957906070165361494908207050651457 by simp only [U,h]; decide]
    exact highMoment_0_88
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 30754138770399285217273206396700295719521168489689741295706824660044 by simp only [U,h]; decide]
    exact highMoment_2_88
end High88_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High88_1.probability
