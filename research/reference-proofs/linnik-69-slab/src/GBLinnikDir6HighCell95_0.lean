import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High95_0
def row : Array (ℕ×ℕ) := #[(1,279151814528),(0,376828889128),(0,377863315015),(0,378893835818),(0,379933930151),(0,380970098002),(0,382015891843),(0,383064556473),(0,384109262267),(0,385163673369),(0,386220978915),(0,387274293004),(0,388337392372),(0,389396478411),(0,390465403350),(0,391537262575),(0,392605075401),(0,393682808200),(2,568159915439),(2,569710453985),(2,571278091033),(2,572837139245),(2,574400442182),(2,575980984382)]
def nums : Array ℕ := #[55937215052673749357931746497186101180037195475243745,1663784357094469565836154915791003666,9752558823014028007560673871466450823918447688100687690683767202369982730]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(93:ℚ)*((certified95_0.layers[j.val]!).hs direction).c)
      certified95_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified95_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 91 =
      List.ofFn (fun i : Fin 95 => t j * GBLinnikShortDirection.wfQ 95 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified95_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 91⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=95) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified95_0.layers[j.val]!) direction)).toReal ≤
      (certified95_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 55937215052673749357931746497186101180037195475243745 by simp only [U,h]; decide]
    exact highMoment_0_95
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 1663784357094469565836154915791003666 by simp only [U,h]; decide]
    exact highMoment_1_95
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 9752558823014028007560673871466450823918447688100687690683767202369982730 by simp only [U,h]; decide]
    exact highMoment_2_95
end High95_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High95_0.probability
