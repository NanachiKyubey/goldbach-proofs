import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High124_0
def row : Array (ℕ×ℕ) := #[(1,370965045889),(1,371980843828),(1,372999423284),(1,374020791873),(1,375044957232),(1,376071927020),(1,377101708916),(1,378134310621),(1,379169739855),(1,380208004362),(1,381249111904),(1,382293070267),(1,383339887258),(1,384389570703),(0,569212855753),(0,570770147268),(0,572331699328),(0,573897523590),(0,575481069966),(0,577055510491),(0,578634258478),(0,580217325712),(0,581804724010),(0,583396465221),(0,584992561227)]
def nums : Array ℕ := #[1755665099965750850167840046741197712244137990055023819490099600556032,372952125903130082814701469052161674973022678637,602480171743878281665568087492844359847308238644330823501211672332112996511846133085362257395712]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(122:ℚ)*((certified124_0.layers[j.val]!).hs direction).c)
      certified124_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified124_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 120 =
      List.ofFn (fun i : Fin 124 => t j * GBLinnikShortDirection.wfQ 124 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified124_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 120⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=124) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified124_0.layers[j.val]!) direction)).toReal ≤
      (certified124_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 1755665099965750850167840046741197712244137990055023819490099600556032 by simp only [U,h]; decide]
    exact highMoment_0_124
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 372952125903130082814701469052161674973022678637 by simp only [U,h]; decide]
    exact highMoment_1_124
end High124_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High124_0.probability
