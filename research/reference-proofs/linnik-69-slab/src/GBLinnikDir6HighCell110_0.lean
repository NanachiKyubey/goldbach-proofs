import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High110_0
def row : Array (ℕ×ℕ) := #[(1,323050297120),(1,323937103999),(1,324826345255),(1,325712805947),(1,326606921691),(1,327498241628),(1,328397258580),(1,329293464400),(0,466320633205),(0,467594814118),(0,468872476620),(0,470163349283),(0,471448030086),(0,472736221169),(0,474037731270),(0,475332998488),(0,476631804912),(0,477934160212),(0,479249980979),(0,480559490220),(0,481872577582),(0,483189252841),(0,484519541627),(0,485843449487),(0,487170974812)]
def nums : Array ℕ := #[19076301879069441791057169801142585039188977455317329475904374,1236158097351783990811636194213220887793367,5990498966135098773301980169049693712268723885220096137294406121543791731395365177556]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(108:ℚ)*((certified110_0.layers[j.val]!).hs direction).c)
      certified110_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified110_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 106 =
      List.ofFn (fun i : Fin 110 => t j * GBLinnikShortDirection.wfQ 110 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified110_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 106⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=110) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified110_0.layers[j.val]!) direction)).toReal ≤
      (certified110_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 19076301879069441791057169801142585039188977455317329475904374 by simp only [U,h]; decide]
    exact highMoment_0_110
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 1236158097351783990811636194213220887793367 by simp only [U,h]; decide]
    exact highMoment_1_110
end High110_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High110_0.probability
