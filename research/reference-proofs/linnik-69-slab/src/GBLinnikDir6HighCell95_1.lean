import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High95_1
def row : Array (ℕ×ℕ) := #[(0,376386431081),(0,377419642385),(0,378448953190),(0,379487826284),(0,380529551169),(0,381567343416),(0,382614776744),(0,383665085362),(0,384711428937),(0,385767493036),(0,386819570364),(0,387881421481),(0,388946187466),(0,390006933830),(0,391077534519),(0,392144093561),(0,393220560927),(0,394299983283),(2,569043589017),(2,570609391095),(2,572166614389),(2,573728087429),(2,575306779551),(2,576876822267)]
def nums : Array ℕ := #[55937215052673749357931746497186101180037195475243745,1663784357094469565836154915791003666,9752558823014028007560673871466450823918447688100687690683767202369982730]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(93:ℚ)*((certified95_1.layers[j.val]!).hs direction).c)
      certified95_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified95_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 91 =
      List.ofFn (fun i : Fin 95 => t j * GBLinnikShortDirection.wfQ 95 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified95_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 91⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=95) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified95_1.layers[j.val]!) direction)).toReal ≤
      (certified95_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 55937215052673749357931746497186101180037195475243745 by simp only [U,h]; decide]
    exact highMoment_0_95
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 9752558823014028007560673871466450823918447688100687690683767202369982730 by simp only [U,h]; decide]
    exact highMoment_2_95
end High95_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High95_1.probability
