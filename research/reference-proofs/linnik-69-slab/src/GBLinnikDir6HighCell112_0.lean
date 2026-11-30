import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High112_0
def row : Array (ℕ×ℕ) := #[(1,329501365630),(1,330406469903),(1,331308650706),(1,332218719394),(1,333125848576),(1,334040908908),(1,334953013611),(1,335867608833),(1,336790200481),(0,479990090753),(0,481305675759),(0,482614705189),(0,483937483892),(0,485263888145),(0,486593927884),(0,487927613075),(0,489264953708),(0,490605959802),(0,491950641405),(0,493288622443),(0,494640656845),(0,495996396982),(0,497355853011),(0,498719035118),(0,500085953513)]
def nums : Array ℕ := #[261939290624290908584317622158928365559194045537395984400416726,7496715052597463719298751036280581151255845,223483016849421273512985887958358221157137102796724443947306251013311992530115464754200]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(110:ℚ)*((certified112_0.layers[j.val]!).hs direction).c)
      certified112_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified112_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 108 =
      List.ofFn (fun i : Fin 112 => t j * GBLinnikShortDirection.wfQ 112 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified112_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 108⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=112) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified112_0.layers[j.val]!) direction)).toReal ≤
      (certified112_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 261939290624290908584317622158928365559194045537395984400416726 by simp only [U,h]; decide]
    exact highMoment_0_112
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 7496715052597463719298751036280581151255845 by simp only [U,h]; decide]
    exact highMoment_1_112
end High112_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High112_0.probability
