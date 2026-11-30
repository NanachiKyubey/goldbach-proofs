import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High117_0
def row : Array (ℕ×ℕ) := #[(1,346188771767),(1,347135592263),(1,348085002298),(1,349042967174),(1,349997593847),(1,350954831408),(1,351914686997),(1,352877167775),(1,353848321172),(1,354816090408),(1,355786506476),(0,515213298503),(0,516632841797),(0,518044893109),(0,519460803813),(0,520880584458),(0,522315742562),(0,523743326273),(0,525174811829),(0,526610209895),(0,528049531165),(0,529504441535),(0,530951673265),(0,532402860542),(0,533858014176)]
def nums : Array ℕ := #[183006841163529391560663786232668163686402338340082653329331877749,678990214178945516383922180415092425042663800,1899767022427465456061223091832115286869461523347490888080984882584746846827074350984724480]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(115:ℚ)*((certified117_0.layers[j.val]!).hs direction).c)
      certified117_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified117_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 113 =
      List.ofFn (fun i : Fin 117 => t j * GBLinnikShortDirection.wfQ 117 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified117_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 113⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=117) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified117_0.layers[j.val]!) direction)).toReal ≤
      (certified117_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 183006841163529391560663786232668163686402338340082653329331877749 by simp only [U,h]; decide]
    exact highMoment_0_117
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 678990214178945516383922180415092425042663800 by simp only [U,h]; decide]
    exact highMoment_1_117
end High117_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High117_0.probability
