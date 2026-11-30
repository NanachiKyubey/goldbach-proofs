import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High108_0
def row : Array (ℕ×ℕ) := #[(1,316728068169),(1,317596388428),(1,318462078375),(1,319335152480),(1,320210620145),(1,321088487934),(1,321968762425),(0,453037514712),(0,454280096035),(0,455526085484),(0,456775492405),(0,458019033300),(0,459275277823),(0,460534967946),(0,461798113120),(0,463055327766),(0,464325385727),(0,465598927175),(0,466875961664),(0,468147000416),(0,469431023704),(0,470718568783),(0,472009645313),(0,473304262979),(0,474592802353)]
def nums : Array ℕ := #[1389273839530778059222939605582138640134650220269723829141504,203834194659576503522205298656922050983320,160576487256446171408146546986588220850924014796725422550037851054336406497875984384]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(106:ℚ)*((certified108_0.layers[j.val]!).hs direction).c)
      certified108_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified108_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 104 =
      List.ofFn (fun i : Fin 108 => t j * GBLinnikShortDirection.wfQ 108 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified108_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 104⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=108) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified108_0.layers[j.val]!) direction)).toReal ≤
      (certified108_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 1389273839530778059222939605582138640134650220269723829141504 by simp only [U,h]; decide]
    exact highMoment_0_108
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 203834194659576503522205298656922050983320 by simp only [U,h]; decide]
    exact highMoment_1_108
end High108_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High108_0.probability
