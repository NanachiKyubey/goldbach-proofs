import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High118_0
def row : Array (ℕ×ℕ) := #[(1,349628093134),(1,350580573266),(1,351541701265),(1,352505464227),(1,353471869377),(1,354440923958),(1,355406515525),(1,356380874001),(1,357357903712),(1,358337611982),(1,359320006154),(0,521996022038),(0,523423533387),(0,524854948574),(0,526290278277),(0,527741250576),(0,529184473498),(0,530631643226),(0,532082770554),(0,533537866304),(0,534996941329),(0,536471917732),(0,537939016557),(0,539410127482),(0,540885261479)]
def nums : Array ℕ := #[678142143843820141951328500299787332362086654848886092273625444108,1672099125138375606971248328057676163303735103,11603575253722067838958887263469916699507475402007213619243890705593843500815506247501837645]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(116:ℚ)*((certified118_0.layers[j.val]!).hs direction).c)
      certified118_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified118_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 114 =
      List.ofFn (fun i : Fin 118 => t j * GBLinnikShortDirection.wfQ 118 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified118_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 114⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=118) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified118_0.layers[j.val]!) direction)).toReal ≤
      (certified118_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 678142143843820141951328500299787332362086654848886092273625444108 by simp only [U,h]; decide]
    exact highMoment_0_118
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 1672099125138375606971248328057676163303735103 by simp only [U,h]; decide]
    exact highMoment_1_118
end High118_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High118_0.probability
