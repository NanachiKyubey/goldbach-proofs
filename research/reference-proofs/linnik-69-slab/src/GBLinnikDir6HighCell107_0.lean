import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High107_0
def row : Array (ℕ×ℕ) := #[(1,313609733710),(1,314471185406),(1,315330088662),(1,316196265984),(1,317059880887),(1,317925854549),(0,445926635368),(0,447156132218),(0,448380007526),(0,449607232605),(0,450837816624),(0,452071768776),(0,453309098280),(0,454549814379),(0,455793926343),(0,457041443467),(0,458292375070),(0,459546730498),(0,460804519122),(0,462065750339),(0,463330433570),(0,464598578266),(0,465870193898),(0,467145289968),(0,468423876002)]
def nums : Array ℕ := #[374916647766968902912482166702111893283815614688323459942899,82771064999979267764518834227786570215770,26290061439412037543127457226677165737139776843580528533805777976124799578414622450]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(105:ℚ)*((certified107_0.layers[j.val]!).hs direction).c)
      certified107_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified107_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 103 =
      List.ofFn (fun i : Fin 107 => t j * GBLinnikShortDirection.wfQ 107 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified107_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 103⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=107) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified107_0.layers[j.val]!) direction)).toReal ≤
      (certified107_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 374916647766968902912482166702111893283815614688323459942899 by simp only [U,h]; decide]
    exact highMoment_0_107
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 82771064999979267764518834227786570215770 by simp only [U,h]; decide]
    exact highMoment_1_107
end High107_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High107_0.probability
