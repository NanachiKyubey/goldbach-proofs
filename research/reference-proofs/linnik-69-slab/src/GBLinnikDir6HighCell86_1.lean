import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High86_1
def row : Array (ℕ×ℕ) := #[(0,334553950894),(0,335469631772),(0,336387818887),(0,337313942430),(0,338237177460),(0,339162939403),(0,340091235174),(0,341022071710),(0,341955455964),(0,342891394910),(0,343829895539),(0,344770964864),(2,480395212012),(2,481706586016),(2,483021539785),(2,484349936485),(2,485672106023),(2,487007792259),(2,488337217163),(2,489680232938),(2,491016953021),(2,492357322059),(2,493711393850),(2,495059118122)]
def nums : Array ℕ := #[424650085450495609832528162196090972410585370760,499472506993797220859442612055857,824384060354943672922391087172156268645719943311117664164441319068]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(84:ℚ)*((certified86_1.layers[j.val]!).hs direction).c)
      certified86_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified86_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 82 =
      List.ofFn (fun i : Fin 86 => t j * GBLinnikShortDirection.wfQ 86 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified86_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 82⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=86) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified86_1.layers[j.val]!) direction)).toReal ≤
      (certified86_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 424650085450495609832528162196090972410585370760 by simp only [U,h]; decide]
    exact highMoment_0_86
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 824384060354943672922391087172156268645719943311117664164441319068 by simp only [U,h]; decide]
    exact highMoment_2_86
end High86_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High86_1.probability
