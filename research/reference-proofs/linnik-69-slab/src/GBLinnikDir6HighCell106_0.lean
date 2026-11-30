import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High106_0
def row : Array (ℕ×ℕ) := #[(1,310525880357),(1,311375533200),(1,312227510842),(1,313081819642),(1,313938465980),(1,314797456251),(0,440139167747),(0,441341134259),(0,442546383196),(0,443763757106),(0,444975621930),(0,446190796211),(0,447418195314),(0,448640039965),(0,449865221325),(0,451102728181),(0,452334634843),(0,453578934658),(0,454817603539),(0,456059655073),(0,457314201820),(0,458563071260),(0,459815351212),(0,461080229274),(0,462339383277)]
def nums : Array ℕ := #[101176965935974903137454891142093020547939295220729861232136,33610893856509169524464171762053831381675,4304288739288406260383121730378520610432148661343595743252268100070105950651114013]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(104:ℚ)*((certified106_0.layers[j.val]!).hs direction).c)
      certified106_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified106_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 102 =
      List.ofFn (fun i : Fin 106 => t j * GBLinnikShortDirection.wfQ 106 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified106_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 102⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=106) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified106_0.layers[j.val]!) direction)).toReal ≤
      (certified106_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 101176965935974903137454891142093020547939295220729861232136 by simp only [U,h]; decide]
    exact highMoment_0_106
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 33610893856509169524464171762053831381675 by simp only [U,h]; decide]
    exact highMoment_1_106
end High106_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High106_0.probability
