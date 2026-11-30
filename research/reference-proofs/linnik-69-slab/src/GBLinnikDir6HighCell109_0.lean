import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High109_0
def row : Array (ℕ×ℕ) := #[(1,319876507197),(1,320751554536),(1,321628995636),(1,322508837045),(1,323391085329),(1,324275747073),(1,325167993420),(0,459004688345),(0,460256676665),(0,461521532007),(0,462780385308),(0,464052176186),(0,465317932111),(0,466596696554),(0,467878975235),(0,469155169197),(0,470444478950),(0,471727670620),(0,473024049998),(0,474314277746),(0,475617765515),(0,476915067921),(0,478225703056),(0,479530118914),(0,480847940607)]
def nums : Array ℕ := #[5148029240430226049802115035820859157422319693785513745621433,501967418015843719212508120373344194181832,980781834668601414420368200693986608422249054065887806340526246760217833873388601344]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(107:ℚ)*((certified109_0.layers[j.val]!).hs direction).c)
      certified109_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified109_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 105 =
      List.ofFn (fun i : Fin 109 => t j * GBLinnikShortDirection.wfQ 109 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified109_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 105⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=109) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified109_0.layers[j.val]!) direction)).toReal ≤
      (certified109_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 5148029240430226049802115035820859157422319693785513745621433 by simp only [U,h]; decide]
    exact highMoment_0_109
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 501967418015843719212508120373344194181832 by simp only [U,h]; decide]
    exact highMoment_1_109
end High109_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High109_0.probability
