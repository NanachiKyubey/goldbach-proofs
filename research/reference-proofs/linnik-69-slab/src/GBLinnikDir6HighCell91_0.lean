import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High91_0
def row : Array (ℕ×ℕ) := #[(0,356633384090),(0,357606758883),(0,358588898914),(0,359567610977),(0,360555136341),(0,361539214940),(0,362532155166),(0,363521629728),(0,364520014507),(0,365514914617),(0,366518773803),(0,367519129214),(0,368528492824),(0,369534333447),(0,370549231664),(0,371560587576),(2,527925386052),(2,529372532764),(2,530823646388),(2,532278737799),(2,533737817899),(2,535189361660),(2,536656420350),(2,538127500534)]
def nums : Array ℕ := #[296682103753594280664287253886939112217003049752463,45237999667442239814559952582795072,7007547153007272293225171251077752017159268828834869582959139233032189]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(89:ℚ)*((certified91_0.layers[j.val]!).hs direction).c)
      certified91_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified91_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 87 =
      List.ofFn (fun i : Fin 91 => t j * GBLinnikShortDirection.wfQ 91 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified91_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 87⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=91) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified91_0.layers[j.val]!) direction)).toReal ≤
      (certified91_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 296682103753594280664287253886939112217003049752463 by simp only [U,h]; decide]
    exact highMoment_0_91
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 7007547153007272293225171251077752017159268828834869582959139233032189 by simp only [U,h]; decide]
    exact highMoment_2_91
end High91_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High91_0.probability
