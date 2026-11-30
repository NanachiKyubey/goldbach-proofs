import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High91_1
def row : Array (ℕ×ℕ) := #[(0,357192750404),(0,358167651898),(0,359151332381),(0,360131579517),(0,361120653779),(0,362106275868),(0,363100773485),(0,364091800000),(0,365091750709),(0,366088211284),(0,367093644986),(0,368095569417),(0,369106516177),(0,370113934424),(0,371130424471),(2,527311263123),(2,528756726405),(2,530206151983),(2,531659550721),(2,533116933509),(2,534566788723),(2,536032140819),(2,537501509731),(2,538974906471)]
def nums : Array ℕ := #[296682103753594280664287253886939112217003049752463,45237999667442239814559952582795072,7007547153007272293225171251077752017159268828834869582959139233032189]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(89:ℚ)*((certified91_1.layers[j.val]!).hs direction).c)
      certified91_1.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified91_1.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 87 =
      List.ofFn (fun i : Fin 91 => t j * GBLinnikShortDirection.wfQ 91 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified91_1.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 87⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=91) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified91_1.layers[j.val]!) direction)).toReal ≤
      (certified91_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 296682103753594280664287253886939112217003049752463 by simp only [U,h]; decide]
    exact highMoment_0_91
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 7007547153007272293225171251077752017159268828834869582959139233032189 by simp only [U,h]; decide]
    exact highMoment_2_91
end High91_1
end GBLinnikDir6
#print axioms GBLinnikDir6.High91_1.probability
