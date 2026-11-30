import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6HighCaps2
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High102_0
def row : Array (ℕ×ℕ) := #[(1,299293786560),(1,300112350056),(1,300933152310),(0,415412069953),(0,416550655730),(0,417692362210),(0,418837197946),(0,419977132813),(0,421128230782),(0,422282483749),(0,423439900359),(0,424600489285),(0,425764259221),(0,426931218886),(0,428093182973),(0,429266525889),(0,430443084772),(0,431622868437),(0,432805885722),(0,433992145490),(0,435181656628),(0,436366075649),(2,647214648077),(2,648988318451)]
def nums : Array ℕ := #[536623599070533709278045756737028473558573723482429900439,913873689765422392016435835297725318467,3092729487758657218372085367478315129942503520560884053910095084558004865084134]
def t (j : Fin 24) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 24) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 24, cmp (U j) row[j.val]!.2
      (t j*(100:ℚ)*((certified102_0.layers[j.val]!).hs direction).c)
      certified102_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 24, 0<t j ∧ 0≤certified102_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 98 =
      List.ofFn (fun i : Fin 102 => t j * GBLinnikShortDirection.wfQ 102 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 24, 0<t k ∧ 0≤certified102_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 98⟩

private theorem choice : ∀ j : Fin 24, row[j.val]!.1=0 ∨ row[j.val]!.1=1 ∨ row[j.val]!.1=2 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=102) (j : Fin 24) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified102_0.layers[j.val]!) direction)).toReal ≤
      (certified102_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 536623599070533709278045756737028473558573723482429900439 by simp only [U,h]; decide]
    exact highMoment_0_102
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 913873689765422392016435835297725318467 by simp only [U,h]; decide]
    exact highMoment_1_102
  · rw [show t j = hiTilt 2 by simp only [t,h],
      show U j = 3092729487758657218372085367478315129942503520560884053910095084558004865084134 by simp only [U,h]; decide]
    exact highMoment_2_102
end High102_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High102_0.probability
