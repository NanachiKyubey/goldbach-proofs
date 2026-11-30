import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High136_0
def row : Array (ℕ×ℕ) := #[(1,416441377588),(1,417586040405),(1,418725520736),(1,419876461925),(1,421022192202),(1,422179446199),(1,423331460702),(1,424495062132),(1,425653395331),(1,426823379009),(1,427988065560),(1,429164466492),(1,430335541243),(1,431509811543),(1,432695892617),(1,433876603683),(1,435069190305),(1,436256377463),(1,437455505314),(1,438649204087),(0,674937040069),(0,676791869698),(0,678634390546),(0,680499381057),(0,682351995359),(0,684227202413)]
def nums : Array ℕ := #[11767530832233549612444663500103384868495075660927124584833522828677321959074,18553903186017493674296406266686843162356121088106905,1624253104175158144522715398406952670179677589264375119624476335591740493893453990180002801449657579431124]
def t (j : Fin 26) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 26) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 26, cmp (U j) row[j.val]!.2
      (t j*(134:ℚ)*((certified136_0.layers[j.val]!).hs direction).c)
      certified136_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 26, 0<t j ∧ 0≤certified136_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 132 =
      List.ofFn (fun i : Fin 136 => t j * GBLinnikShortDirection.wfQ 136 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 26, 0<t k ∧ 0≤certified136_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 132⟩

private theorem choice : ∀ j : Fin 26, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=136) (j : Fin 26) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified136_0.layers[j.val]!) direction)).toReal ≤
      (certified136_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 11767530832233549612444663500103384868495075660927124584833522828677321959074 by simp only [U,h]; decide]
    exact highMoment_0_136
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 18553903186017493674296406266686843162356121088106905 by simp only [U,h]; decide]
    exact highMoment_1_136
end High136_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High136_0.probability
