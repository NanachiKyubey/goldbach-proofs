import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High132_0
def row : Array (ℕ×ℕ) := #[(1,401435512776),(1,402529249632),(1,403633755239),(1,404741291515),(1,405844035177),(1,406957636270),(1,408074292989),(1,409194013718),(1,410308889108),(1,411434741376),(1,412563682886),(1,413687739156),(1,414822862698),(1,415961100921),(1,417094413675),(1,418238884838),(1,419386496332),(0,637098458413),(0,638844655252),(0,640595638169),(0,642351420284),(0,644112014749),(0,645877434755),(0,647647693527),(0,649422804329)]
def nums : Array ℕ := #[62412355665755961861253011687986590681877846374149993095530129072614014976,504476819386085535186775251722145851343660030985058,1167030435874005594024802238784835608967737601401030293276473305201533134785841171107937120170648010752]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(130:ℚ)*((certified132_0.layers[j.val]!).hs direction).c)
      certified132_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified132_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 128 =
      List.ofFn (fun i : Fin 132 => t j * GBLinnikShortDirection.wfQ 132 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified132_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 128⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=132) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified132_0.layers[j.val]!) direction)).toReal ≤
      (certified132_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 62412355665755961861253011687986590681877846374149993095530129072614014976 by simp only [U,h]; decide]
    exact highMoment_0_132
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 504476819386085535186775251722145851343660030985058 by simp only [U,h]; decide]
    exact highMoment_1_132
end High132_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High132_0.probability
