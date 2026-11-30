import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High129_0
def row : Array (ℕ×ℕ) := #[(1,389725397169),(1,390792159729),(1,391861842249),(1,392934452720),(1,394009999158),(1,395088489599),(1,396169932101),(1,397261823680),(1,398349215066),(1,399439582878),(1,400532935262),(1,401629280387),(1,402728626445),(1,403830981651),(1,404936354242),(1,406044752476),(0,610966558367),(0,612632219412),(0,614302421502),(0,615992150738),(0,617671512915),(0,619370509333),(0,621059081834),(0,622767396259),(0,624465229598)]
def nums : Array ℕ := #[1226618796604470708763020141601622111324564036833205472848662878792758481,33778911800919927973265536835318577993526731274762,5121583899764293076920256158019516441581839048329408201529361019762428693650994068779412915060422334]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(127:ℚ)*((certified129_0.layers[j.val]!).hs direction).c)
      certified129_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified129_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 125 =
      List.ofFn (fun i : Fin 129 => t j * GBLinnikShortDirection.wfQ 129 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified129_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 125⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=129) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified129_0.layers[j.val]!) direction)).toReal ≤
      (certified129_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 1226618796604470708763020141601622111324564036833205472848662878792758481 by simp only [U,h]; decide]
    exact highMoment_0_129
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 33778911800919927973265536835318577993526731274762 by simp only [U,h]; decide]
    exact highMoment_1_129
end High129_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High129_0.probability
