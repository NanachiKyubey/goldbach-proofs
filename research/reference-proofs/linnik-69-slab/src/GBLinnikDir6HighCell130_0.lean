import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High130_0
def row : Array (ℕ×ℕ) := #[(1,393592923454),(1,394671268195),(1,395752567328),(1,396829289118),(1,397916500680),(1,399006690926),(1,400099868016),(1,401196040135),(1,402295215487),(1,403397402301),(1,404502608826),(1,405610843338),(1,406722114130),(1,407836429523),(1,408946027809),(1,410066436160),(0,618992208883),(0,620677849206),(0,622383328071),(0,624093493197),(0,625793025343),(0,627512559526),(0,629221402478),(0,630950357047),(0,632684062383)]
def nums : Array ℕ := #[4545307294106581923029371568399627092560653944606173980304117352745347913,83184837008208775914468320664765044888956175678455,31282167786328358182443215042809234879703254094780509164345351552907089593875238852146238245734371923]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(128:ℚ)*((certified130_0.layers[j.val]!).hs direction).c)
      certified130_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified130_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 126 =
      List.ofFn (fun i : Fin 130 => t j * GBLinnikShortDirection.wfQ 130 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified130_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 126⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=130) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified130_0.layers[j.val]!) direction)).toReal ≤
      (certified130_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 4545307294106581923029371568399627092560653944606173980304117352745347913 by simp only [U,h]; decide]
    exact highMoment_0_130
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 83184837008208775914468320664765044888956175678455 by simp only [U,h]; decide]
    exact highMoment_1_130
end High130_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High130_0.probability
