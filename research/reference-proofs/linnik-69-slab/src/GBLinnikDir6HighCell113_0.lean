import GBLinnikDir6HighCaps0
import GBLinnikDir6HighCaps1
import GBLinnikDir6PhaseGeneric
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace High113_0
def row : Array (ℕ×ℕ) := #[(1,332774456139),(1,333685876523),(1,334599793153),(1,335516212867),(1,336435142520),(1,337356588987),(1,338280559160),(1,339207059951),(1,340136098293),(0,486304823048),(0,487639489247),(0,488967429687),(0,490309403424),(0,491655060216),(0,492993935863),(0,494346960369),(0,495703698257),(0,497064159720),(0,498417765433),(0,499785675668),(0,501157340140),(0,502522092407),(0,503901266989),(0,505284226723),(0,506660217333)]
def nums : Array ℕ := #[970630476615291912964800003609679982363553110984519313639491477,18461606920934240798236417323281132006578294,1365008839865673551132817090981548767249916389778060312325011440024186173687656701913975]
def t (j : Fin 25) : ℚ := hiTilt row[j.val]!.1
def U (j : Fin 25) : ℕ := nums[row[j.val]!.1]!
private theorem checkScalar :
    ∀ j : Fin 25, cmp (U j) row[j.val]!.2
      (t j*(111:ℚ)*((certified113_0.layers[j.val]!).hs direction).c)
      certified113_0.eps[j.val]! := by decide +kernel

private theorem checkShape :
    ∀ j : Fin 25, 0<t j ∧ 0≤certified113_0.eps[j.val]! ∧
    GBLinnikShortDirection.coeffs (t j) 109 =
      List.ofFn (fun i : Fin 113 => t j * GBLinnikShortDirection.wfQ 113 (i.val+1)) :=
  by
  intro j
  have h : ∀ k : Fin 25, 0<t k ∧ 0≤certified113_0.eps[k.val]! := by decide +kernel
  exact ⟨(h j).1,(h j).2,GBLinnikShortDirection.coeffs_eq_wfQ (t j) 109⟩

private theorem choice : ∀ j : Fin 25, row[j.val]!.1=0 ∨ row[j.val]!.1=1 := by decide +kernel

theorem probability (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=113) (j : Fin 25) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certified113_0.layers[j.val]!) direction)).toReal ≤
      (certified113_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  obtain ⟨ht,he,hP⟩ := checkShape j
  refine high_probability _ A M (by decide) hL ht he hP ?_ (checkScalar j)
  rcases choice j with h | h
  · rw [show t j = hiTilt 0 by simp only [t,h],
      show U j = 970630476615291912964800003609679982363553110984519313639491477 by simp only [U,h]; decide]
    exact highMoment_0_113
  · rw [show t j = hiTilt 1 by simp only [t,h],
      show U j = 18461606920934240798236417323281132006578294 by simp only [U,h]; decide]
    exact highMoment_1_113
end High113_0
end GBLinnikDir6
#print axioms GBLinnikDir6.High113_0.probability
