import GBLinnikDir13PlanChecks
import GBLinnikDir13Cert0
import GBLinnikDir13Cert1
import GBLinnikDir13Cert2

open MeasureTheory Set GBLinnikPolygon.Batch
namespace GBLinnikDir13

def recipeAt : ℕ→PhaseRecipe
  | 0 => Cert0.recipe
  | 1 => Cert1.recipe
  | _ => Cert2.recipe

theorem beta_link : (fun q => (recipeAt q).beta)=betaAt := by
  funext q
  cases q with
  | zero => rfl
  | succ q => cases q <;> rfl

theorem lam_link : (fun q => (recipeAt q).lamNum)=lambdaAt := by
  funext q
  cases q with
  | zero => rfl
  | succ q => cases q <;> rfl

theorem recipe_checked (q : ℕ) (h : q<3) : PhaseOK (tilt q) (recipeAt q) := by
  interval_cases q
  · exact Cert0.checked
  · exact Cert1.checked
  · exact Cert2.checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tableK_range (i : Fin 104) : 71≤Ktable i ∧ Ktable i≤139 :=
  (show ∀ j : Fin 104, 71≤Ktable j ∧ Ktable j≤139 from by decide +kernel) i

theorem q13_all (N : ℕ) (i : Fin 104) (hL : GBLinnikSlabs.slab N=Ktable i)
    (A : ℝ) (M : Set ℝ) (hM : MeasurableSet M) (j : Fin (certifiedAt i).layers.size) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certifiedAt i).layers[j.val]! d13)).toReal≤
      (epsAt i j.val:ℝ)*probabilityWeight d13 := by
  apply all_slots_from_grid recipeAt recipe_checked tableK_range _ N i j hL A M hM
  intro c z
  rw [beta_link,lam_link]
  exact group_at c z

#print axioms q13_all
end GBLinnikDir13
