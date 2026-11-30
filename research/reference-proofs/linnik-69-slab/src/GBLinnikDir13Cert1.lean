import GBLinnikDir13Recipe
import GBLinnikDir13Pilot1WeightEm1
import GBLinnikDir13Pilot1WeightEm2
import GBLinnikDir13Pilot1WeightEm3
import GBLinnikDir13Pilot1WeightBody
import GBLinnikDir13Pilot1WeightEp2
import GBLinnikDir13Pilot1WeightEp1
import GBLinnikDir13Pilot1WeightEp0

namespace GBLinnikDir13.Cert1
open GBLinnikDir13Pure.Pilot1
open GBLinnikDir13Pure (muDen lamDen startup)
open GBLinnikPureDir7.Wide (natCmp)

def recipe : PhaseRecipe :=
  ⟨Em1,Em2,Em3,Body,Ep2,Ep1,Ep0,V,muNum,lamNum,qFinal,beta⟩

private theorem len (W : List ℕ) (h : W ∈ weightLists) : W.length=2048 :=
  of_decide_eq_true (List.all_eq_true.mp lengths.1 W h)

theorem checked : PhaseOK t recipe := by
  have hp : List.Sublist pre weightLists :=
    .cons_cons Em1 (.cons_cons Em2 (.cons_cons Em3 (List.nil_sublist _)))
  have hq : List.Sublist post weightLists :=
    .cons Em1 (.cons Em2 (.cons Em3 (.cons Body (.refl _))))
  have hb : Body ∈ weightLists :=
    .tail Em1 (.tail Em2 (.tail Em3 (.head _)))
  refine ⟨fun _ h=>checkEm1 h,fun _ h=>checkEm2 h,fun _ h=>checkEm3 h,
    fun _ h=>checkBody h,fun _ h=>checkEp2 h,fun _ h=>checkEp1 h,fun _ h=>checkEp0 h,
    fun W h=>len W (hp.subset h),fun W h=>len W (hq.subset h),len Body hb,lengths.2,?_,?_,?_,beta_check⟩
  · change natCmp muDen (muNum*GBLinnikGateFree.scale^(36+3))
      (GBLinnikGateFree.listSchedule 10 (List.replicate 36 Body++post)) V=true
    unfold GBLinnikGateFree.listSchedule
    rw [←listSchedule_eq]
    exact startup_check
  · change natCmp lamDen (lamNum*GBLinnikGateFree.scale) (GBLinnikGateFree.listStep Body V) V=true
    rw [←listStep_eq]
    exact eigen_check
  · change (pre.foldr GBLinnikGateFree.listStep V).sum≤qFinal*GBLinnikGateFree.scale^3*2048
    rw [←listSchedule_eq]
    exact final_check

#print axioms checked
end GBLinnikDir13.Cert1
