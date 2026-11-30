import GBLinnikAngularMomentPure
import GBLinnikAngularMomentAnchorList
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii

theorem pure_pack (A d : ℕ) : GBLinnikAngularMomentPure.pack A d = rawPack A d := by
  unfold GBLinnikAngularMomentPure.pack rawPack
  rw [←List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

theorem pure_energy2 (A d : ℕ) (P : ℕ) :
    GBLinnikAngularMomentPure.energy2 (GBLinnikAngularMomentPure.base A) d P =
      packedEnergy2 A d P := by
  unfold GBLinnikAngularMomentPure.energy2 packedEnergy2
  rw [←List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

theorem pure_energy4 (A d : ℕ) (P : ℕ) :
    GBLinnikAngularMomentPure.energy4 (GBLinnikAngularMomentPure.base A) d P =
      digitEnergy d (bigBase A) P := by
  unfold GBLinnikAngularMomentPure.energy4 digitEnergy
  rw [←List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

theorem pure_moment (A j : ℕ) (W : List (ℕ × ℤ)) :
    GBLinnikAngularMomentPure.moment A j W = numericMoment A j W := by
  unfold GBLinnikAngularMomentPure.moment numericMoment
  congr 1

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.pure_moment
