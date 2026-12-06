import Goldbach.DoubleSieve6Data225GeometryD6Part48
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part101
import Goldbach.DoubleSieve6Data225SamplesD6Part102
import Goldbach.DoubleSieve6Data225SamplesD6Part103

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk236 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1251484684296982080000000⟩, ⟨0, 1251484559120748320000000⟩)
  | .score2 => (⟨0, 486688283233280882439048⟩, ⟨0, 486688234553654935210692⟩)
  | .score3 => (⟨312871108493073101981292, 0⟩, ⟨312871139787128412575448, 0⟩)
  | .score4 => (⟨548145184025980314138658, 0⟩, ⟨548145238852665301974852, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨486688234553654935210692, 0⟩, ⟨486688283233280882439048, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨156435569890093540000000, 0⟩, ⟨156435585537122760000000, 0⟩)

def priceD6Chunk236_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk202 compactSamplesD6Chunk202_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk203 compactSamplesD6Chunk203_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk203 compactSamplesD6Chunk203_checked ⟨1, by decide⟩]

theorem priceD6Chunk236_ledger : (compactLinkedCheck geometryD6Chunk236 priceD6Chunk236_scores priceD6Chunk236 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk236) 146932807680000000000000 2246744206800) = true := by decide +kernel

theorem priceD6Chunk236_checked : compactChargeCheck geometryD6Chunk236 priceD6Chunk236 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk236_ledger).1

theorem priceD6Chunk236_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk236) 146932807680000000000000 2246744206800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk236_ledger).2

def priceD6Chunk237 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6722392981946220320000000⟩, ⟨0, 6722387640536887680000000⟩)
  | .score2 => (⟨0, 2614262835698013638813892⟩, ⟨0, 2614260758484148565343408⟩)
  | .score3 => (⟨1680596742074530906577808, 0⟩, ⟨1680598077426730531344492, 0⟩)
  | .score4 => (⟨2944378644915058136155992, 0⟩, ⟨2944380984430779892295458, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2614260758484148565343408, 0⟩, ⟨2614262835698013638813892, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨840298455067110960000000, 0⟩, ⟨840299122743277540000000, 0⟩)

def priceD6Chunk237_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk204 compactSamplesD6Chunk204_checked ⟨0, by decide⟩]

theorem priceD6Chunk237_ledger : (compactLinkedCheck geometryD6Chunk237 priceD6Chunk237_scores priceD6Chunk237 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk237) 146932807680000000000000 11980547087400) = true := by decide +kernel

theorem priceD6Chunk237_checked : compactChargeCheck geometryD6Chunk237 priceD6Chunk237 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk237_ledger).1

theorem priceD6Chunk237_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk237) 146932807680000000000000 11980547087400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk237_ledger).2

def priceD6Chunk238 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1090135285184367680000000⟩, ⟨0, 1090134985123959680000000⟩)
  | .score2 => (⟨0, 438247059807284042062172⟩, ⟨0, 438246942018297684072292⟩)
  | .score3 => (⟨336909544555159511901008, 0⟩, ⟨336909624515200410390808, 0⟩)
  | .score4 => (⟨467080897934487439808184, 0⟩, ⟨467081018646539971437644, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨438246942018297684072292, 0⟩, ⟨438247059807284042062172, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨136266873140494960000000, 0⟩, ⟨136266910648045960000000, 0⟩)

def priceD6Chunk238_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk204 compactSamplesD6Chunk204_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk205 compactSamplesD6Chunk205_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk205 compactSamplesD6Chunk205_checked ⟨1, by decide⟩]

theorem priceD6Chunk238_ledger : (compactLinkedCheck geometryD6Chunk238 priceD6Chunk238_scores priceD6Chunk238 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk238) 146932807680000000000000 1950279041700) = true := by decide +kernel

theorem priceD6Chunk238_checked : compactChargeCheck geometryD6Chunk238 priceD6Chunk238 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk238_ledger).1

theorem priceD6Chunk238_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk238) 146932807680000000000000 1950279041700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk238_ledger).2

end Goldbach.DS6.Finite
