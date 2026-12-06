import Goldbach.DoubleSieve6Data225GeometryD6Part57C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part119

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk284 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1938458789683250400000000⟩, ⟨0, 1938458474484482600000000⟩)
  | .score2 => (⟨0, 430768383006870238713840⟩, ⟨0, 430768312962738140785460⟩)
  | .score3 => (⟨581537484191590545465522, 0⟩, ⟨581537578751211429502488, 0⟩)
  | .score4 => (⟨575076001174006674770116, 0⟩, ⟨575076094682972354111664, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨430768312962738140785460, 0⟩, ⟨430768383006870238713840, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨193845847448448260000000, 0⟩, ⟨193845878968325040000000, 0⟩)

def priceD6Chunk284_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk237 compactSamplesD6Chunk237_checked ⟨0, by decide⟩]

theorem priceD6Chunk284_ledger : (compactLinkedCheck geometryD6Chunk284 priceD6Chunk284_scores priceD6Chunk284 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk284) 146932807680000000000000 2965275158220) = true := by decide +kernel

theorem priceD6Chunk284_checked : compactChargeCheck geometryD6Chunk284 priceD6Chunk284 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk284_ledger).1

theorem priceD6Chunk284_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk284) 146932807680000000000000 2965275158220 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk284_ledger).2

def priceD6Chunk285 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1954500371363946400000000⟩, ⟨0, 1954499948137784200000000⟩)
  | .score2 => (⟨0, 434333176975276033295440⟩, ⟨0, 434333082925069494270820⟩)
  | .score3 => (⟨513345462012325378645662, 0⟩, ⟨513345568861739427036522, 0⟩)
  | .score4 => (⟨548199710510540434120356, 0⟩, ⟨548199827349651379513576, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨434333082925069494270820, 0⟩, ⟨434333176975276033295440, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨195449994813778420000000, 0⟩, ⟨195450037136394640000000, 0⟩)

def priceD6Chunk285_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk237 compactSamplesD6Chunk237_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk238 compactSamplesD6Chunk238_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk238 compactSamplesD6Chunk238_checked ⟨1, by decide⟩]

theorem priceD6Chunk285_ledger : (compactLinkedCheck geometryD6Chunk285 priceD6Chunk285_scores priceD6Chunk285 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk285) 146932807680000000000000 2987946463320) = true := by decide +kernel

theorem priceD6Chunk285_checked : compactChargeCheck geometryD6Chunk285 priceD6Chunk285 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk285_ledger).1

theorem priceD6Chunk285_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk285) 146932807680000000000000 2987946463320 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk285_ledger).2

end Goldbach.DS6.Finite
