import Goldbach.DoubleSieve6Data225GeometryD6Part57
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part118

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk281 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1505651969964642000000000⟩, ⟨0, 1505651342836137600000000⟩)
  | .score2 => (⟨0, 334589142634679670988200⟩, ⟨0, 334589003272866453360960⟩)
  | .score3 => (⟨388003308892314230735100, 0⟩, ⟨388003470178423955455848, 0⟩)
  | .score4 => (⟨419076672927435902184720, 0⟩, ⟨419076847339507238095864, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨334589003272866453360960, 0⟩, ⟨334589142634679670988200, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨150565134283613760000000, 0⟩, ⟨150565196996464200000000, 0⟩)

def priceD6Chunk281_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk235 compactSamplesD6Chunk235_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk235 compactSamplesD6Chunk235_checked ⟨1, by decide⟩]

theorem priceD6Chunk281_ledger : (compactLinkedCheck geometryD6Chunk281 priceD6Chunk281_scores priceD6Chunk281 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk281) 146932807680000000000000 2271341800800) = true := by decide +kernel

theorem priceD6Chunk281_checked : compactChargeCheck geometryD6Chunk281 priceD6Chunk281 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk281_ledger).1

theorem priceD6Chunk281_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk281) 146932807680000000000000 2271341800800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk281_ledger).2

def priceD6Chunk282 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 818287676424864400000000⟩, ⟨0, 818287528329348800000000⟩)
  | .score2 => (⟨0, 181841605859253859183240⟩, ⟨0, 181841572949157381968480⟩)
  | .score3 => (⟨163657489300119193413024, 0⟩, ⟨163657518919219351502712, 0⟩)
  | .score4 => (⟨207299512632018551528992, 0⟩, ⟨207299550149550157499096, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨181841572949157381968480, 0⟩, ⟨181841605859253859183240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨81828752832934880000000, 0⟩, ⟨81828767642486440000000, 0⟩)

def priceD6Chunk282_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk236 compactSamplesD6Chunk236_checked ⟨0, by decide⟩]

theorem priceD6Chunk282_ledger : (compactLinkedCheck geometryD6Chunk282 priceD6Chunk282_scores priceD6Chunk282 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk282) 146932807680000000000000 1233378154800) = true := by decide +kernel

theorem priceD6Chunk282_checked : compactChargeCheck geometryD6Chunk282 priceD6Chunk282 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk282_ledger).1

theorem priceD6Chunk282_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk282) 146932807680000000000000 1233378154800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk282_ledger).2

end Goldbach.DS6.Finite
