import Goldbach.DoubleSieve6Data225GeometryD6Part38C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part80

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk188 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 408182679814222560000000⟩, ⟨0, 408182518636733920000000⟩)
  | .score2 => (⟨0, 249444895030248376797468⟩, ⟨0, 249444796532924204830076⟩)
  | .score3 => (⟨127557037073979350000000, 0⟩, ⟨127557087441944550000000, 0⟩)
  | .score4 => (⟨283459997915516226564786, 0⟩, ⟨283460109844294427334498, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨249444796532924204830076, 0⟩, ⟨249444895030248376797468, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨51022814829591740000000, 0⟩, ⟨51022834976777820000000, 0⟩)

def priceD6Chunk188_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk160 compactSamplesD6Chunk160_checked ⟨1, by decide⟩]

theorem priceD6Chunk188_ledger : (compactLinkedCheck geometryD6Chunk188 priceD6Chunk188_scores priceD6Chunk188 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk188) 146932807680000000000000 758332391940) = true := by decide +kernel

theorem priceD6Chunk188_checked : compactChargeCheck geometryD6Chunk188 priceD6Chunk188 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk188_ledger).1

theorem priceD6Chunk188_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk188) 146932807680000000000000 758332391940 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk188_ledger).2

end Goldbach.DS6.Finite
