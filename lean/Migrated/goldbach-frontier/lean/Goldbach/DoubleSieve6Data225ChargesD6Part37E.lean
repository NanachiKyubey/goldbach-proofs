import Goldbach.DoubleSieve6Data225GeometryD6Part37E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part80

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk185 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 10225813780962382560000000⟩, ⟨0, 10225808414515549760000000⟩)
  | .score2 => (⟨0, 5965056164162196650229864⟩, ⟨0, 5965053033735861365482544⟩)
  | .score3 => (⟨2556451975806282258555628, 0⟩, ⟨2556453317417923377970218, 0⟩)
  | .score4 => (⟨5965052905913256184038172, 0⟩, ⟨5965056036339524388200082, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5965053033735861365482544, 0⟩, ⟨5965056164162196650229864, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨127822605181444372, 0⟩, ⟨127822672262029782, 0⟩)
  | .rough => (⟨1278226051814443720000000, 0⟩, ⟨1278226722620297820000000, 0⟩)

def priceD6Chunk185_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk159 compactSamplesD6Chunk159_checked ⟨0, by decide⟩]

theorem priceD6Chunk185_ledger : (compactLinkedCheck geometryD6Chunk185 priceD6Chunk185_scores priceD6Chunk185 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk185) 146932807680000000000000 18157938284160) = true := by decide +kernel

theorem priceD6Chunk185_checked : compactChargeCheck geometryD6Chunk185 priceD6Chunk185 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk185_ledger).1

theorem priceD6Chunk185_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk185) 146932807680000000000000 18157938284160 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk185_ledger).2

end Goldbach.DS6.Finite
