import Goldbach.DoubleSieve6Data225GeometryD6Part41C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part84

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk203 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 74099541751568310000000⟩, ⟨0, 74099428645453710000000⟩)
  | .score2 => (⟨0, 38133085896317499052452⟩, ⟨0, 38133027689679758958132⟩)
  | .score3 => (⟨12999899242364309505588, 0⟩, ⟨12999919085541515778468, 0⟩)
  | .score4 => (⟨39866346704668483051710, 0⟩, ⟨39866407557061834646310, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨38133027689679758958132, 0⟩, ⟨38133085896317499052452, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨7799939857416180000000, 0⟩, ⟨7799951763322980000000, 0⟩)

def priceD6Chunk203_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk168 compactSamplesD6Chunk168_checked ⟨0, by decide⟩]

theorem priceD6Chunk203_ledger : (compactLinkedCheck geometryD6Chunk203 priceD6Chunk203_scores priceD6Chunk203 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk203) 146932807680000000000000 118037001600) = true := by decide +kernel

theorem priceD6Chunk203_checked : compactChargeCheck geometryD6Chunk203 priceD6Chunk203 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk203_ledger).1

theorem priceD6Chunk203_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk203) 146932807680000000000000 118037001600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk203_ledger).2

end Goldbach.DS6.Finite
