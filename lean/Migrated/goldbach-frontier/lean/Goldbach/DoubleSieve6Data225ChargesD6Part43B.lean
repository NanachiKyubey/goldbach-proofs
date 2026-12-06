import Goldbach.DoubleSieve6Data225GeometryD6Part43B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part88
import Goldbach.DoubleSieve6Data225SamplesD6Part89

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk215 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 332024033748353340000000⟩, ⟨0, 332023984049815560000000⟩)
  | .score2 => (⟨0, 393509838033235403597232⟩, ⟨0, 393509779131283844515488⟩)
  | .score3 => (⟨326641217261317925006148, 0⟩, ⟨326641269937654168388222, 0⟩)
  | .score4 => (⟨720948715811939310621024, 0⟩, ⟨720948824664492678409282, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨393509779131283844515488, 0⟩, ⟨393509838033235403597232, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨110674661349938520000000, 0⟩, ⟨110674677916117780000000, 0⟩)

def priceD6Chunk215_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk175 compactSamplesD6Chunk175_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk176 compactSamplesD6Chunk176_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk176 compactSamplesD6Chunk176_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk177 compactSamplesD6Chunk177_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk177 compactSamplesD6Chunk177_checked ⟨1, by decide⟩]

theorem priceD6Chunk215_ledger : (compactLinkedCheck geometryD6Chunk215 priceD6Chunk215_scores priceD6Chunk215 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk215) 146932807680000000000000 1435419909900) = true := by decide +kernel

theorem priceD6Chunk215_checked : compactChargeCheck geometryD6Chunk215 priceD6Chunk215 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk215_ledger).1

theorem priceD6Chunk215_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk215) 146932807680000000000000 1435419909900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk215_ledger).2

end Goldbach.DS6.Finite
