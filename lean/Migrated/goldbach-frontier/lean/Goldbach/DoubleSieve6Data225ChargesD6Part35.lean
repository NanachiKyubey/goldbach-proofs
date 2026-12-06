import Goldbach.DoubleSieve6Data225GeometryD6Part35
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part76

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk171 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7607791783641905240000000⟩, ⟨0, 7607784891703607240000000⟩)
  | .score2 => (⟨0, 4830342419752111464368760⟩, ⟨0, 4830338043919693610366760⟩)
  | .score3 => (⟨2173652717518389329948468, 0⟩, ⟨2173654686643518873687068, 0⟩)
  | .score4 => (⟨5285338682542713519445484, 0⟩, ⟨5285343470562958918377284, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4830338043919693610366760, 0⟩, ⟨4830342419752111464368760, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1086826413100515320000000, 0⟩, ⟨1086827397663129320000000, 0⟩)

def priceD6Chunk171_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk151 compactSamplesD6Chunk151_checked ⟨1, by decide⟩]

theorem priceD6Chunk171_ledger : (compactLinkedCheck geometryD6Chunk171 priceD6Chunk171_scores priceD6Chunk171 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk171) 146932807680000000000000 15041552963400) = true := by decide +kernel

theorem priceD6Chunk171_checked : compactChargeCheck geometryD6Chunk171 priceD6Chunk171 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk171_ledger).1

theorem priceD6Chunk171_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk171) 146932807680000000000000 15041552963400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk171_ledger).2

end Goldbach.DS6.Finite
