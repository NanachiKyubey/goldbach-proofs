import Goldbach.DoubleSieve6Data225GeometryD6Part53
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part111

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk261 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 15010950594435463950000000⟩, ⟨0, 15010937319363736980000000⟩)
  | .score2 => (⟨0, 5618131413898685313302220⟩, ⟨0, 5618126445452681720729928⟩)
  | .score3 => (⟨3950246346970724060763432, 0⟩, ⟨3950249840410372735569180, 0⟩)
  | .score4 => (⟨6320393554715665722672012, 0⟩, ⟨6320399144218572599492130, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5618126445452681720729928, 0⟩, ⟨5618131413898685313302220, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1580098665196182840000000, 0⟩, ⟨1580100062572154100000000, 0⟩)

def priceD6Chunk261_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk222 compactSamplesD6Chunk222_checked ⟨1, by decide⟩]

theorem priceD6Chunk261_ledger : (compactLinkedCheck geometryD6Chunk261 priceD6Chunk261_scores priceD6Chunk261 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk261) 146932807680000000000000 23813430956100) = true := by decide +kernel

theorem priceD6Chunk261_checked : compactChargeCheck geometryD6Chunk261 priceD6Chunk261 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk261_ledger).1

theorem priceD6Chunk261_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk261) 146932807680000000000000 23813430956100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk261_ledger).2

end Goldbach.DS6.Finite
