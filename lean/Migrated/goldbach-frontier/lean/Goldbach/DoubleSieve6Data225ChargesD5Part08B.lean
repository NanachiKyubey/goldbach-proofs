import Goldbach.DoubleSieve6Data225GeometryD5Part08B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part16

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk040 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36966338417033979120000000⟩, ⟨0, 36966117837530644360000000⟩)
  | .score2 => (⟨130598068546974106356311416, 0⟩, ⟨130598179195714602425634012, 0⟩)
  | .score3 => (⟨28879114204133250662170680, 0⟩, ⟨28879133954781406223824284, 0⟩)
  | .score4 => (⟨50987867927892730088274440, 0⟩, ⟨50987917731087561853322468, 0⟩)
  | .residual1 => (⟨86637351276134879600000000, 0⟩, ⟨86637410528085271480000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨57758237072001628937829320, 0⟩, ⟨57758276573303865256175716, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨148439115458942837520000000, 0⟩, ⟨148439255374669700840000000, 0⟩)

def priceD5Chunk040_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk063 compactSamplesD5Chunk063_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk064 compactSamplesD5Chunk064_checked ⟨0, by decide⟩]

theorem priceD5Chunk040_ledger : (compactLinkedCheck geometryD5Chunk040 priceD5Chunk040_scores priceD5Chunk040 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk040) 18139852800000000 3731409234) = true := by decide +kernel

theorem priceD5Chunk040_checked : compactChargeCheck geometryD5Chunk040 priceD5Chunk040 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk040_ledger).1

theorem priceD5Chunk040_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk040) 18139852800000000 3731409234 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk040_ledger).2

end Goldbach.DS6.Finite
