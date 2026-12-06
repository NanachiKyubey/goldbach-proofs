import Goldbach.DoubleSieve6Data225GeometryD6Part47C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part101

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk235 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4294669861719599270000000⟩, ⟨0, 4294668827135640290000000⟩)
  | .score2 => (⟨0, 1796462525229475341972404⟩, ⟨0, 1796462092462494094446908⟩)
  | .score3 => (⟨1768392945416585363279052, 0⟩, ⟨1768393371421720600127076, 0⟩)
  | .score4 => (⟨1835760080623831670716998, 0⟩, ⟨1835760522857682148069074, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1796462092462494094446908, 0⟩, ⟨1796462525229475341972404, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨505255156133604740000000, 0⟩, ⟨505255277849364620000000, 0⟩)

def priceD6Chunk235_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk202 compactSamplesD6Chunk202_checked ⟨0, by decide⟩]

theorem priceD6Chunk235_ledger : (compactLinkedCheck geometryD6Chunk235 priceD6Chunk235_scores priceD6Chunk235 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk235) 146932807680000000000000 7375753647000) = true := by decide +kernel

theorem priceD6Chunk235_checked : compactChargeCheck geometryD6Chunk235 priceD6Chunk235 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk235_ledger).1

theorem priceD6Chunk235_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk235) 146932807680000000000000 7375753647000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk235_ledger).2

end Goldbach.DS6.Finite
