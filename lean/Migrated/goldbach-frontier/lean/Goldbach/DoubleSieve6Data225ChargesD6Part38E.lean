import Goldbach.DoubleSieve6Data225GeometryD6Part38E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part81

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk190 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6615350503886475200000000⟩, ⟨0, 6615346311545594240000000⟩)
  | .score2 => (⟨0, 4042712965629279954461560⟩, ⟨0, 4042710403643966275681072⟩)
  | .score3 => (⟨2894213928609368585680072, 0⟩, ⟨2894215762758451601419060, 0⟩)
  | .score4 => (⟨4042710320952137381361144, 0⟩, ⟨4042712882937398655880620, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4042710403643966275681072, 0⟩, ⟨4042712965629279954461560, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨82691828894319928, 0⟩, ⟨82691881298580940, 0⟩)
  | .rough => (⟨826918288943199280000000, 0⟩, ⟨826918812985809400000000, 0⟩)

def priceD6Chunk190_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk161 compactSamplesD6Chunk161_checked ⟨1, by decide⟩]

theorem priceD6Chunk190_ledger : (compactLinkedCheck geometryD6Chunk190 priceD6Chunk190_scores priceD6Chunk190 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk190) 146932807680000000000000 12131956230840) = true := by decide +kernel

theorem priceD6Chunk190_checked : compactChargeCheck geometryD6Chunk190 priceD6Chunk190 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk190_ledger).1

theorem priceD6Chunk190_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk190) 146932807680000000000000 12131956230840 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk190_ledger).2

end Goldbach.DS6.Finite
