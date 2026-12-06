import Goldbach.DoubleSieve6Data225GeometryD7Part32E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part90

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk160 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 213166221720300000000⟩, ⟨0, 213166143892450000000⟩)
  | .score2 => (⟨0, 1023197463504943165836⟩, ⟨0, 1023197089931409482194⟩)
  | .score3 => (⟨724764889234330000000, 0⟩, ⟨724765153849020000000, 0⟩)
  | .score4 => (⟨3755276188175965939934, 0⟩, ⟨3755277559242996309396, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1023197089931409482194, 0⟩, ⟨1023197463504943165836, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨85266457556980000000, 0⟩, ⟨85266488688120000000, 0⟩)

def priceD7Chunk160_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk179 compactSamplesD7Chunk179_checked ⟨0, by decide⟩]

theorem priceD7Chunk160_ledger : (compactLinkedCheck geometryD7Chunk160 priceD7Chunk160_scores priceD7Chunk160 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk160) 9330821018910720000000000000000 4751394739018200) = true := by decide +kernel

theorem priceD7Chunk160_checked : compactChargeCheck geometryD7Chunk160 priceD7Chunk160 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk160_ledger).1

theorem priceD7Chunk160_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk160) 9330821018910720000000000000000 4751394739018200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk160_ledger).2

end Goldbach.DS6.Finite
