import Goldbach.DoubleSieve6Data225GeometryD6Part37
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part79

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk181 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 551604804558665120000000⟩, ⟨0, 551604363976911360000000⟩)
  | .score2 => (⟨0, 321769368198340484244728⟩, ⟨0, 321769111192398230899584⟩)
  | .score3 => (⟨114917571231820166859072, 0⟩, ⟨114917663019681862011124, 0⟩)
  | .score4 => (⟨337091446208912430141216, 0⟩, ⟨337091715453230001265122, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨321769111192398230899584, 0⟩, ⟨321769368198340484244728, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨68950545497113920000000, 0⟩, ⟨68950600569833140000000, 0⟩)

def priceD6Chunk181_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk157 compactSamplesD6Chunk157_checked ⟨0, by decide⟩]

theorem priceD6Chunk181_ledger : (compactLinkedCheck geometryD6Chunk181 priceD6Chunk181_scores priceD6Chunk181 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk181) 146932807680000000000000 1003743367560) = true := by decide +kernel

theorem priceD6Chunk181_checked : compactChargeCheck geometryD6Chunk181 priceD6Chunk181 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk181_ledger).1

theorem priceD6Chunk181_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk181) 146932807680000000000000 1003743367560 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk181_ledger).2

end Goldbach.DS6.Finite
