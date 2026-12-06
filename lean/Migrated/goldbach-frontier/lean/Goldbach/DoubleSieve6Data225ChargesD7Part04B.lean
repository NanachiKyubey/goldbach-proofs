import Goldbach.DoubleSieve6Data225GeometryD7Part04B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part14

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk019 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 327081927769680000000⟩, ⟨0, 327081794267880000000⟩)
  | .score2 => (⟨0, 1175071835279448268140⟩, ⟨0, 1175071355661982977990⟩)
  | .score3 => (⟨572393139968790000000, 0⟩, ⟨572393373596940000000, 0⟩)
  | .score4 => (⟨2798365915116195140934, 0⟩, ⟨2798367057298038562924, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1175071355661982977990, 0⟩, ⟨1175071835279448268140, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨54513632377980000000, 0⟩, ⟨54513654628280000000, 0⟩)

def priceD7Chunk019_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk027 compactSamplesD7Chunk027_checked ⟨0, by decide⟩]

theorem priceD7Chunk019_ledger : (compactLinkedCheck geometryD7Chunk019 priceD7Chunk019_scores priceD7Chunk019 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk019) 9330821018910720000000000000000 3071990848289580) = true := by decide +kernel

theorem priceD7Chunk019_checked : compactChargeCheck geometryD7Chunk019 priceD7Chunk019 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk019_ledger).1

theorem priceD7Chunk019_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk019) 9330821018910720000000000000000 3071990848289580 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk019_ledger).2

def priceD7Chunk020 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 437125356740880000000⟩, ⟨0, 437125317832320000000⟩)
  | .score2 => (⟨0, 2137056747144198563610⟩, ⟨0, 2137056556924621073040⟩)
  | .score3 => (⟨1311375953496960000000, 0⟩, ⟨1311376070222640000000, 0⟩)
  | .score4 => (⟨5634058553176533782640, 0⟩, ⟨5634059054664542637510, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2137056556924621073040, 0⟩, ⟨2137056747144198563610, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨109281329458080000000, 0⟩, ⟨109281339185220000000, 0⟩)

def priceD7Chunk020_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk028 compactSamplesD7Chunk028_checked ⟨0, by decide⟩]

theorem priceD7Chunk020_ledger : (compactLinkedCheck geometryD7Chunk020 priceD7Chunk020_scores priceD7Chunk020 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk020) 9330821018910720000000000000000 6143981696579160) = true := by decide +kernel

theorem priceD7Chunk020_checked : compactChargeCheck geometryD7Chunk020 priceD7Chunk020 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk020_ledger).1

theorem priceD7Chunk020_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk020) 9330821018910720000000000000000 6143981696579160 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk020_ledger).2

end Goldbach.DS6.Finite
