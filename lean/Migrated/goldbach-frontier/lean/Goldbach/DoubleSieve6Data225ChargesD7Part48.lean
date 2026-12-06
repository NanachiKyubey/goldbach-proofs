import Goldbach.DoubleSieve6Data225GeometryD7Part48
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part139
import Goldbach.DoubleSieve6Data225SamplesD7Part140
import Goldbach.DoubleSieve6Data225SamplesD7Part141

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk236 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 111668851235180000000⟩, ⟨0, 111668831646460000000⟩)
  | .score2 => (⟨0, 471490200223843858686⟩, ⟨0, 471490117516003554342⟩)
  | .score3 => (⟨856127690678054725590, 0⟩, ⟨856127840858238127470, 0⟩)
  | .score4 => (⟨4109589541845677888614, 0⟩, ⟨4109590262741541696062, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨471490117516003554342, 0⟩, ⟨471490200223843858686, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨111668831646460000000, 0⟩, ⟨111668851235180000000, 0⟩)

def priceD7Chunk236_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk277 compactSamplesD7Chunk277_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk278 compactSamplesD7Chunk278_checked ⟨0, by decide⟩]

theorem priceD7Chunk236_ledger : (compactLinkedCheck geometryD7Chunk236 priceD7Chunk236_scores priceD7Chunk236 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk236) 9330821018910720000000000000000 6110020870392600) = true := by decide +kernel

theorem priceD7Chunk236_checked : compactChargeCheck geometryD7Chunk236 priceD7Chunk236 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk236_ledger).1

theorem priceD7Chunk236_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk236) 9330821018910720000000000000000 6110020870392600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk236_ledger).2

def priceD7Chunk237 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨62208941890140000000, 0⟩, ⟨62208944164580000000, 0⟩)
  | .score2 => (⟨0, 80150397542634135474⟩, ⟨0, 80150394081467753150⟩)
  | .score3 => (⟨335857509103523448070, 0⟩, ⟨335857522641336528330, 0⟩)
  | .score4 => (⟨1385655494397664450410, 0⟩, ⟨1385655550749004035958, 0⟩)
  | .residual1 => (⟨62208941890140000000, 0⟩, ⟨62208944164580000000, 0⟩)
  | .residual2 => (⟨80150394081467753150, 0⟩, ⟨80150397542634135474, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨37316699311580000000, 0⟩, ⟨37316700830020000000, 0⟩)

def priceD7Chunk237_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk279 compactSamplesD7Chunk279_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk280 compactSamplesD7Chunk280_checked ⟨0, by decide⟩]

theorem priceD7Chunk237_ledger : (compactLinkedCheck geometryD7Chunk237 priceD7Chunk237_scores priceD7Chunk237 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk237) 9330821018910720000000000000000 2036673623464200) = true := by decide +kernel

theorem priceD7Chunk237_checked : compactChargeCheck geometryD7Chunk237 priceD7Chunk237 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk237_ledger).1

theorem priceD7Chunk237_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk237) 9330821018910720000000000000000 2036673623464200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk237_ledger).2

def priceD7Chunk238 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2160630463245720000000⟩, ⟨0, 2160628737641580000000⟩)
  | .score2 => (⟨0, 3040884061691759477748⟩, ⟨0, 3040881633066311777322⟩)
  | .score3 => (⟨4081187495510276797690, 0⟩, ⟨4081190754984667597460, 0⟩)
  | .score4 => (⟨26504851094393827191274, 0⟩, ⟨26504872262713947052916, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3040881633066311777322, 0⟩, ⟨3040884061691759477748, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨720209579213860000000, 0⟩, ⟨720210154415240000000, 0⟩)

def priceD7Chunk238_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk281 compactSamplesD7Chunk281_checked ⟨0, by decide⟩]

theorem priceD7Chunk238_ledger : (compactLinkedCheck geometryD7Chunk238 priceD7Chunk238_scores priceD7Chunk238 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk238) 9330821018910720000000000000000 39558363582402000) = true := by decide +kernel

theorem priceD7Chunk238_checked : compactChargeCheck geometryD7Chunk238 priceD7Chunk238 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk238_ledger).1

theorem priceD7Chunk238_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk238) 9330821018910720000000000000000 39558363582402000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk238_ledger).2

end Goldbach.DS6.Finite
