import Goldbach.DoubleSieve6Data225GeometryD6Part14
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part30

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk066 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5467479716721094320000000⟩, ⟨0, 5467476397503519120000000⟩)
  | .score2 => (⟨0, 4859980573173934011275896⟩, ⟨0, 4859977622759159855767336⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨6479969556181502307298768, 0⟩, ⟨6479973490067499046024048, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4859977622759159855767336, 0⟩, ⟨4859980573173934011275896, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨911246066250586520000000, 0⟩, ⟨911246619453515720000000, 0⟩)

def priceD6Chunk066_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk059 compactSamplesD6Chunk059_checked ⟨0, by decide⟩]

theorem priceD6Chunk066_ledger : (compactLinkedCheck geometryD6Chunk066 priceD6Chunk066_scores priceD6Chunk066 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk066) 146932807680000000000000 12452352399900) = true := by decide +kernel

theorem priceD6Chunk066_checked : compactChargeCheck geometryD6Chunk066 priceD6Chunk066 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk066_ledger).1

theorem priceD6Chunk066_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk066) 146932807680000000000000 12452352399900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk066_ledger).2

def priceD6Chunk067 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5118739531273910520000000⟩, ⟨0, 5118737897474910480000000⟩)
  | .score2 => (⟨0, 4929155239632259313897604⟩, ⟨0, 4929153666344762978079096⟩)
  | .score3 => (⟨2559368948737455240000000, 0⟩, ⟨2559369765636955260000000, 0⟩)
  | .score4 => (⟨5687484277755279433373120, 0⟩, ⟨5687486093086775567150880, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4929153666344762978079096, 0⟩, ⟨4929155239632259313897604, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨853122982912485080000000, 0⟩, ⟨853123255212318420000000, 0⟩)

def priceD6Chunk067_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk059 compactSamplesD6Chunk059_checked ⟨1, by decide⟩]

theorem priceD6Chunk067_ledger : (compactLinkedCheck geometryD6Chunk067 priceD6Chunk067_scores priceD6Chunk067 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk067) 146932807680000000000000 11929269471300) = true := by decide +kernel

theorem priceD6Chunk067_checked : compactChargeCheck geometryD6Chunk067 priceD6Chunk067 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk067_ledger).1

theorem priceD6Chunk067_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk067) 146932807680000000000000 11929269471300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk067_ledger).2

def priceD6Chunk068 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 93773471621479800000000⟩, ⟨0, 93773420207241600000000⟩)
  | .score2 => (⟨0, 93773446615220700938720⟩, ⟨0, 93773395200996211402240⟩)
  | .score3 => (⟨70330065155431200000000, 0⟩, ⟨70330103716109850000000, 0⟩)
  | .score4 => (⟨100719558152085404956480, 0⟩, ⟨100719613374763033495940, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨93773395200996211402240, 0⟩, ⟨93773446615220700938720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨15628903367873600000000, 0⟩, ⟨15628911936913300000000, 0⟩)

def priceD6Chunk068_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk060 compactSamplesD6Chunk060_checked ⟨0, by decide⟩]

theorem priceD6Chunk068_ledger : (compactLinkedCheck geometryD6Chunk068 priceD6Chunk068_scores priceD6Chunk068 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk068) 146932807680000000000000 225941774850) = true := by decide +kernel

theorem priceD6Chunk068_checked : compactChargeCheck geometryD6Chunk068 priceD6Chunk068 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk068_ledger).1

theorem priceD6Chunk068_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk068) 146932807680000000000000 225941774850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk068_ledger).2

end Goldbach.DS6.Finite
