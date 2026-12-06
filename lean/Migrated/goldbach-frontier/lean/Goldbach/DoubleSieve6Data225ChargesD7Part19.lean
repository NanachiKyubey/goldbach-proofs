import Goldbach.DoubleSieve6Data225GeometryD7Part19
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part51
import Goldbach.DoubleSieve6Data225SamplesD7Part52

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk091 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨9655215664260000000, 0⟩, ⟨9655216432980000000, 0⟩)
  | .score2 => (⟨0, 74380894053153503660⟩, ⟨0, 74380888131164983420⟩)
  | .score3 => (⟨99770561864020000000, 0⟩, ⟨99770569807460000000, 0⟩)
  | .score4 => (⟨337574882371076285412, 0⟩, ⟨337574909247799975476, 0⟩)
  | .residual1 => (⟨9655215664260000000, 0⟩, ⟨9655216432980000000, 0⟩)
  | .residual2 => (⟨74380888131164983420, 0⟩, ⟨74380894053153503660, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6436810442840000000, 0⟩, ⟨6436810955320000000, 0⟩)

def priceD7Chunk091_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk101 compactSamplesD7Chunk101_checked ⟨0, by decide⟩]

theorem priceD7Chunk091_ledger : (compactLinkedCheck geometryD7Chunk091 priceD7Chunk091_scores priceD7Chunk091 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk091) 9330821018910720000000000000000 358604928108000) = true := by decide +kernel

theorem priceD7Chunk091_checked : compactChargeCheck geometryD7Chunk091 priceD7Chunk091 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk091_ledger).1

theorem priceD7Chunk091_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk091) 9330821018910720000000000000000 358604928108000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk091_ledger).2

def priceD7Chunk092 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨404324054411410000000, 0⟩, ⟨404324334734320000000, 0⟩)
  | .score2 => (⟨0, 1103869028266485383760⟩, ⟨0, 1103868262940850294630⟩)
  | .score3 => (⟨1963859692855420000000, 0⟩, ⟨1963861054423840000000, 0⟩)
  | .score4 => (⟨6084113168106582900190, 0⟩, ⟨6084117386298128628880, 0⟩)
  | .residual1 => (⟨404324054411410000000, 0⟩, ⟨404324334734320000000, 0⟩)
  | .residual2 => (⟨1103868262940850294630, 0⟩, ⟨1103869028266485383760, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨115521158403260000000, 0⟩, ⟨115521238495520000000, 0⟩)

def priceD7Chunk092_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk102 compactSamplesD7Chunk102_checked ⟨0, by decide⟩]

theorem priceD7Chunk092_ledger : (compactLinkedCheck geometryD7Chunk092 priceD7Chunk092_scores priceD7Chunk092 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk092) 9330821018910720000000000000000 6445605164796000) = true := by decide +kernel

theorem priceD7Chunk092_checked : compactChargeCheck geometryD7Chunk092 priceD7Chunk092 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk092_ledger).1

theorem priceD7Chunk092_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk092) 9330821018910720000000000000000 6445605164796000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk092_ledger).2

def priceD7Chunk093 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨52625700000000, 0⟩, ⟨52625790000000, 0⟩)
  | .score2 => (⟨0, 405413315964930⟩, ⟨0, 405412622631900⟩)
  | .score3 => (⟨543798900000000, 0⟩, ⟨543799830000000, 0⟩)
  | .score4 => (⟨1839950044094340, 0⟩, ⟨1839953190760398, 0⟩)
  | .residual1 => (⟨52625700000000, 0⟩, ⟨52625790000000, 0⟩)
  | .residual2 => (⟨405412622631900, 0⟩, ⟨405413315964930, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35083800000000, 0⟩, ⟨35083860000000, 0⟩)

def priceD7Chunk093_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk103 compactSamplesD7Chunk103_checked ⟨0, by decide⟩]

theorem priceD7Chunk093_ledger : (compactLinkedCheck geometryD7Chunk093 priceD7Chunk093_scores priceD7Chunk093 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk093) 9330821018910720000000000000000 1968750000) = true := by decide +kernel

theorem priceD7Chunk093_checked : compactChargeCheck geometryD7Chunk093 priceD7Chunk093 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk093_ledger).1

theorem priceD7Chunk093_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk093) 9330821018910720000000000000000 1968750000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk093_ledger).2

def priceD7Chunk094 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨7515775301370000000, 0⟩, ⟨7515775817130000000, 0⟩)
  | .score2 => (⟨0, 20519250104932708590⟩, ⟨0, 20519248696826786910⟩)
  | .score3 => (⟨36505194320940000000, 0⟩, ⟨36505196826060000000, 0⟩)
  | .score4 => (⟨113094501750982219830, 0⟩, ⟨113094509511940721670, 0⟩)
  | .residual1 => (⟨7515775301370000000, 0⟩, ⟨7515775817130000000, 0⟩)
  | .residual2 => (⟨20519248696826786910, 0⟩, ⟨20519250104932708590, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2147364371820000000, 0⟩, ⟨2147364519180000000, 0⟩)

def priceD7Chunk094_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk104 compactSamplesD7Chunk104_checked ⟨0, by decide⟩]

theorem priceD7Chunk094_ledger : (compactLinkedCheck geometryD7Chunk094 priceD7Chunk094_scores priceD7Chunk094 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk094) 9330821018910720000000000000000 119536944786000) = true := by decide +kernel

theorem priceD7Chunk094_checked : compactChargeCheck geometryD7Chunk094 priceD7Chunk094 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk094_ledger).1

theorem priceD7Chunk094_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk094) 9330821018910720000000000000000 119536944786000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk094_ledger).2

end Goldbach.DS6.Finite
