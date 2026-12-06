import Goldbach.DoubleSieve6Data225GeometryD7Part42B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part114
import Goldbach.DoubleSieve6Data225SamplesD7Part115

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk209 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 26341937598464800000000⟩, ⟨0, 26341910713934800000000⟩)
  | .score2 => (⟨0, 5853739617649725860240⟩, ⟨0, 5853733643334519371240⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨238833277268966592048520, 0⟩, ⟨238833521021991096045520, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5853733643334519371240, 0⟩, ⟨5853739617649725860240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5268382142786960000000, 0⟩, ⟨5268387519692960000000, 0⟩)

def priceD7Chunk209_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk228 compactSamplesD7Chunk228_checked ⟨0, by decide⟩]

theorem priceD7Chunk209_ledger : (compactLinkedCheck geometryD7Chunk209 priceD7Chunk209_scores priceD7Chunk209 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk209) 9330821018910720000000000000000 284731803153990360) = true := by decide +kernel

theorem priceD7Chunk209_checked : compactChargeCheck geometryD7Chunk209 priceD7Chunk209 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk209_ledger).1

theorem priceD7Chunk209_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk209) 9330821018910720000000000000000 284731803153990360 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk209_ledger).2

def priceD7Chunk210 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 255198416861040000000⟩, ⟨0, 255198400819320000000⟩)
  | .score2 => (⟨0, 290362168948533031512⟩, ⟨0, 290362150715244522456⟩)
  | .score3 => (⟨40837531385453911680, 0⟩, ⟨40837533917993719800, 0⟩)
  | .score4 => (⟨642300724626085331532, 0⟩, ⟨642300764862941565384, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨290362150715244522456, 0⟩, ⟨290362168948533031512, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨18374916529920000000, 0⟩, ⟨18374917681200000000, 0⟩)

def priceD7Chunk210_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk229 compactSamplesD7Chunk229_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk230 compactSamplesD7Chunk230_checked ⟨0, by decide⟩]

theorem priceD7Chunk210_ledger : (compactLinkedCheck geometryD7Chunk210 priceD7Chunk210_scores priceD7Chunk210 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk210) 9330821018910720000000000000000 1018336811732100) = true := by decide +kernel

theorem priceD7Chunk210_checked : compactChargeCheck geometryD7Chunk210 priceD7Chunk210 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk210_ledger).1

theorem priceD7Chunk210_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk210) 9330821018910720000000000000000 1018336811732100 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk210_ledger).2

end Goldbach.DS6.Finite
