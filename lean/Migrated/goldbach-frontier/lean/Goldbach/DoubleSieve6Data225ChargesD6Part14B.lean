import Goldbach.DoubleSieve6Data225GeometryD6Part14B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part30
import Goldbach.DoubleSieve6Data225SamplesD6Part31

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk069 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 341988058892498160000000⟩, ⟨0, 341987871380634720000000⟩)
  | .score2 => (⟨0, 341987967695682455333824⟩, ⟨0, 341987780183869018497408⟩)
  | .score3 => (⟨256490903535476040000000, 0⟩, ⟨256491044169373620000000, 0⟩)
  | .score4 => (⟨367320155569731016683216, 0⟩, ⟨367320356971279474787848, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨341987780183869018497408, 0⟩, ⟨341987967695682455333824, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨56997978563439120000000, 0⟩, ⟨56998009815416360000000, 0⟩)

def priceD6Chunk069_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk060 compactSamplesD6Chunk060_checked ⟨1, by decide⟩]

theorem priceD6Chunk069_ledger : (compactLinkedCheck geometryD6Chunk069 priceD6Chunk069_scores priceD6Chunk069 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk069) 146932807680000000000000 822708807300) = true := by decide +kernel

theorem priceD6Chunk069_checked : compactChargeCheck geometryD6Chunk069 priceD6Chunk069 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk069_ledger).1

theorem priceD6Chunk069_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk069) 146932807680000000000000 822708807300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk069_ledger).2

def priceD6Chunk070 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 139481417772980640000000⟩, ⟨0, 139481391438136800000000⟩)
  | .score2 => (⟨0, 139481380577935900538496⟩, ⟨0, 139481354243099083163520⟩)
  | .score3 => (⟨104611043578602600000000, 0⟩, ⟨104611063329735480000000, 0⟩)
  | .score4 => (⟨149813284884348484673040, 0⟩, ⟨149813313169909891167792, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨139481354243099083163520, 0⟩, ⟨139481380577935900538496, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨23246898573022800000000, 0⟩, ⟨23246902962163440000000, 0⟩)

def priceD6Chunk070_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk061 compactSamplesD6Chunk061_checked ⟨0, by decide⟩]

theorem priceD6Chunk070_ledger : (compactLinkedCheck geometryD6Chunk070 priceD6Chunk070_scores priceD6Chunk070 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk070) 146932807680000000000000 335018064300) = true := by decide +kernel

theorem priceD6Chunk070_checked : compactChargeCheck geometryD6Chunk070 priceD6Chunk070 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk070_ledger).1

theorem priceD6Chunk070_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk070) 146932807680000000000000 335018064300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk070_ledger).2

end Goldbach.DS6.Finite
