import Goldbach.DoubleSieve6Data225GeometryD6Part29B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part65

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk144 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2821806442225570200000000⟩, ⟨0, 2821804840563247920000000⟩)
  | .score2 => (⟨0, 2090778138129573495996516⟩, ⟨0, 2090776951640847168628088⟩)
  | .score3 => (⟨1412557842918683589830876, 0⟩, ⟨1412558643967548739678706, 0⟩)
  | .score4 => (⟨2287180941242512888152148, 0⟩, ⟨2287182239423261810309098, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2090776951640847168628088, 0⟩, ⟨2090778138129573495996516, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨470300806760541320000000, 0⟩, ⟨470301073704261700000000, 0⟩)

def priceD6Chunk144_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk129 compactSamplesD6Chunk129_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk129 compactSamplesD6Chunk129_checked ⟨1, by decide⟩]

theorem priceD6Chunk144_ledger : (compactLinkedCheck geometryD6Chunk144 priceD6Chunk144_scores priceD6Chunk144 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk144) 146932807680000000000000 6462585102600) = true := by decide +kernel

theorem priceD6Chunk144_checked : compactChargeCheck geometryD6Chunk144 priceD6Chunk144 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk144_ledger).1

theorem priceD6Chunk144_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk144) 146932807680000000000000 6462585102600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk144_ledger).2

def priceD6Chunk145 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2328115839069716040000000⟩, ⟨0, 2328113704390202760000000⟩)
  | .score2 => (⟨0, 1810756194625907369624968⟩, ⟨0, 1810754534320141073505992⟩)
  | .score3 => (⟨1552075764124906766829954, 0⟩, ⟨1552077187244546708838066, 0⟩)
  | .score4 => (⟨1810754495518246000335946, 0⟩, ⟨1810756155823976718463034, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1810754534320141073505992, 0⟩, ⟨1810756194625907369624968, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨38801895073170046, 0⟩, ⟨38801930651161934, 0⟩)
  | .rough => (⟨388018950731700460000000, 0⟩, ⟨388019306511619340000000, 0⟩)

def priceD6Chunk145_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk130 compactSamplesD6Chunk130_checked ⟨0, by decide⟩]

theorem priceD6Chunk145_ledger : (compactLinkedCheck geometryD6Chunk145 priceD6Chunk145_scores priceD6Chunk145 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk145) 146932807680000000000000 5408725503600) = true := by decide +kernel

theorem priceD6Chunk145_checked : compactChargeCheck geometryD6Chunk145 priceD6Chunk145 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk145_ledger).1

theorem priceD6Chunk145_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk145) 146932807680000000000000 5408725503600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk145_ledger).2

end Goldbach.DS6.Finite
