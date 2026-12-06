import Goldbach.DoubleSieve6Data225GeometryD6Part34B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part75
import Goldbach.DoubleSieve6Data225SamplesD6Part76

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk169 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3259529535372899460000000⟩, ⟨0, 3259526474891265320000000⟩)
  | .score2 => (⟨0, 2069541889540190770671540⟩, ⟨0, 2069539946377879987516680⟩)
  | .score3 => (⟨465646639270180760000000, 0⟩, ⟨465647076481842780000000, 0⟩)
  | .score4 => (⟨2574914299664666540471828, 0⟩, ⟨2574916717340357875685634, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2069539946377879987516680, 0⟩, ⟨2069541889540190770671540, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨465646639270180760000000, 0⟩, ⟨465647076481842780000000, 0⟩)

def priceD6Chunk169_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk150 compactSamplesD6Chunk150_checked ⟨1, by decide⟩]

theorem priceD6Chunk169_ledger : (compactLinkedCheck geometryD6Chunk169 priceD6Chunk169_scores priceD6Chunk169 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk169) 146932807680000000000000 6507306636300) = true := by decide +kernel

theorem priceD6Chunk169_checked : compactChargeCheck geometryD6Chunk169 priceD6Chunk169 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk169_ledger).1

theorem priceD6Chunk169_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk169) 146932807680000000000000 6507306636300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk169_ledger).2

def priceD6Chunk170 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9636843374088174580000000⟩, ⟨0, 9636840051385136240000000⟩)
  | .score2 => (⟨0, 6118628725151795556408420⟩, ⟨0, 6118626615499758437987760⟩)
  | .score3 => (⟨2294485634740841472522512, 0⟩, ⟨2294486425860580861065004, 0⟩)
  | .score4 => (⟨7000910848437950049276888, 0⟩, ⟨7000913262294320313378546, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨6118626615499758437987760, 0⟩, ⟨6118628725151795556408420, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1376691435912162320000000, 0⟩, ⟨1376691910584024940000000, 0⟩)

def priceD6Chunk170_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk151 compactSamplesD6Chunk151_checked ⟨0, by decide⟩]

theorem priceD6Chunk170_ledger : (compactLinkedCheck geometryD6Chunk170 priceD6Chunk170_scores priceD6Chunk170 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk170) 146932807680000000000000 19320996490200) = true := by decide +kernel

theorem priceD6Chunk170_checked : compactChargeCheck geometryD6Chunk170 priceD6Chunk170 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk170_ledger).1

theorem priceD6Chunk170_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk170) 146932807680000000000000 19320996490200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk170_ledger).2

end Goldbach.DS6.Finite
