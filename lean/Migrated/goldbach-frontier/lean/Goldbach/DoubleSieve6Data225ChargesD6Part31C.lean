import Goldbach.DoubleSieve6Data225GeometryD6Part31C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part68
import Goldbach.DoubleSieve6Data225SamplesD6Part69

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk154 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 806705972012821800000000⟩, ⟨0, 806705795800676760000000⟩)
  | .score2 => (⟨0, 564636482356948759590780⟩, ⟨0, 564636358542616051941288⟩)
  | .score3 => (⟨165836847120771532578788, 0⟩, ⟨165836885442919019855602, 0⟩)
  | .score4 => (⟨742523621725412736202042, 0⟩, ⟨742523783531905829593582, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨564636358542616051941288, 0⟩, ⟨564636482356948759590780, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨134450965966779460000000, 0⟩, ⟨134450995335470300000000, 0⟩)

def priceD6Chunk154_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk135 compactSamplesD6Chunk135_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk136 compactSamplesD6Chunk136_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk136 compactSamplesD6Chunk136_checked ⟨1, by decide⟩]

theorem priceD6Chunk154_ledger : (compactLinkedCheck geometryD6Chunk154 priceD6Chunk154_scores priceD6Chunk154 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk154) 146932807680000000000000 1860701421600) = true := by decide +kernel

theorem priceD6Chunk154_checked : compactChargeCheck geometryD6Chunk154 priceD6Chunk154 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk154_ledger).1

theorem priceD6Chunk154_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk154) 146932807680000000000000 1860701421600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk154_ledger).2

def priceD6Chunk155 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1251153151652269800000000⟩, ⟨0, 1251152850461961960000000⟩)
  | .score2 => (⟨0, 865045733969807113517060⟩, ⟨0, 865045528241111760333868⟩)
  | .score3 => (⟨139247653334375360000000, 0⟩, ⟨139247675542899400000000, 0⟩)
  | .score4 => (⟨1207664406289059814265754, 0⟩, ⟨1207664699232501869617410, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨865045528241111760333868, 0⟩, ⟨865045733969807113517060, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨208525475076993660000000, 0⟩, ⟨208525525275378300000000, 0⟩)

def priceD6Chunk155_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk137 compactSamplesD6Chunk137_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk137 compactSamplesD6Chunk137_checked ⟨1, by decide⟩]

theorem priceD6Chunk155_ledger : (compactLinkedCheck geometryD6Chunk155 priceD6Chunk155_scores priceD6Chunk155 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk155) 146932807680000000000000 2863871043300) = true := by decide +kernel

theorem priceD6Chunk155_checked : compactChargeCheck geometryD6Chunk155 priceD6Chunk155 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk155_ledger).1

theorem priceD6Chunk155_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk155) 146932807680000000000000 2863871043300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk155_ledger).2

end Goldbach.DS6.Finite
