import Goldbach.DoubleSieve6Data225GeometryD6Part44B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part93
import Goldbach.DoubleSieve6Data225SamplesD6Part94
import Goldbach.DoubleSieve6Data225SamplesD6Part95

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk219 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1156372269458327160000000⟩, ⟨0, 1156371689335198960000000⟩)
  | .score2 => (⟨0, 799526818851346750275822⟩, ⟨0, 799526424132959423450742⟩)
  | .score3 => (⟨758054136090368643773992, 0⟩, ⟨758054508612084624068402, 0⟩)
  | .score4 => (⟨1728135168074239723699108, 0⟩, ⟨1728136021515641922964226, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨799526424132959423450742, 0⟩, ⟨799526818851346750275822, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨248554285362260080000000, 0⟩, ⟨248554407759315980000000, 0⟩)

def priceD6Chunk219_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk185 compactSamplesD6Chunk185_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk186 compactSamplesD6Chunk186_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk186 compactSamplesD6Chunk186_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk187 compactSamplesD6Chunk187_checked ⟨0, by decide⟩]

theorem priceD6Chunk219_ledger : (compactLinkedCheck geometryD6Chunk219 priceD6Chunk219_scores priceD6Chunk219 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk219) 146932807680000000000000 3265847553600) = true := by decide +kernel

theorem priceD6Chunk219_checked : compactChargeCheck geometryD6Chunk219 priceD6Chunk219 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk219_ledger).1

theorem priceD6Chunk219_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk219) 146932807680000000000000 3265847553600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk219_ledger).2

def priceD6Chunk220 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 947952222372337120000000⟩, ⟨0, 947951692680926220000000⟩)
  | .score2 => (⟨0, 459248789168737687204320⟩, ⟨0, 459248510742523650486210⟩)
  | .score3 => (⟨300365693795542023572560, 0⟩, ⟨300365882936825944126470, 0⟩)
  | .score4 => (⟨1179470150144813485199948, 0⟩, ⟨1179470842355017105592298, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨459248510742523650486210, 0⟩, ⟨459248789168737687204320, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨172265334164274400000000, 0⟩, ⟨172265435958735300000000, 0⟩)

def priceD6Chunk220_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk187 compactSamplesD6Chunk187_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk188 compactSamplesD6Chunk188_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk188 compactSamplesD6Chunk188_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk189 compactSamplesD6Chunk189_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk189 compactSamplesD6Chunk189_checked ⟨1, by decide⟩]

theorem priceD6Chunk220_ledger : (compactLinkedCheck geometryD6Chunk220 priceD6Chunk220_scores priceD6Chunk220 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk220) 146932807680000000000000 2246744206800) = true := by decide +kernel

theorem priceD6Chunk220_checked : compactChargeCheck geometryD6Chunk220 priceD6Chunk220 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk220_ledger).1

theorem priceD6Chunk220_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk220) 146932807680000000000000 2246744206800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk220_ledger).2

end Goldbach.DS6.Finite
