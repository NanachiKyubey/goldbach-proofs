import Goldbach.DoubleSieve6Data225GeometryD6Part28
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part60
import Goldbach.DoubleSieve6Data225SamplesD6Part61
import Goldbach.DoubleSieve6Data225SamplesD6Part62

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk136 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7912390817491447680000000⟩, ⟨0, 7912383261897859680000000⟩)
  | .score2 => (⟨0, 3930198068220654591823848⟩, ⟨0, 3930194257038464801328128⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨10077284236366313282126648, 0⟩, ⟨10077293920781741879459200, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3956189784726168730499408, 0⟩, ⟨3956193562521199758662208, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1335441917325146760000000, 0⟩, ⟨1335443198053898320000000, 0⟩)

def priceD6Chunk136_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk119 compactSamplesD6Chunk119_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk120 compactSamplesD6Chunk120_checked ⟨0, by decide⟩]

theorem priceD6Chunk136_ledger : (compactLinkedCheck geometryD6Chunk136 priceD6Chunk136_scores priceD6Chunk136 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk136) 146932807680000000000000 16999627895100) = true := by decide +kernel

theorem priceD6Chunk136_checked : compactChargeCheck geometryD6Chunk136 priceD6Chunk136 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk136_ledger).1

theorem priceD6Chunk136_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk136) 146932807680000000000000 16999627895100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk136_ledger).2

def priceD6Chunk137 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 249647758466897760000000⟩, ⟨0, 249647711354863340000000⟩)
  | .score2 => (⟨0, 314195879444285975148700⟩, ⟨0, 314195817760432943120864⟩)
  | .score3 => (⟨402310046699620509687062, 0⟩, ⟨402310128354845926839684, 0⟩)
  | .score4 => (⟨331685070685074961668086, 0⟩, ⟨331685135101298428081008, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨314195817760432943120864, 0⟩, ⟨314195879444285975148700, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨2751551305765418, 0⟩, ⟨2751552005951488, 0⟩)
  | .rough => (⟨69290806103129380000000, 0⟩, ⟨69290819631603160000000, 0⟩)

def priceD6Chunk137_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk120 compactSamplesD6Chunk120_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk121 compactSamplesD6Chunk121_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk121 compactSamplesD6Chunk121_checked ⟨1, by decide⟩]

theorem priceD6Chunk137_ledger : (compactLinkedCheck geometryD6Chunk137 priceD6Chunk137_scores priceD6Chunk137 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk137) 146932807680000000000000 936143419500) = true := by decide +kernel

theorem priceD6Chunk137_checked : compactChargeCheck geometryD6Chunk137 priceD6Chunk137 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk137_ledger).1

theorem priceD6Chunk137_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk137) 146932807680000000000000 936143419500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk137_ledger).2

def priceD6Chunk138 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 173974411860319520000000⟩, ⟨0, 173974370449521740000000⟩)
  | .score2 => (⟨0, 200105978344751251211160⟩, ⟨0, 200105930131031867329432⟩)
  | .score3 => (⟨253055183960338339150480, 0⟩, ⟨253055245789409407551430, 0⟩)
  | .score4 => (⟨202109757911876470174058, 0⟩, ⟨202109806192270250474038, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨200105930131031867329432, 0⟩, ⟨200105978344751251211160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨4112952103262636, 0⟩, ⟨4112953130666378, 0⟩)
  | .rough => (⟨43020778296429620000000, 0⟩, ⟨43020788633396660000000, 0⟩)

def priceD6Chunk138_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk122 compactSamplesD6Chunk122_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk122 compactSamplesD6Chunk122_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk123 compactSamplesD6Chunk123_checked ⟨0, by decide⟩]

theorem priceD6Chunk138_ledger : (compactLinkedCheck geometryD6Chunk138 priceD6Chunk138_scores priceD6Chunk138 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk138) 146932807680000000000000 587753240850) = true := by decide +kernel

theorem priceD6Chunk138_checked : compactChargeCheck geometryD6Chunk138 priceD6Chunk138 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk138_ledger).1

theorem priceD6Chunk138_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk138) 146932807680000000000000 587753240850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk138_ledger).2

end Goldbach.DS6.Finite
