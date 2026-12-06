import Goldbach.DoubleSieve6Data225GeometryD6Part28B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part62
import Goldbach.DoubleSieve6Data225SamplesD6Part63

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk139 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1607975818061188200000000⟩, ⟨0, 1607974938460693700000000⟩)
  | .score2 => (⟨0, 1358124612766060001500408⟩, ⟨0, 1358123869982232328895984⟩)
  | .score3 => (⟨965621402360608594212838, 0⟩, ⟨965621930151868583751992, 0⟩)
  | .score4 => (⟨1627149375209728306883198, 0⟩, ⟨1627150265282590372278220, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1358123869982232328895984, 0⟩, ⟨1358124612766060001500408, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨321594987692138740000000, 0⟩, ⟨321595163612237640000000, 0⟩)

def priceD6Chunk139_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk123 compactSamplesD6Chunk123_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk124 compactSamplesD6Chunk124_checked ⟨0, by decide⟩]

theorem priceD6Chunk139_ledger : (compactLinkedCheck geometryD6Chunk139 priceD6Chunk139_scores priceD6Chunk139 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk139) 146932807680000000000000 4346176841550) = true := by decide +kernel

theorem priceD6Chunk139_checked : compactChargeCheck geometryD6Chunk139 priceD6Chunk139 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk139_ledger).1

theorem priceD6Chunk139_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk139) 146932807680000000000000 4346176841550 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk139_ledger).2

def priceD6Chunk140 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1186539978103499000000000⟩, ⟨0, 1186539342499393200000000⟩)
  | .score2 => (⟨0, 1054840263632423354630016⟩, ⟨0, 1054839698647603071729344⟩)
  | .score3 => (⟨949646661276200206014400, 0⟩, ⟨949647169770201707802096, 0⟩)
  | .score4 => (⟨1154066464941348544849880, 0⟩, ⟨1154067083142228198356668, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1054839698647603071729344, 0⟩, ⟨1054840263632423354630016, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨237307868499878640000000, 0⟩, ⟨237307995620699800000000, 0⟩)

def priceD6Chunk140_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk124 compactSamplesD6Chunk124_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk125 compactSamplesD6Chunk125_checked ⟨0, by decide⟩]

theorem priceD6Chunk140_ledger : (compactLinkedCheck geometryD6Chunk140 priceD6Chunk140_scores priceD6Chunk140 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk140) 146932807680000000000000 3239981614350) = true := by decide +kernel

theorem priceD6Chunk140_checked : compactChargeCheck geometryD6Chunk140 priceD6Chunk140 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk140_ledger).1

theorem priceD6Chunk140_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk140) 146932807680000000000000 3239981614350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk140_ledger).2

end Goldbach.DS6.Finite
