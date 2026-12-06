import Goldbach.DoubleSieve6Data225GeometryD7Part30B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part84

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk149 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 50608463199500000000⟩, ⟨0, 50608460333000000000⟩)
  | .score2 => (⟨0, 85472052512478019740⟩, ⟨0, 85472047671279077160⟩)
  | .score3 => (⟨10121692066600000000, 0⟩, ⟨10121692639900000000, 0⟩)
  | .score4 => (⟨173498622156695555560, 0⟩, ⟨173498631983783697340, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨85472047671279077160, 0⟩, ⟨85472052512478019740, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4048676826640000000, 0⟩, ⟨4048677055960000000, 0⟩)

def priceD7Chunk149_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk167 compactSamplesD7Chunk167_checked ⟨0, by decide⟩]

theorem priceD7Chunk149_ledger : (compactLinkedCheck geometryD7Chunk149 priceD7Chunk149_scores priceD7Chunk149 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk149) 9330821018910720000000000000000 226268945416080) = true := by decide +kernel

theorem priceD7Chunk149_checked : compactChargeCheck geometryD7Chunk149 priceD7Chunk149 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk149_ledger).1

theorem priceD7Chunk149_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk149) 9330821018910720000000000000000 226268945416080 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk149_ledger).2

def priceD7Chunk150 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 106269724464750000000⟩, ⟨0, 106269718535190000000⟩)
  | .score2 => (⟨0, 193422097330618356750⟩, ⟨0, 193422086538194294070⟩)
  | .score3 => (⟨35423239511730000000, 0⟩, ⟨35423241488250000000, 0⟩)
  | .score4 => (⟨436223858243325062394, 0⟩, ⟨436223882583424730850, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨193422086538194294070, 0⟩, ⟨193422097330618356750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨10120925574780000000, 0⟩, ⟨10120926139500000000, 0⟩)

def priceD7Chunk150_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk168 compactSamplesD7Chunk168_checked ⟨0, by decide⟩]

theorem priceD7Chunk150_ledger : (compactLinkedCheck geometryD7Chunk150 priceD7Chunk150_scores priceD7Chunk150 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk150) 9330821018910720000000000000000 565602053895900) = true := by decide +kernel

theorem priceD7Chunk150_checked : compactChargeCheck geometryD7Chunk150 priceD7Chunk150 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk150_ledger).1

theorem priceD7Chunk150_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk150) 9330821018910720000000000000000 565602053895900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk150_ledger).2

end Goldbach.DS6.Finite
