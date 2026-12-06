import Goldbach.DoubleSieve6Data225GeometryD6Part31
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part67

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk151 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36268129151611650000000⟩, ⟨0, 36268107631463400000000⟩)
  | .score2 => (⟨0, 23641439950784918050428⟩, ⟨0, 23641425922840701309488⟩)
  | .score3 => (⟨16119158786125477193496, 0⟩, ⟨16119168350635714881726, 0⟩)
  | .score4 => (⟨25790646417319422481304, 0⟩, ⟨25790661720531269204574, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨23641425922840701309488, 0⟩, ⟨23641439950784918050428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4835747684195120000000, 0⟩, ⟨4835750553548220000000, 0⟩)

def priceD6Chunk151_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk134 compactSamplesD6Chunk134_checked ⟨0, by decide⟩]

theorem priceD6Chunk151_ledger : (compactLinkedCheck geometryD6Chunk151 priceD6Chunk151_scores priceD6Chunk151 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk151) 146932807680000000000000 71251488000) = true := by decide +kernel

theorem priceD6Chunk151_checked : compactChargeCheck geometryD6Chunk151 priceD6Chunk151 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk151_ledger).1

theorem priceD6Chunk151_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk151) 146932807680000000000000 71251488000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk151_ledger).2

def priceD6Chunk152 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36558834838591350000000⟩, ⟨0, 36558809826752400000000⟩)
  | .score2 => (⟨0, 23830936933476037968532⟩, ⟨0, 23830920629467465503968⟩)
  | .score3 => (⟨17873195590333974873312, 0⟩, ⟨17873207818343905879188, 0⟩)
  | .score4 => (⟨24914144028561006105040, 0⟩, ⟨24914161073660695413710, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨23830920629467465503968, 0⟩, ⟨23830936933476037968532, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4874507976900320000000, 0⟩, ⟨4874511311812180000000, 0⟩)

def priceD6Chunk152_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk134 compactSamplesD6Chunk134_checked ⟨1, by decide⟩]

theorem priceD6Chunk152_ledger : (compactLinkedCheck geometryD6Chunk152 priceD6Chunk152_scores priceD6Chunk152 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk152) 146932807680000000000000 71524555200) = true := by decide +kernel

theorem priceD6Chunk152_checked : compactChargeCheck geometryD6Chunk152 priceD6Chunk152 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk152_ledger).1

theorem priceD6Chunk152_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk152) 146932807680000000000000 71524555200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk152_ledger).2

end Goldbach.DS6.Finite
