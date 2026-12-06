import Goldbach.DoubleSieve6Data225GeometryD6Part05
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part12
import Goldbach.DoubleSieve6Data225SamplesD6Part13

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk021 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 254637830472712309609000⟩, ⟨0, 254637558182429234828792⟩)
  | .score3 => (⟨216158135637607620000000, 0⟩, ⟨216158330806525740000000, 0⟩)
  | .score4 => (⟨722049823638982528065448, 0⟩, ⟨722050609068680741182904, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨254637558182429234828792, 0⟩, ⟨254637830472712309609000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨57293471789631140000000, 0⟩, ⟨57293533054967500000000, 0⟩)

def priceD6Chunk021_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk023 compactSamplesD6Chunk023_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk024 compactSamplesD6Chunk024_checked ⟨0, by decide⟩]

theorem priceD6Chunk021_ledger : (compactLinkedCheck geometryD6Chunk021 priceD6Chunk021_scores priceD6Chunk021 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk021) 146932807680000000000000 710622032580) = true := by decide +kernel

theorem priceD6Chunk021_checked : compactChargeCheck geometryD6Chunk021 priceD6Chunk021 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk021_ledger).1

theorem priceD6Chunk021_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk021) 146932807680000000000000 710622032580 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk021_ledger).2

def priceD6Chunk022 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 142806982819734317526232⟩, ⟨0, 142806911543799356298592⟩)
  | .score3 => (⟨144592051437155880000000, 0⟩, ⟨144592123604066730000000, 0⟩)
  | .score4 => (⟨396289206203243812137344, 0⟩, ⟨396289403993976640329824, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨142806911543799356298592, 0⟩, ⟨142806982819734317526232, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨32131566986034640000000, 0⟩, ⟨32131583023125940000000, 0⟩)

def priceD6Chunk022_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk024 compactSamplesD6Chunk024_checked ⟨1, by decide⟩]

theorem priceD6Chunk022_ledger : (compactLinkedCheck geometryD6Chunk022 priceD6Chunk022_scores priceD6Chunk022 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk022) 146932807680000000000000 400422167640) = true := by decide +kernel

theorem priceD6Chunk022_checked : compactChargeCheck geometryD6Chunk022 priceD6Chunk022 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk022_ledger).1

theorem priceD6Chunk022_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk022) 146932807680000000000000 400422167640 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk022_ledger).2

def priceD6Chunk023 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 152854874941900145656824⟩, ⟨0, 152854714805368907306416⟩)
  | .score3 => (⟨71736665449698420000000, 0⟩, ⟨71736723514759230000000, 0⟩)
  | .score4 => (⟨454923268499512293381440, 0⟩, ⟨454923751424062824519120, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨152854714805368907306416, 0⟩, ⟨152854874941900145656824, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨34392323556367720000000, 0⟩, ⟨34392359587100580000000, 0⟩)

def priceD6Chunk023_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk025 compactSamplesD6Chunk025_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk025 compactSamplesD6Chunk025_checked ⟨1, by decide⟩]

theorem priceD6Chunk023_ledger : (compactLinkedCheck geometryD6Chunk023 priceD6Chunk023_scores priceD6Chunk023 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk023) 146932807680000000000000 423663448770) = true := by decide +kernel

theorem priceD6Chunk023_checked : compactChargeCheck geometryD6Chunk023 priceD6Chunk023 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk023_ledger).1

theorem priceD6Chunk023_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk023) 146932807680000000000000 423663448770 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk023_ledger).2

end Goldbach.DS6.Finite
