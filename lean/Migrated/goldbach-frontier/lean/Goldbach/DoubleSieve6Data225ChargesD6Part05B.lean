import Goldbach.DoubleSieve6Data225GeometryD6Part05B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part13
import Goldbach.DoubleSieve6Data225SamplesD6Part14

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk024 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 306833130938410197371064⟩, ⟨0, 306832995085439738305896⟩)
  | .score3 => (⟨261386966182509840000000, 0⟩, ⟨261387086115834120000000, 0⟩)
  | .score4 => (⟨1373994113613086417977416, 0⟩, ⟨1373994728837365491043272, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨306832995085439738305896, 0⟩, ⟨306833130938410197371064, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨103682653371253740000000, 0⟩, ⟨103682699856997620000000, 0⟩)

def priceD6Chunk024_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk026 compactSamplesD6Chunk026_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk026 compactSamplesD6Chunk026_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk027 compactSamplesD6Chunk027_checked ⟨0, by decide⟩]

theorem priceD6Chunk024_ledger : (compactLinkedCheck geometryD6Chunk024 priceD6Chunk024_scores priceD6Chunk024 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk024) 146932807680000000000000 1258871576670) = true := by decide +kernel

theorem priceD6Chunk024_checked : compactChargeCheck geometryD6Chunk024 priceD6Chunk024 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk024_ledger).1

theorem priceD6Chunk024_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk024) 146932807680000000000000 1258871576670 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk024_ledger).2

def priceD6Chunk025 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 269649200178745943165800⟩, ⟨0, 269649134250481601690100⟩)
  | .score3 => (⟨265541458665165510000000, 0⟩, ⟨265541523041612100000000, 0⟩)
  | .score4 => (⟨1339780562409389573700174, 0⟩, ⟨1339780890183801801501884, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨269649134250481601690100, 0⟩, ⟨269649200178745943165800, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨101118488542985940000000, 0⟩, ⟨101118513266100520000000, 0⟩)

def priceD6Chunk025_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk027 compactSamplesD6Chunk027_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk028 compactSamplesD6Chunk028_checked ⟨0, by decide⟩]

theorem priceD6Chunk025_ledger : (compactLinkedCheck geometryD6Chunk025 priceD6Chunk025_scores priceD6Chunk025 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk025) 146932807680000000000000 1225488608820) = true := by decide +kernel

theorem priceD6Chunk025_checked : compactChargeCheck geometryD6Chunk025 priceD6Chunk025 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk025_ledger).1

theorem priceD6Chunk025_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk025) 146932807680000000000000 1225488608820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk025_ledger).2

end Goldbach.DS6.Finite
