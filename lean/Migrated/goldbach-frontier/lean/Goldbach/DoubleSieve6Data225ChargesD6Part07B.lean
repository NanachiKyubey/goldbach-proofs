import Goldbach.DoubleSieve6Data225GeometryD6Part07B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part18
import Goldbach.DoubleSieve6Data225SamplesD6Part19

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk034 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 79401223125882060000000⟩, ⟨0, 79401132979624950000000⟩)
  | .score2 => (⟨0, 238428709093735966543096⟩, ⟨0, 238428533677973298554404⟩)
  | .score3 => (⟨322947478354982880000000, 0⟩, ⟨322947684223042890000000, 0⟩)
  | .score4 => (⟨2184479393311651673653598, 0⟩, ⟨2184480384679541177061248, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨238428533677973298554404, 0⟩, ⟨238428709093735966543096, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨162364230250238620000000, 0⟩, ⟨162364307398107220000000, 0⟩)

def priceD6Chunk034_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk035 compactSamplesD6Chunk035_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk036 compactSamplesD6Chunk036_checked ⟨0, by decide⟩]

theorem priceD6Chunk034_ledger : (compactLinkedCheck geometryD6Chunk034 priceD6Chunk034_scores priceD6Chunk034 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk034) 146932807680000000000000 1949847975750) = true := by decide +kernel

theorem priceD6Chunk034_checked : compactChargeCheck geometryD6Chunk034 priceD6Chunk034 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk034_ledger).1

theorem priceD6Chunk034_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk034) 146932807680000000000000 1949847975750 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk034_ledger).2

def priceD6Chunk035 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 22522689447793020000000⟩, ⟨0, 22522673821857900000000⟩)
  | .score2 => (⟨0, 99119355834212726121276⟩, ⟨0, 99119302379407455497244⟩)
  | .score3 => (⟨44528902196438550000000, 0⟩, ⟨44528932772465580000000, 0⟩)
  | .score4 => (⟨930196269738312172486470, 0⟩, ⟨930196666379411502628314, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨99119302379407455497244, 0⟩, ⟨99119355834212726121276, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨66463993251637920000000, 0⟩, ⟨66464022136478100000000, 0⟩)

def priceD6Chunk035_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk036 compactSamplesD6Chunk036_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk037 compactSamplesD6Chunk037_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk037 compactSamplesD6Chunk037_checked ⟨1, by decide⟩]

theorem priceD6Chunk035_ledger : (compactLinkedCheck geometryD6Chunk035 priceD6Chunk035_scores priceD6Chunk035 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk035) 146932807680000000000000 795690787650) = true := by decide +kernel

theorem priceD6Chunk035_checked : compactChargeCheck geometryD6Chunk035 priceD6Chunk035 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk035_ledger).1

theorem priceD6Chunk035_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk035) 146932807680000000000000 795690787650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk035_ledger).2

end Goldbach.DS6.Finite
