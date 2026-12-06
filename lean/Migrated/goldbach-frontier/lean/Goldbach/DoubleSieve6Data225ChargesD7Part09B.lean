import Goldbach.DoubleSieve6Data225GeometryD7Part09B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part25

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk042 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 173347445708760000000⟩, ⟨0, 173347427823720000000⟩)
  | .score2 => (⟨0, 1521604918593072236190⟩, ⟨0, 1521604761602210778930⟩)
  | .score3 => (⟨1170095137810110000000, 0⟩, ⟨1170095258534130000000, 0⟩)
  | .score4 => (⟨4487771424624545354922, 0⟩, ⟨4487771887648268567526, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1521604761602210778930, 0⟩, ⟨1521604918593072236190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨86673713911860000000, 0⟩, ⟨86673722854380000000, 0⟩)

def priceD7Chunk042_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk050 compactSamplesD7Chunk050_checked ⟨0, by decide⟩]

theorem priceD7Chunk042_ledger : (compactLinkedCheck geometryD7Chunk042 priceD7Chunk042_scores priceD7Chunk042 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk042) 9330821018910720000000000000000 4871521034793000) = true := by decide +kernel

theorem priceD7Chunk042_checked : compactChargeCheck geometryD7Chunk042 priceD7Chunk042 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk042_ledger).1

theorem priceD7Chunk042_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk042) 9330821018910720000000000000000 4871521034793000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk042_ledger).2

end Goldbach.DS6.Finite
