import Goldbach.DoubleSieve6Data225GeometryD6Part27
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part57
import Goldbach.DoubleSieve6Data225SamplesD6Part58

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk131 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 224236814405313000000000⟩, ⟨0, 224236668897843600000000⟩)
  | .score2 => (⟨0, 365422852995318219762500⟩, ⟨0, 365422615872102117665000⟩)
  | .score3 => (⟨448473337795687200000000, 0⟩, ⟨448473628810626000000000, 0⟩)
  | .score4 => (⟨592417620034058091788600, 0⟩, ⟨592418004454630974975500, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨365422615872102117665000, 0⟩, ⟨365422852995318219762500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨74745556299281200000000, 0⟩, ⟨74745604801771000000000, 0⟩)

def priceD6Chunk131_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk114 compactSamplesD6Chunk114_checked ⟨1, by decide⟩]

theorem priceD6Chunk131_ledger : (compactLinkedCheck geometryD6Chunk131 priceD6Chunk131_scores priceD6Chunk131 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk131) 146932807680000000000000 1003743367560) = true := by decide +kernel

theorem priceD6Chunk131_checked : compactChargeCheck geometryD6Chunk131 priceD6Chunk131 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk131_ledger).1

theorem priceD6Chunk131_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk131) 146932807680000000000000 1003743367560 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk131_ledger).2

def priceD6Chunk132 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1512298146421689000000000⟩, ⟨0, 1512296212027871040000000⟩)
  | .score2 => (⟨0, 1512297440682554003211800⟩, ⟨0, 1512295506289638760326848⟩)
  | .score3 => (⟨1180348132432866800000000, 0⟩, ⟨1180349681815068640000000, 0⟩)
  | .score4 => (⟨3956592445906000474057472, 0⟩, ⟨3956597485853070279409020, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1512295506289638760326848, 0⟩, ⟨1512297440682554003211800, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨504098737342623680000000, 0⟩, ⟨504099382140563000000000, 0⟩)

def priceD6Chunk132_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk115 compactSamplesD6Chunk115_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk115 compactSamplesD6Chunk115_checked ⟨1, by decide⟩]

theorem priceD6Chunk132_ledger : (compactLinkedCheck geometryD6Chunk132 priceD6Chunk132_scores priceD6Chunk132 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk132) 146932807680000000000000 6371109766800) = true := by decide +kernel

theorem priceD6Chunk132_checked : compactChargeCheck geometryD6Chunk132 priceD6Chunk132 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk132_ledger).1

theorem priceD6Chunk132_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk132) 146932807680000000000000 6371109766800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk132_ledger).2

def priceD6Chunk133 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 334317537360880080000000⟩, ⟨0, 334317173138221760000000⟩)
  | .score2 => (⟨0, 397760552571838819285830⟩, ⟨0, 397760091521830587399176⟩)
  | .score3 => (⟨334317173138221760000000, 0⟩, ⟨334317537360880080000000, 0⟩)
  | .score4 => (⟨829800797238118880046060, 0⟩, ⟨829801747429458086065862, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨408609762197697033673000, 0⟩, ⟨408610207358597403027750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨94428930711894140000000, 0⟩, ⟨94429037656641160000000, 0⟩)

def priceD6Chunk133_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk116 compactSamplesD6Chunk116_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk116 compactSamplesD6Chunk116_checked ⟨1, by decide⟩]

theorem priceD6Chunk133_ledger : (compactLinkedCheck geometryD6Chunk133 priceD6Chunk133_scores priceD6Chunk133 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk133) 146932807680000000000000 1231014349800) = true := by decide +kernel

theorem priceD6Chunk133_checked : compactChargeCheck geometryD6Chunk133 priceD6Chunk133 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk133_ledger).1

theorem priceD6Chunk133_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk133) 146932807680000000000000 1231014349800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk133_ledger).2

end Goldbach.DS6.Finite
