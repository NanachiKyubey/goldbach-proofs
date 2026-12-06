import Goldbach.DoubleSieve6Data225GeometryD6Part55B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part115
import Goldbach.DoubleSieve6Data225SamplesD6Part116

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk274 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 934216190471096520000000⟩, ⟨0, 934216143782153740000000⟩)
  | .score2 => (⟨0, 331069536795800913785052⟩, ⟨0, 331069520926509285164674⟩)
  | .score3 => (⟨188813177364751428726228, 0⟩, ⟨188813187472018591332744, 0⟩)
  | .score4 => (⟨347464525067841007079236, 0⟩, ⟨347464542115622952510428, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨331069520926509285164674, 0⟩, ⟨331069536795800913785052, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨94208101818182020000000, 0⟩, ⟨94208106521514360000000, 0⟩)

def priceD6Chunk274_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk230 compactSamplesD6Chunk230_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk230 compactSamplesD6Chunk230_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk231 compactSamplesD6Chunk231_checked ⟨0, by decide⟩]

theorem priceD6Chunk274_ledger : (compactLinkedCheck geometryD6Chunk274 priceD6Chunk274_scores priceD6Chunk274 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk274) 146932807680000000000000 1443264284520) = true := by decide +kernel

theorem priceD6Chunk274_checked : compactChargeCheck geometryD6Chunk274 priceD6Chunk274 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk274_ledger).1

theorem priceD6Chunk274_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk274) 146932807680000000000000 1443264284520 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk274_ledger).2

def priceD6Chunk275 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 841687594910953600000000⟩, ⟨0, 841687299029430800000000⟩)
  | .score2 => (⟨0, 187041584885061421994560⟩, ⟨0, 187041519133648074180680⟩)
  | .score3 => (⟨271387431618098084315604, 0⟩, ⟨271387527949919431132506, 0⟩)
  | .score4 => (⟨257882440504119649401832, 0⟩, ⟨257882531561497225875128, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨187041519133648074180680, 0⟩, ⟨187041584885061421994560, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨84168729902943080000000, 0⟩, ⟨84168759491095360000000, 0⟩)

def priceD6Chunk275_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk231 compactSamplesD6Chunk231_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk232 compactSamplesD6Chunk232_checked ⟨0, by decide⟩]

theorem priceD6Chunk275_ledger : (compactLinkedCheck geometryD6Chunk275 priceD6Chunk275_scores priceD6Chunk275 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk275) 146932807680000000000000 1272762001800) = true := by decide +kernel

theorem priceD6Chunk275_checked : compactChargeCheck geometryD6Chunk275 priceD6Chunk275 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk275_ledger).1

theorem priceD6Chunk275_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk275) 146932807680000000000000 1272762001800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk275_ledger).2

end Goldbach.DS6.Finite
