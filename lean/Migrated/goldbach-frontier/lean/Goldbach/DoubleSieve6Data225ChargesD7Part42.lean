import Goldbach.DoubleSieve6Data225GeometryD7Part42
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part113
import Goldbach.DoubleSieve6Data225SamplesD7Part114

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk206 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2626211851309720000000⟩, ⟨0, 2626211511704840000000⟩)
  | .score2 => (⟨0, 4085212380493351702590⟩, ⟨0, 4085211852219876902730⟩)
  | .score3 => (⟨5252423023409680000000, 0⟩, ⟨5252423702619440000000, 0⟩)
  | .score4 => (⟨59201778358353187342054, 0⟩, ⟨59201786013948612755282, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4085211852219876902730, 0⟩, ⟨4085212380493351702590, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1313105755852420000000, 0⟩, ⟨1313105925654860000000, 0⟩)

def priceD7Chunk206_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk225 compactSamplesD7Chunk225_checked ⟨0, by decide⟩]

theorem priceD7Chunk206_ledger : (compactLinkedCheck geometryD7Chunk206 priceD7Chunk206_scores priceD7Chunk206 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk206) 9330821018910720000000000000000 72274884466428000) = true := by decide +kernel

theorem priceD7Chunk206_checked : compactChargeCheck geometryD7Chunk206 priceD7Chunk206 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk206_ledger).1

theorem priceD7Chunk206_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk206) 9330821018910720000000000000000 72274884466428000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk206_ledger).2

def priceD7Chunk207 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 884371769929212526640⟩, ⟨0, 884371666554285978810⟩)
  | .score3 => (⟨3979689015203700000000, 0⟩, ⟨3979689480392800000000, 0⟩)
  | .score4 => (⟨36082506707062953140130, 0⟩, ⟨36082510924776637972720, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨884371666554285978810, 0⟩, ⟨884371769929212526640, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨795937803040740000000, 0⟩, ⟨795937896078560000000, 0⟩)

def priceD7Chunk207_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk226 compactSamplesD7Chunk226_checked ⟨0, by decide⟩]

theorem priceD7Chunk207_ledger : (compactLinkedCheck geometryD7Chunk207 priceD7Chunk207_scores priceD7Chunk207 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk207) 9330821018910720000000000000000 43817524818404400) = true := by decide +kernel

theorem priceD7Chunk207_checked : compactChargeCheck geometryD7Chunk207 priceD7Chunk207 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk207_ledger).1

theorem priceD7Chunk207_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk207) 9330821018910720000000000000000 43817524818404400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk207_ledger).2

def priceD7Chunk208 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3202741538818550000000⟩, ⟨0, 3202740987751000000000⟩)
  | .score2 => (⟨0, 1423434776640517290230⟩, ⟨0, 1423434531722622592600⟩)
  | .score3 => (⟨3202740987751000000000, 0⟩, ⟨3202741538818550000000, 0⟩)
  | .score4 => (⟨58076358594866643279800, 0⟩, ⟨58076368587556269507790, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1423434531722622592600, 0⟩, ⟨1423434776640517290230, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1281096395100400000000, 0⟩, ⟨1281096615527420000000, 0⟩)

def priceD7Chunk208_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk227 compactSamplesD7Chunk227_checked ⟨0, by decide⟩]

theorem priceD7Chunk208_ledger : (compactLinkedCheck geometryD7Chunk208 priceD7Chunk208_scores priceD7Chunk208 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk208) 9330821018910720000000000000000 70334336778720840) = true := by decide +kernel

theorem priceD7Chunk208_checked : compactChargeCheck geometryD7Chunk208 priceD7Chunk208 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk208_ledger).1

theorem priceD7Chunk208_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk208) 9330821018910720000000000000000 70334336778720840 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk208_ledger).2

end Goldbach.DS6.Finite
