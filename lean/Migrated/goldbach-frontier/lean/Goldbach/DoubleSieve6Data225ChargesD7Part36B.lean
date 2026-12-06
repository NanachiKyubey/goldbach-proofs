import Goldbach.DoubleSieve6Data225GeometryD7Part36B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part98
import Goldbach.DoubleSieve6Data225SamplesD7Part99

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk177 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨410428071012570000000, 0⟩, ⟨410428611845190000000, 0⟩)
  | .score2 => (⟨0, 1945734379652205068490⟩, ⟨0, 1945731815706632072470⟩)
  | .score3 => (⟨2599377783079610000000, 0⟩, ⟨2599381208352870000000, 0⟩)
  | .score4 => (⟨12200460658665307542098, 0⟩, ⟨12200476735555679474766, 0⟩)
  | .residual1 => (⟨410428071012570000000, 0⟩, ⟨410428611845190000000, 0⟩)
  | .residual2 => (⟨1945731815706632072470, 0⟩, ⟨1945734379652205068490, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨273618714008380000000, 0⟩, ⟨273619074563460000000, 0⟩)

def priceD7Chunk177_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk196 compactSamplesD7Chunk196_checked ⟨0, by decide⟩]

theorem priceD7Chunk177_ledger : (compactLinkedCheck geometryD7Chunk177 priceD7Chunk177_scores priceD7Chunk177 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk177) 9330821018910720000000000000000 15252690835370520) = true := by decide +kernel

theorem priceD7Chunk177_checked : compactChargeCheck geometryD7Chunk177 priceD7Chunk177 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk177_ledger).1

theorem priceD7Chunk177_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk177) 9330821018910720000000000000000 15252690835370520 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk177_ledger).2

def priceD7Chunk178 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨71153546312590000000, 0⟩, ⟨71153561834110000000, 0⟩)
  | .score2 => (⟨0, 140048183079247776186⟩, ⟨0, 140048152528975680234⟩)
  | .score3 => (⟨254119808259250000000, 0⟩, ⟨254119863693250000000, 0⟩)
  | .score4 => (⟨909426049269325457690, 0⟩, ⟨909426247652615452010, 0⟩)
  | .residual1 => (⟨71153546312590000000, 0⟩, ⟨71153561834110000000, 0⟩)
  | .residual2 => (⟨140048152528975680234, 0⟩, ⟨140048183079247776186, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨20329584660740000000, 0⟩, ⟨20329589095460000000, 0⟩)

def priceD7Chunk178_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk197 compactSamplesD7Chunk197_checked ⟨0, by decide⟩]

theorem priceD7Chunk178_ledger : (compactLinkedCheck geometryD7Chunk178 priceD7Chunk178_scores priceD7Chunk178 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk178) 9330821018910720000000000000000 1131485346369000) = true := by decide +kernel

theorem priceD7Chunk178_checked : compactChargeCheck geometryD7Chunk178 priceD7Chunk178 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk178_ledger).1

theorem priceD7Chunk178_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk178) 9330821018910720000000000000000 1131485346369000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk178_ledger).2

end Goldbach.DS6.Finite
