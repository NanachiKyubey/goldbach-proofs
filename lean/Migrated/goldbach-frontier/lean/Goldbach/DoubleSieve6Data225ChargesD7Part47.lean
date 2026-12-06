import Goldbach.DoubleSieve6Data225GeometryD7Part47
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part134
import Goldbach.DoubleSieve6Data225SamplesD7Part135
import Goldbach.DoubleSieve6Data225SamplesD7Part136

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk231 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 791338759832580000000⟩, ⟨0, 791338580915300000000⟩)
  | .score2 => (⟨0, 1126477041662049759174⟩, ⟨0, 1126476781244445768038⟩)
  | .score3 => (⟨815875936606933364830, 0⟩, ⟨815876134651540830750, 0⟩)
  | .score4 => (⟨5379870431353739797706, 0⟩, ⟨5379871709112736029018, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1126476781244445768038, 0⟩, ⟨1126477041662049759174, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨148352479811020000000, 0⟩, ⟨148352515015500000000, 0⟩)

def priceD7Chunk231_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk267 compactSamplesD7Chunk267_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk268 compactSamplesD7Chunk268_checked ⟨0, by decide⟩]

theorem priceD7Chunk231_ledger : (compactLinkedCheck geometryD7Chunk231 priceD7Chunk231_scores priceD7Chunk231 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk231) 9330821018910720000000000000000 8146694493856800) = true := by decide +kernel

theorem priceD7Chunk231_checked : compactChargeCheck geometryD7Chunk231 priceD7Chunk231 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk231_ledger).1

theorem priceD7Chunk231_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk231) 9330821018910720000000000000000 8146694493856800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk231_ledger).2

def priceD7Chunk232 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1237432414950060000000⟩, ⟨0, 1237432099794240000000⟩)
  | .score2 => (⟨0, 2155760182464005991442⟩, ⟨0, 2155759634604851740624⟩)
  | .score3 => (⟨2210592875248467015920, 0⟩, ⟨2210593435453412367290, 0⟩)
  | .score4 => (⟨12639271103938416023328, 0⟩, ⟨12639274310312331792414, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2155759634604851740624, 0⟩, ⟨2155760182464005991442, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨346445997904480000000, 0⟩, ⟨346446085796260000000, 0⟩)

def priceD7Chunk232_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk269 compactSamplesD7Chunk269_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk270 compactSamplesD7Chunk270_checked ⟨0, by decide⟩]

theorem priceD7Chunk232_ledger : (compactLinkedCheck geometryD7Chunk232 priceD7Chunk232_scores priceD7Chunk232 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk232) 9330821018910720000000000000000 19008953818999200) = true := by decide +kernel

theorem priceD7Chunk232_checked : compactChargeCheck geometryD7Chunk232 priceD7Chunk232 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk232_ledger).1

theorem priceD7Chunk232_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk232) 9330821018910720000000000000000 19008953818999200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk232_ledger).2

def priceD7Chunk233 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 926846289348180000000⟩, ⟨0, 926846075950200000000⟩)
  | .score2 => (⟨0, 1699595946443620400822⟩, ⟨0, 1699595540440856783700⟩)
  | .score3 => (⟨1857082235379548556900, 0⟩, ⟨1857082697776510276030, 0⟩)
  | .score4 => (⟨10377230125414878377100, 0⟩, ⟨10377232672119622170594, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1699595540440856783700, 0⟩, ⟨1699595946443620400822, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨284143508658600000000, 0⟩, ⟨284143578343820000000, 0⟩)

def priceD7Chunk233_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk271 compactSamplesD7Chunk271_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk272 compactSamplesD7Chunk272_checked ⟨0, by decide⟩]

theorem priceD7Chunk233_ledger : (compactLinkedCheck geometryD7Chunk233 priceD7Chunk233_scores priceD7Chunk233 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk233) 9330821018910720000000000000000 15614497779892200) = true := by decide +kernel

theorem priceD7Chunk233_checked : compactChargeCheck geometryD7Chunk233 priceD7Chunk233 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk233_ledger).1

theorem priceD7Chunk233_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk233) 9330821018910720000000000000000 15614497779892200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk233_ledger).2

end Goldbach.DS6.Finite
