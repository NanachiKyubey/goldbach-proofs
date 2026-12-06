import Goldbach.DoubleSieve6Data225GeometryD6Part58B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part121
import Goldbach.DoubleSieve6Data225SamplesD6Part122

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk289 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 588873899764206200000000⟩, ⟨0, 588873702350199400000000⟩)
  | .score2 => (⟨0, 130860794640791406597020⟩, ⟨0, 130860750771036246086740⟩)
  | .score3 => (⟨196291214487609721660020, 0⟩, ⟨196291280292272074526460, 0⟩)
  | .score4 => (⟨183205145299243120553340, 0⟩, ⟨183205206716931931508820, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨130860750771036246086740, 0⟩, ⟨130860794640791406597020, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨58887370235019940000000, 0⟩, ⟨58887389976420620000000, 0⟩)

def priceD6Chunk289_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk242 compactSamplesD6Chunk242_checked ⟨1, by decide⟩]

theorem priceD6Chunk289_ledger : (compactLinkedCheck geometryD6Chunk289 priceD6Chunk289_scores priceD6Chunk289 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk289) 146932807680000000000000 916231518630) = true := by decide +kernel

theorem priceD6Chunk289_checked : compactChargeCheck geometryD6Chunk289 priceD6Chunk289 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk289_ledger).1

theorem priceD6Chunk289_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk289) 146932807680000000000000 916231518630 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk289_ledger).2

def priceD6Chunk290 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1108431569635721000000000⟩, ⟨0, 1108431312629893000000000⟩)
  | .score2 => (⟨0, 246317991110746155634100⟩, ⟨0, 246317933998371345235300⟩)
  | .score3 => (⟨332529360536028521103210, 0⟩, ⟨332529437637769210928370, 0⟩)
  | .score4 => (⟨328834615357326172467380, 0⟩, ⟨328834691602386765761860, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨246317933998371345235300, 0⟩, ⟨246317991110746155634100, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨110843131262989300000000, 0⟩, ⟨110843156963572100000000, 0⟩)

def priceD6Chunk290_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk243 compactSamplesD6Chunk243_checked ⟨0, by decide⟩]

theorem priceD6Chunk290_ledger : (compactLinkedCheck geometryD6Chunk290 priceD6Chunk290_scores priceD6Chunk290 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk290) 146932807680000000000000 1724240703870) = true := by decide +kernel

theorem priceD6Chunk290_checked : compactChargeCheck geometryD6Chunk290 priceD6Chunk290 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk290_ledger).1

theorem priceD6Chunk290_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk290) 146932807680000000000000 1724240703870 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk290_ledger).2

end Goldbach.DS6.Finite
