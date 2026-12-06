import Goldbach.DoubleSieve6Data225GeometryD6Part12B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part27
import Goldbach.DoubleSieve6Data225SamplesD6Part28

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk059 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 630311355148576320000000⟩, ⟨0, 630311132007724440000000⟩)
  | .score2 => (⟨0, 567566099623110652074348⟩, ⟨0, 567565894151595327151412⟩)
  | .score3 => (⟨49204085684033100000000, 0⟩, ⟨49204133772039990000000, 0⟩)
  | .score4 => (⟨739745637459143461458336, 0⟩, ⟨739745894798126036154996, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨567565894151595327151412, 0⟩, ⟨567566099623110652074348, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨105051855334620740000000, 0⟩, ⟨105051892524762720000000, 0⟩)

def priceD6Chunk059_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk054 compactSamplesD6Chunk054_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk054 compactSamplesD6Chunk054_checked ⟨1, by decide⟩]

theorem priceD6Chunk059_ledger : (compactLinkedCheck geometryD6Chunk059 priceD6Chunk059_scores priceD6Chunk059 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk059) 146932807680000000000000 1458197972550) = true := by decide +kernel

theorem priceD6Chunk059_checked : compactChargeCheck geometryD6Chunk059 priceD6Chunk059 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk059_ledger).1

theorem priceD6Chunk059_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk059) 146932807680000000000000 1458197972550 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk059_ledger).2

def priceD6Chunk060 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1923799723486950240000000⟩, ⟨0, 1923799249092196920000000⟩)
  | .score2 => (⟨0, 1767921682945152310664756⟩, ⟨0, 1767921250016611891545476⟩)
  | .score3 => (⟨390676300680283500000000, 0⟩, ⟨390676376580237330000000, 0⟩)
  | .score4 => (⟨2222179535338846251381888, 0⟩, ⟨2222180086339828979677852, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1767921250016611891545476, 0⟩, ⟨1767921682945152310664756, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨320633208182032820000000, 0⟩, ⟨320633287247825040000000, 0⟩)

def priceD6Chunk060_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk055 compactSamplesD6Chunk055_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk055 compactSamplesD6Chunk055_checked ⟨1, by decide⟩]

theorem priceD6Chunk060_ledger : (compactLinkedCheck geometryD6Chunk060 priceD6Chunk060_scores priceD6Chunk060 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk060) 146932807680000000000000 4460203105650) = true := by decide +kernel

theorem priceD6Chunk060_checked : compactChargeCheck geometryD6Chunk060 priceD6Chunk060 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk060_ledger).1

theorem priceD6Chunk060_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk060) 146932807680000000000000 4460203105650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk060_ledger).2

end Goldbach.DS6.Finite
