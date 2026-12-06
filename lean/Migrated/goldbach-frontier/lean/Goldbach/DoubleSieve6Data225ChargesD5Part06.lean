import Goldbach.DoubleSieve6Data225GeometryD5Part06
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part12

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk026 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨73110448481355026010, 0⟩, ⟨73110539632496951628, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨205792289561447372398303470, 0⟩, ⟨205792546134927396900833316, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨243701494937850086700000000, 0⟩, ⟨243701798774989838760000000, 0⟩)

def priceD5Chunk026_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk045 compactSamplesD5Chunk045_checked ⟨1, by decide⟩]

theorem priceD5Chunk026_ledger : (compactLinkedCheck geometryD5Chunk026 priceD5Chunk026_scores priceD5Chunk026 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk026) 18139852800000000 5403638016) = true := by decide +kernel

theorem priceD5Chunk026_checked : compactChargeCheck geometryD5Chunk026 priceD5Chunk026 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk026_ledger).1

theorem priceD5Chunk026_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk026) 18139852800000000 5403638016 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk026_ledger).2

def priceD5Chunk027 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨80041928052878188100000000, 0⟩, ⟨80041993632199812220000000, 0⟩)
  | .score2 => (⟨17799656706719876940654762, 0⟩, ⟨17799671277533992664073276, 0⟩)
  | .score3 => (⟨26699449423458708092941590, 0⟩, ⟨26699471279652388593354978, 0⟩)
  | .score4 => (⟨51429728618142659125354940, 0⟩, ⟨51429767578721001533877014, 0⟩)
  | .residual1 => (⟨80098356280211752300000000, 0⟩, ⟨80098421848799350660000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨53398906856753044207058410, 0⟩, ⟨53398950569146962066645022, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨52493039256191728240000000, 0⟩, ⟨52493078495739671860000000, 0⟩)

def priceD5Chunk027_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk045 compactSamplesD5Chunk045_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk046 compactSamplesD5Chunk046_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk046 compactSamplesD5Chunk046_checked ⟨1, by decide⟩]

theorem priceD5Chunk027_ledger : (compactLinkedCheck geometryD5Chunk027 priceD5Chunk027_scores priceD5Chunk027 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk027) 18139852800000000 1096801596) = true := by decide +kernel

theorem priceD5Chunk027_checked : compactChargeCheck geometryD5Chunk027 priceD5Chunk027 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk027_ledger).1

theorem priceD5Chunk027_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk027) 18139852800000000 1096801596 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk027_ledger).2

def priceD5Chunk028 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 973086548271945880000000⟩, ⟨0, 973078729003204100000000⟩)
  | .score2 => (⟨998535449695800570989732, 0⟩, ⟨998537182147821700666632, 0⟩)
  | .score3 => (⟨3415665803552359781573938, 0⟩, ⟨3415668814538243130759322, 0⟩)
  | .score4 => (⟨12868101432421883263734374, 0⟩, ⟨12868107364264749726540892, 0⟩)
  | .residual1 => (⟨6532376609935244140000000, 0⟩, ⟨6532383084553935900000000, 0⟩)
  | .residual2 => (⟨436959026099914411884046, 0⟩, ⟨436959338518786488307118, 0⟩)
  | .residual3 => (⟨4427589654369249344333106, 0⟩, ⟨4427594055259939282683530, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨16448426548931228260000000, 0⟩, ⟨16448432741741137580000000, 0⟩)

def priceD5Chunk028_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk046 compactSamplesD5Chunk046_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk047 compactSamplesD5Chunk047_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk047 compactSamplesD5Chunk047_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk047 compactSamplesD5Chunk047_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk048 compactSamplesD5Chunk048_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk048 compactSamplesD5Chunk048_checked ⟨1, by decide⟩]

theorem priceD5Chunk028_ledger : (compactLinkedCheck geometryD5Chunk028 priceD5Chunk028_scores priceD5Chunk028 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk028) 18139852800000000 367469304) = true := by decide +kernel

theorem priceD5Chunk028_checked : compactChargeCheck geometryD5Chunk028 priceD5Chunk028 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk028_ledger).1

theorem priceD5Chunk028_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk028) 18139852800000000 367469304 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk028_ledger).2

end Goldbach.DS6.Finite
