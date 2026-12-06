import Goldbach.DoubleSieve6Data225GeometryD5Part07B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part14
import Goldbach.DoubleSieve6Data225SamplesD5Part15

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk034 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨28748996511485369280000000, 0⟩, ⟨28749014256465425020000000, 0⟩)
  | .score2 => (⟨307826181802801193262560126, 0⟩, ⟨307826447758269219924996850, 0⟩)
  | .score3 => (⟨9582997878861906043821024, 0⟩, ⟨9583003793854666457819166, 0⟩)
  | .score4 => (⟨148527537941724071762437704, 0⟩, ⟨148527667256263341792631938, 0⟩)
  | .residual1 => (⟨28748996511485369280000000, 0⟩, ⟨28749014256465425020000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨19165998632623463236178976, 0⟩, ⟨19166010462610758562180834, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨235168501839933852380000000, 0⟩, ⟨235168704061656997060000000, 0⟩)

def priceD5Chunk034_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk056 compactSamplesD5Chunk056_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk057 compactSamplesD5Chunk057_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk057 compactSamplesD5Chunk057_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk057 compactSamplesD5Chunk057_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk058 compactSamplesD5Chunk058_checked ⟨0, by decide⟩]

theorem priceD5Chunk034_ledger : (compactLinkedCheck geometryD5Chunk034 priceD5Chunk034_scores priceD5Chunk034 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk034) 18139852800000000 6138417714) = true := by decide +kernel

theorem priceD5Chunk034_checked : compactChargeCheck geometryD5Chunk034 priceD5Chunk034 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk034_ledger).1

theorem priceD5Chunk034_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk034) 18139852800000000 6138417714 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk034_ledger).2

def priceD5Chunk035 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨132640740928144246760000000, 0⟩, ⟨132640774373699909960000000, 0⟩)
  | .score2 => (⟨144722189826506531198090620, 0⟩, ⟨144722240187041075396374190, 0⟩)
  | .score3 => (⟨18339086152765923612527772, 0⟩, ⟨18339090732546020261138976, 0⟩)
  | .score4 => (⟨74076930839682208095439314, 0⟩, ⟨74076949625258480058406878, 0⟩)
  | .residual1 => (⟨138402144934583761400000000, 0⟩, ⟨138402177436478472040000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨121983526277363923054853492, 0⟩, ⟨121983554514032156444210536, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨121931358453583317460000000, 0⟩, ⟨121931403586891531900000000, 0⟩)

def priceD5Chunk035_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk058 compactSamplesD5Chunk058_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk058 compactSamplesD5Chunk058_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk059 compactSamplesD5Chunk059_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk059 compactSamplesD5Chunk059_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk059 compactSamplesD5Chunk059_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk060 compactSamplesD5Chunk060_checked ⟨0, by decide⟩]

theorem priceD5Chunk035_ledger : (compactLinkedCheck geometryD5Chunk035 priceD5Chunk035_scores priceD5Chunk035 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk035) 18139852800000000 3038481810) = true := by decide +kernel

theorem priceD5Chunk035_checked : compactChargeCheck geometryD5Chunk035 priceD5Chunk035 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk035_ledger).1

theorem priceD5Chunk035_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk035) 18139852800000000 3038481810 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk035_ledger).2

end Goldbach.DS6.Finite
