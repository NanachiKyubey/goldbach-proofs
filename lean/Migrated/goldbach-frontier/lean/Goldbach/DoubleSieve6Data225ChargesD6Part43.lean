import Goldbach.DoubleSieve6Data225GeometryD6Part43
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part86
import Goldbach.DoubleSieve6Data225SamplesD6Part87
import Goldbach.DoubleSieve6Data225SamplesD6Part88

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk211 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 409131586488244270000000⟩, ⟨0, 409131491815552900000000⟩)
  | .score2 => (⟨0, 199973596169773870243524⟩, ⟨0, 199973549903849951435756⟩)
  | .score3 => (⟨61197934555206306328406, 0⟩, ⟨61197948687406059167552, 0⟩)
  | .score4 => (⟨200015572753146167352662, 0⟩, ⟨200015619035877213686446, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨199973549903849951435756, 0⟩, ⟨199973596169773870243524, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨4071457187177794, 0⟩, ⟨4071458125962892, 0⟩)
  | .rough => (⟨40903693119184940000000, 0⟩, ⟨40903702582672260000000, 0⟩)

def priceD6Chunk211_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk172 compactSamplesD6Chunk172_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk173 compactSamplesD6Chunk173_checked ⟨0, by decide⟩]

theorem priceD6Chunk211_ledger : (compactLinkedCheck geometryD6Chunk211 priceD6Chunk211_scores priceD6Chunk211 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk211) 146932807680000000000000 621776131200) = true := by decide +kernel

theorem priceD6Chunk211_checked : compactChargeCheck geometryD6Chunk211 priceD6Chunk211 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk211_ledger).1

theorem priceD6Chunk211_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk211) 146932807680000000000000 621776131200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk211_ledger).2

def priceD6Chunk212 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 55987652924293650000000⟩, ⟨0, 55987649047370040000000⟩)
  | .score2 => (⟨0, 26068317232109750417620⟩, ⟨0, 26068315426981846827952⟩)
  | .score3 => (⟨1777385506304924928984, 0⟩, ⟨1777385629381852621290, 0⟩)
  | .score4 => (⟨28438162235506041520216, 0⟩, ⟨28438164204736478443210, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨26068315426981846827952, 0⟩, ⟨26068317232109750417620, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5332157052130480000000, 0⟩, ⟨5332157421361300000000, 0⟩)

def priceD6Chunk212_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk173 compactSamplesD6Chunk173_checked ⟨1, by decide⟩]

theorem priceD6Chunk212_ledger : (compactLinkedCheck geometryD6Chunk212 priceD6Chunk212_scores priceD6Chunk212 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk212) 146932807680000000000000 82252497600) = true := by decide +kernel

theorem priceD6Chunk212_checked : compactChargeCheck geometryD6Chunk212 priceD6Chunk212 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk212_ledger).1

theorem priceD6Chunk212_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk212) 146932807680000000000000 82252497600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk212_ledger).2

def priceD6Chunk213 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 150718516346371680000000⟩, ⟨0, 150718462858561290000000⟩)
  | .score2 => (⟨0, 70175795763092432577984⟩, ⟨0, 70175770858722692648452⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨79745194679608126004622, 0⟩, ⟨79745222980028470254624, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨70175770858722692648452, 0⟩, ⟨70175795763092432577984, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14354139319862980000000, 0⟩, ⟨14354144413940160000000, 0⟩)

def priceD6Chunk213_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk174 compactSamplesD6Chunk174_checked ⟨0, by decide⟩]

theorem priceD6Chunk213_ledger : (compactLinkedCheck geometryD6Chunk213 priceD6Chunk213_scores priceD6Chunk213 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk213) 146932807680000000000000 222056553600) = true := by decide +kernel

theorem priceD6Chunk213_checked : compactChargeCheck geometryD6Chunk213 priceD6Chunk213 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk213_ledger).1

theorem priceD6Chunk213_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk213) 146932807680000000000000 222056553600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk213_ledger).2

def priceD6Chunk214 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 453409797867261060000000⟩, ⟨0, 453409764470402880000000⟩)
  | .score2 => (⟨0, 211111375983790425594728⟩, ⟨0, 211111360433935267900544⟩)
  | .score3 => (⟨42276781394760764422734, 0⟩, ⟨42276784511557146076398, 0⟩)
  | .score4 => (⟨211714753860790743199628, 0⟩, ⟨211714769453216556349176, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨211111360433935267900544, 0⟩, ⟨211111375983790425594728, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨4046659220628886, 0⟩, ⟨4046659519537262, 0⟩)
  | .rough => (⟨43181882330514560000000, 0⟩, ⟨43181885511167720000000, 0⟩)

def priceD6Chunk214_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk174 compactSamplesD6Chunk174_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk175 compactSamplesD6Chunk175_checked ⟨0, by decide⟩]

theorem priceD6Chunk214_ledger : (compactLinkedCheck geometryD6Chunk214 priceD6Chunk214_scores priceD6Chunk214 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk214) 146932807680000000000000 660724192800) = true := by decide +kernel

theorem priceD6Chunk214_checked : compactChargeCheck geometryD6Chunk214 priceD6Chunk214 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk214_ledger).1

theorem priceD6Chunk214_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk214) 146932807680000000000000 660724192800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk214_ledger).2

end Goldbach.DS6.Finite
