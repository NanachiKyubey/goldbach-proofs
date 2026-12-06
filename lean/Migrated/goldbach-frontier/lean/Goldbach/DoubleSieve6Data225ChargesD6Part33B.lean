import Goldbach.DoubleSieve6Data225GeometryD6Part33B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part72
import Goldbach.DoubleSieve6Data225SamplesD6Part73

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk162 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 231653199729181800000000⟩, ⟨0, 231653122561736880000000⟩)
  | .score2 => (⟨0, 180174654274137021755560⟩, ⟨0, 180174594255032058242096⟩)
  | .score3 => (⟨141565794547137842647368, 0⟩, ⟨141565841705019991897980, 0⟩)
  | .score4 => (⟨188754334816236483095604, 0⟩, ⟨188754397693393390235190, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨180174594255032058242096, 0⟩, ⟨180174654274137021755560, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨38608853760289480000000, 0⟩, ⟨38608866621530300000000, 0⟩)

def priceD6Chunk162_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk144 compactSamplesD6Chunk144_checked ⟨0, by decide⟩]

theorem priceD6Chunk162_ledger : (compactLinkedCheck geometryD6Chunk162 priceD6Chunk162_scores priceD6Chunk162 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk162) 146932807680000000000000 550100634300) = true := by decide +kernel

theorem priceD6Chunk162_checked : compactChargeCheck geometryD6Chunk162 priceD6Chunk162 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk162_ledger).1

theorem priceD6Chunk162_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk162) 146932807680000000000000 550100634300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk162_ledger).2

def priceD6Chunk163 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2895698422110511920000000⟩, ⟨0, 2895695828567671080000000⟩)
  | .score2 => (⟨0, 2252209176026339421874864⟩, ⟨0, 2252207158826986079013736⟩)
  | .score3 => (⟨1930463837450183577205482, 0⟩, ⟨1930465566478700911491468, 0⟩)
  | .score4 => (⟨2252207110565388936219218, 0⟩, ⟨2252209127764699053366332, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2252207158826986079013736, 0⟩, ⟨2252209176026339421874864, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨48261597142794518, 0⟩, ⟨48261640368508532, 0⟩)
  | .rough => (⟨482615971427945180000000, 0⟩, ⟨482616403685085320000000, 0⟩)

def priceD6Chunk163_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk144 compactSamplesD6Chunk144_checked ⟨1, by decide⟩]

theorem priceD6Chunk163_ledger : (compactLinkedCheck geometryD6Chunk163 priceD6Chunk163_scores priceD6Chunk163 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk163) 146932807680000000000000 6774093300300) = true := by decide +kernel

theorem priceD6Chunk163_checked : compactChargeCheck geometryD6Chunk163 priceD6Chunk163 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk163_ledger).1

theorem priceD6Chunk163_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk163) 146932807680000000000000 6774093300300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk163_ledger).2

def priceD6Chunk164 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9429686086145280000000⟩, ⟨0, 9429685622950080000000⟩)
  | .score2 => (⟨0, 7683445582085162326912⟩, ⟨0, 7683445204666966156832⟩)
  | .score3 => (⟨7597223324680804003584, 0⟩, ⟨7597223697822414762396, 0⟩)
  | .score4 => (⟨8381215051413545072496, 0⟩, ⟨8381215463134387870168, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨7683445204666966156832, 0⟩, ⟨7683445582085162326912, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1571614270491680000000, 0⟩, ⟨1571614347690880000000, 0⟩)

def priceD6Chunk164_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk145 compactSamplesD6Chunk145_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk145 compactSamplesD6Chunk145_checked ⟨1, by decide⟩]

theorem priceD6Chunk164_ledger : (compactLinkedCheck geometryD6Chunk164 priceD6Chunk164_scores priceD6Chunk164 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk164) 146932807680000000000000 23123005110) = true := by decide +kernel

theorem priceD6Chunk164_checked : compactChargeCheck geometryD6Chunk164 priceD6Chunk164 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk164_ledger).1

theorem priceD6Chunk164_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk164) 146932807680000000000000 23123005110 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk164_ledger).2

def priceD6Chunk165 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 19097014623243600000000⟩, ⟨0, 19097003824162320000000⟩)
  | .score2 => (⟨0, 15560525694865230528440⟩, ⟨0, 15560516895616496967128⟩)
  | .score3 => (⟨14847926381466210080484, 0⟩, ⟨14847934488805089277692, 0⟩)
  | .score4 => (⟨17332290003377001797852, 0⟩, ⟨17332299997171409253212, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨15560516895616496967128, 0⟩, ⟨15560525694865230528440, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3182833970693720000000, 0⟩, ⟨3182835770540600000000, 0⟩)

def priceD6Chunk165_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk146 compactSamplesD6Chunk146_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk146 compactSamplesD6Chunk146_checked ⟨1, by decide⟩]

theorem priceD6Chunk165_ledger : (compactLinkedCheck geometryD6Chunk165 priceD6Chunk165_scores priceD6Chunk165 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk165) 146932807680000000000000 46893213090) = true := by decide +kernel

theorem priceD6Chunk165_checked : compactChargeCheck geometryD6Chunk165 priceD6Chunk165 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk165_ledger).1

theorem priceD6Chunk165_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk165) 146932807680000000000000 46893213090 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk165_ledger).2

end Goldbach.DS6.Finite
