import Goldbach.DoubleSieve6Data225GeometryD6Part23B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part52

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk114 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 61073436000886170000000⟩, ⟨0, 61073393865204150000000⟩)
  | .score2 => (⟨0, 207946280046751166488986⟩, ⟨0, 207946128115014594049286⟩)
  | .score3 => (⟨162862383640544400000000, 0⟩, ⟨162862496002363120000000, 0⟩)
  | .score4 => (⟨414953525281682663969246, 0⟩, ⟨414953866936286407003410, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨207946128115014594049286, 0⟩, ⟨207946280046751166488986, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨46050896734140280000000, 0⟩, ⟨46050933585000960000000, 0⟩)

def priceD6Chunk114_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk103 compactSamplesD6Chunk103_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk103 compactSamplesD6Chunk103_checked ⟨1, by decide⟩]

theorem priceD6Chunk114_ledger : (compactLinkedCheck geometryD6Chunk114 priceD6Chunk114_scores priceD6Chunk114 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk114) 146932807680000000000000 589339360800) = true := by decide +kernel

theorem priceD6Chunk114_checked : compactChargeCheck geometryD6Chunk114 priceD6Chunk114 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk114_ledger).1

theorem priceD6Chunk114_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk114) 146932807680000000000000 589339360800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk114_ledger).2

def priceD6Chunk115 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 47084735865415680000000⟩, ⟨0, 47084726744859420000000⟩)
  | .score2 => (⟨0, 153461317742154933504000⟩, ⟨0, 153461288015905938463500⟩)
  | .score3 => (⟨73591630006786180000000, 0⟩, ⟨73591644195808240000000, 0⟩)
  | .score4 => (⟨270683139135255399128468, 0⟩, ⟨270683191602981741196832, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨153461288015905938463500, 0⟩, ⟨153461317742154933504000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨31389817829906280000000, 0⟩, ⟨31389823910277120000000, 0⟩)

def priceD6Chunk115_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk104 compactSamplesD6Chunk104_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk104 compactSamplesD6Chunk104_checked ⟨1, by decide⟩]

theorem priceD6Chunk115_ledger : (compactLinkedCheck geometryD6Chunk115 priceD6Chunk115_scores priceD6Chunk115 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk115) 146932807680000000000000 402174449820) = true := by decide +kernel

theorem priceD6Chunk115_checked : compactChargeCheck geometryD6Chunk115 priceD6Chunk115 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk115_ledger).1

theorem priceD6Chunk115_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk115) 146932807680000000000000 402174449820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk115_ledger).2

end Goldbach.DS6.Finite
