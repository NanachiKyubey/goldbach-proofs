import Goldbach.DoubleSieve6Data225GeometryD6Part32
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part69
import Goldbach.DoubleSieve6Data225SamplesD6Part70
import Goldbach.DoubleSieve6Data225SamplesD6Part71

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk156 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1131047071961950200000000⟩, ⟨0, 1131046812658429200000000⟩)
  | .score2 => (⟨0, 807429877237731286371396⟩, ⟨0, 807429688890602209455120⟩)
  | .score3 => (⟨339817282415437789328334, 0⟩, ⟨339817371511264324925194, 0⟩)
  | .score4 => (⟨1002910314419279532681144, 0⟩, ⟨1002910543734250122077666, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨807429688890602209455120, 0⟩, ⟨807429877237731286371396, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨188507802109738200000000, 0⟩, ⟨188507845326991700000000, 0⟩)

def priceD6Chunk156_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk138 compactSamplesD6Chunk138_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk138 compactSamplesD6Chunk138_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk139 compactSamplesD6Chunk139_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk139 compactSamplesD6Chunk139_checked ⟨1, by decide⟩]

theorem priceD6Chunk156_ledger : (compactLinkedCheck geometryD6Chunk156 priceD6Chunk156_scores priceD6Chunk156 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk156) 146932807680000000000000 2609616157200) = true := by decide +kernel

theorem priceD6Chunk156_checked : compactChargeCheck geometryD6Chunk156 priceD6Chunk156 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk156_ledger).1

theorem priceD6Chunk156_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk156) 146932807680000000000000 2609616157200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk156_ledger).2

def priceD6Chunk157 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1553904410961484440000000⟩, ⟨0, 1553904048234775200000000⟩)
  | .score2 => (⟨0, 1151039930327815464827820⟩, ⟨0, 1151039661641451499035600⟩)
  | .score3 => (⟨598717947878504145809360, 0⟩, ⟨598718085784924299390816, 0⟩)
  | .score4 => (⟨1378286198122826999524520, 0⟩, ⟨1378286521089775034636078, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1151039661641451499035600, 0⟩, ⟨1151039930327815464827820, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨258984008039129200000000, 0⟩, ⟨258984068493580740000000, 0⟩)

def priceD6Chunk157_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk140 compactSamplesD6Chunk140_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk140 compactSamplesD6Chunk140_checked ⟨1, by decide⟩]

theorem priceD6Chunk157_ledger : (compactLinkedCheck geometryD6Chunk157 priceD6Chunk157_scores priceD6Chunk157 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk157) 146932807680000000000000 3601821937050) = true := by decide +kernel

theorem priceD6Chunk157_checked : compactChargeCheck geometryD6Chunk157 priceD6Chunk157 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk157_ledger).1

theorem priceD6Chunk157_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk157) 146932807680000000000000 3601821937050 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk157_ledger).2

def priceD6Chunk158 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3613247791353509280000000⟩, ⟨0, 3613245392795242920000000⟩)
  | .score2 => (⟨0, 2505856510295582203264524⟩, ⟨0, 2505854837516135636532500⟩)
  | .score3 => (⟨1038821933251104113412618, 0⟩, ⟨1038822664846037337441512, 0⟩)
  | .score4 => (⟨3079409834864151636915814, 0⟩, ⟨3079411870799628793669564, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2505854837516135636532500, 0⟩, ⟨2505856510295582203264524, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨602207565465873820000000, 0⟩, ⟨602207965225584880000000, 0⟩)

def priceD6Chunk158_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk141 compactSamplesD6Chunk141_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk141 compactSamplesD6Chunk141_checked ⟨1, by decide⟩]

theorem priceD6Chunk158_ledger : (compactLinkedCheck geometryD6Chunk158 priceD6Chunk158_scores priceD6Chunk158 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk158) 146932807680000000000000 8163845316000) = true := by decide +kernel

theorem priceD6Chunk158_checked : compactChargeCheck geometryD6Chunk158 priceD6Chunk158 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk158_ledger).1

theorem priceD6Chunk158_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk158) 146932807680000000000000 8163845316000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk158_ledger).2

end Goldbach.DS6.Finite
