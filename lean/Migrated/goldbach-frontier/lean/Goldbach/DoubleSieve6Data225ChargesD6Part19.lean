import Goldbach.DoubleSieve6Data225GeometryD6Part19
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part38
import Goldbach.DoubleSieve6Data225SamplesD6Part39

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk091 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 42701003985999040000000⟩, ⟨0, 42700999034915680000000⟩)
  | .score2 => (⟨0, 32025744449298482800192⟩, ⟨0, 32025740735986953016864⟩)
  | .score3 => (⟨13344062198411150000000, 0⟩, ⟨13344063745624700000000, 0⟩)
  | .score4 => (⟨34398012885296283458428, 0⟩, ⟨34398016873667353516984, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨32025740735986953016864, 0⟩, ⟨32025744449298482800192, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5337624879364460000000, 0⟩, ⟨5337625498249880000000, 0⟩)

def priceD6Chunk091_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk075 compactSamplesD6Chunk075_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk075 compactSamplesD6Chunk075_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk076 compactSamplesD6Chunk076_checked ⟨0, by decide⟩]

theorem priceD6Chunk091_ledger : (compactLinkedCheck geometryD6Chunk091 priceD6Chunk091_scores priceD6Chunk091 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk091) 146932807680000000000000 77170060800) = true := by decide +kernel

theorem priceD6Chunk091_checked : compactChargeCheck geometryD6Chunk091 priceD6Chunk091 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk091_ledger).1

theorem priceD6Chunk091_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk091) 146932807680000000000000 77170060800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk091_ledger).2

def priceD6Chunk092 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 172300537079032640000000⟩, ⟨0, 172300421940868320000000⟩)
  | .score2 => (⟨0, 132727104649128950291028⟩, ⟨0, 132727015270021262696892⟩)
  | .score3 => (⟨77480583822758820000000, 0⟩, ⟨77480640225612670000000, 0⟩)
  | .score4 => (⟨135295771889716705342416, 0⟩, ⟨135295861614359094999988, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨132727015270021262696892, 0⟩, ⟨132727104649128950291028, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨15757801310824980, 0⟩, ⟨15757814925609980, 0⟩)
  | .rough => (⟨21537552742608540000000, 0⟩, ⟨21537567134879080000000, 0⟩)

def priceD6Chunk092_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk076 compactSamplesD6Chunk076_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk077 compactSamplesD6Chunk077_checked ⟨0, by decide⟩]

theorem priceD6Chunk092_ledger : (compactLinkedCheck geometryD6Chunk092 priceD6Chunk092_scores priceD6Chunk092 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk092) 146932807680000000000000 314859182400) = true := by decide +kernel

theorem priceD6Chunk092_checked : compactChargeCheck geometryD6Chunk092 priceD6Chunk092 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk092_ledger).1

theorem priceD6Chunk092_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk092) 146932807680000000000000 314859182400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk092_ledger).2

def priceD6Chunk093 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 82584609431457280000000⟩, ⟨0, 82584542187693600000000⟩)
  | .score2 => (⟨0, 64232457255920971954496⟩, ⟨0, 64232404955229523051020⟩)
  | .score3 => (⟨41292271093846800000000, 0⟩, ⟨41292304715728640000000, 0⟩)
  | .score4 => (⟨64232394632161749589320, 0⟩, ⟨64232446932844793022336, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨64232404955229523051020, 0⟩, ⟨64232457255920971954496, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨10323067773461700, 0⟩, ⟨10323076178932160, 0⟩)
  | .rough => (⟨10323067773461700000000, 0⟩, ⟨10323076178932160000000, 0⟩)

def priceD6Chunk093_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk077 compactSamplesD6Chunk077_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk078 compactSamplesD6Chunk078_checked ⟨0, by decide⟩]

theorem priceD6Chunk093_ledger : (compactLinkedCheck geometryD6Chunk093 priceD6Chunk093_scores priceD6Chunk093 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk093) 146932807680000000000000 153095443200) = true := by decide +kernel

theorem priceD6Chunk093_checked : compactChargeCheck geometryD6Chunk093 priceD6Chunk093 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk093_ledger).1

theorem priceD6Chunk093_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk093) 146932807680000000000000 153095443200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk093_ledger).2

def priceD6Chunk094 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 59769697920587680000000⟩, ⟨0, 59769647926998720000000⟩)
  | .score2 => (⟨0, 46487530707157228325276⟩, ⟨0, 46487491823264841469704⟩)
  | .score3 => (⟨29884823963499360000000, 0⟩, ⟨29884848960293840000000, 0⟩)
  | .score4 => (⟨46487484352058850594864, 0⟩, ⟨46487523235944988251816, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨46487491823264841469704, 0⟩, ⟨46487530707157228325276, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨7471205990874840, 0⟩, ⟨7471212240073460, 0⟩)
  | .rough => (⟨7471205990874840000000, 0⟩, ⟨7471212240073460000000, 0⟩)

def priceD6Chunk094_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk078 compactSamplesD6Chunk078_checked ⟨1, by decide⟩]

theorem priceD6Chunk094_ledger : (compactLinkedCheck geometryD6Chunk094 priceD6Chunk094_scores priceD6Chunk094 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk094) 146932807680000000000000 110776377600) = true := by decide +kernel

theorem priceD6Chunk094_checked : compactChargeCheck geometryD6Chunk094 priceD6Chunk094 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk094_ledger).1

theorem priceD6Chunk094_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk094) 146932807680000000000000 110776377600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk094_ledger).2

end Goldbach.DS6.Finite
