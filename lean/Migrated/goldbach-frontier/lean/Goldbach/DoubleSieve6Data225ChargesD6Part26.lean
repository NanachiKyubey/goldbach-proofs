import Goldbach.DoubleSieve6Data225GeometryD6Part26
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part56
import Goldbach.DoubleSieve6Data225SamplesD6Part57

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk126 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 460432115774850900000000⟩, ⟨0, 460431728936290860000000⟩)
  | .score2 => (⟨0, 750333605136740459791250⟩, ⟨0, 750332974733340227272750⟩)
  | .score3 => (⟨537170350425672670000000, 0⟩, ⟨537170801737326050000000, 0⟩)
  | .score4 => (⟨1263628834977516769083686, 0⟩, ⟨1263629896634062630984090, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨750332974733340227272750, 0⟩, ⟨750333605136740459791250, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨153477242978763620000000, 0⟩, ⟨153477371924950300000000, 0⟩)

def priceD6Chunk126_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk112 compactSamplesD6Chunk112_checked ⟨0, by decide⟩]

theorem priceD6Chunk126_ledger : (compactLinkedCheck geometryD6Chunk126 priceD6Chunk126_scores priceD6Chunk126 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk126) 146932807680000000000000 2007486735120) = true := by decide +kernel

theorem priceD6Chunk126_checked : compactChargeCheck geometryD6Chunk126 priceD6Chunk126 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk126_ledger).1

theorem priceD6Chunk126_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk126) 146932807680000000000000 2007486735120 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk126_ledger).2

def priceD6Chunk127 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 175570186922815440000000⟩, ⟨0, 175570140784216140000000⟩)
  | .score2 => (⟨0, 286114297406538623141000⟩, ⟨0, 286114222217731494714750⟩)
  | .score3 => (⟨117046760522810760000000, 0⟩, ⟨117046791281876960000000, 0⟩)
  | .score4 => (⟨468837125651524757101578, 0⟩, ⟨468837248858626948729688, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨286114222217731494714750, 0⟩, ⟨286114297406538623141000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨58523380261405380000000, 0⟩, ⟨58523395640938480000000, 0⟩)

def priceD6Chunk127_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk112 compactSamplesD6Chunk112_checked ⟨1, by decide⟩]

theorem priceD6Chunk127_ledger : (compactLinkedCheck geometryD6Chunk127 priceD6Chunk127_scores priceD6Chunk127 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk127) 146932807680000000000000 758332391940) = true := by decide +kernel

theorem priceD6Chunk127_checked : compactChargeCheck geometryD6Chunk127 priceD6Chunk127 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk127_ledger).1

theorem priceD6Chunk127_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk127) 146932807680000000000000 758332391940 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk127_ledger).2

def priceD6Chunk128 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 262388690435682840000000⟩, ⟨0, 262388420111027760000000⟩)
  | .score2 => (⟨0, 427596262937459796813500⟩, ⟨0, 427595822408517409339000⟩)
  | .score3 => (⟨437314033518379600000000, 0⟩, ⟨437314484059471400000000, 0⟩)
  | .score4 => (⟨739546353880283684545800, 0⟩, ⟨739547115795054708989700, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨427595822408517409339000, 0⟩, ⟨427596262937459796813500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨87462806703675920000000, 0⟩, ⟨87462896811894280000000, 0⟩)

def priceD6Chunk128_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk113 compactSamplesD6Chunk113_checked ⟨0, by decide⟩]

theorem priceD6Chunk128_ledger : (compactLinkedCheck geometryD6Chunk128 priceD6Chunk128_scores priceD6Chunk128 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk128) 146932807680000000000000 1156311458640) = true := by decide +kernel

theorem priceD6Chunk128_checked : compactChargeCheck geometryD6Chunk128 priceD6Chunk128 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk128_ledger).1

theorem priceD6Chunk128_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk128) 146932807680000000000000 1156311458640 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk128_ledger).2

def priceD6Chunk129 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 342413507435353680000000⟩, ⟨0, 342413292569555940000000⟩)
  | .score2 => (⟨0, 558007038777285888077000⟩, ⟨0, 558006688625714971872250⟩)
  | .score3 => (⟨513619938854333910000000, 0⟩, ⟨513620261153030520000000, 0⟩)
  | .score4 => (⟨879268062045818894820234, 0⟩, ⟨879268613790268302845448, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨558006688625714971872250, 0⟩, ⟨558007038777285888077000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨114137764189851980000000, 0⟩, ⟨114137835811784560000000, 0⟩)

def priceD6Chunk129_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk113 compactSamplesD6Chunk113_checked ⟨1, by decide⟩]

theorem priceD6Chunk129_ledger : (compactLinkedCheck geometryD6Chunk129 priceD6Chunk129_scores priceD6Chunk129 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk129) 146932807680000000000000 1516664783880) = true := by decide +kernel

theorem priceD6Chunk129_checked : compactChargeCheck geometryD6Chunk129 priceD6Chunk129 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk129_ledger).1

theorem priceD6Chunk129_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk129) 146932807680000000000000 1516664783880 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk129_ledger).2

end Goldbach.DS6.Finite
