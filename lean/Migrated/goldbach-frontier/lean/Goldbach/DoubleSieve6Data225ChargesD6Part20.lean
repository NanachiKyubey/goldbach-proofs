import Goldbach.DoubleSieve6Data225GeometryD6Part20
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part40
import Goldbach.DoubleSieve6Data225SamplesD6Part41

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk096 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 275640321441364020000000⟩, ⟨0, 275640069721087800000000⟩)
  | .score2 => (⟨0, 190566098473675210815868⟩, ⟨0, 190565924444887640396520⟩)
  | .score3 => (⟨91880023240362600000000, 0⟩, ⟨91880107147121340000000, 0⟩)
  | .score4 => (⟨190565893818213226942320, 0⟩, ⟨190566067846972828442088, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨190565924444887640396520, 0⟩, ⟨190566098473675210815868, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨30626674413454200, 0⟩, ⟨30626702382373780, 0⟩)
  | .rough => (⟨30626674413454200000000, 0⟩, ⟨30626702382373780000000, 0⟩)

def priceD6Chunk096_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk079 compactSamplesD6Chunk079_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk080 compactSamplesD6Chunk080_checked ⟨0, by decide⟩]

theorem priceD6Chunk096_ledger : (compactLinkedCheck geometryD6Chunk096 priceD6Chunk096_scores priceD6Chunk096 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk096) 146932807680000000000000 453640824000) = true := by decide +kernel

theorem priceD6Chunk096_checked : compactChargeCheck geometryD6Chunk096 priceD6Chunk096 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk096_ledger).1

theorem priceD6Chunk096_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk096) 146932807680000000000000 453640824000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk096_ledger).2

def priceD6Chunk097 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 72345622114798020000000⟩, ⟨0, 72345551251284000000000⟩)
  | .score2 => (⟨0, 50016713360279089431468⟩, ⟨0, 50016664368232786805600⟩)
  | .score3 => (⟨24115183750428000000000, 0⟩, ⟨24115207371599340000000, 0⟩)
  | .score4 => (⟨50016656329838203329600, 0⟩, ⟨50016705321876632231688, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨50016664368232786805600, 0⟩, ⟨50016713360279089431468, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨8038394583476000, 0⟩, ⟨8038402457199780, 0⟩)
  | .rough => (⟨8038394583476000000000, 0⟩, ⟨8038402457199780000000, 0⟩)

def priceD6Chunk097_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk080 compactSamplesD6Chunk080_checked ⟨1, by decide⟩]

theorem priceD6Chunk097_ledger : (compactLinkedCheck geometryD6Chunk097 priceD6Chunk097_scores priceD6Chunk097 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk097) 146932807680000000000000 119489126400) = true := by decide +kernel

theorem priceD6Chunk097_checked : compactChargeCheck geometryD6Chunk097 priceD6Chunk097 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk097_ledger).1

theorem priceD6Chunk097_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk097) 146932807680000000000000 119489126400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk097_ledger).2

def priceD6Chunk098 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 810878874195927420000000⟩, ⟨0, 810878551796194380000000⟩)
  | .score2 => (⟨0, 560607470569634225425428⟩, ⟨0, 560607247676049741426692⟩)
  | .score3 => (⟨270292850598731460000000, 0⟩, ⟨270292958065309140000000, 0⟩)
  | .score4 => (⟨560607157578432875182872, 0⟩, ⟨560607380471981536989048, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨560607247676049741426692, 0⟩, ⟨560607470569634225425428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨90097616866243820, 0⟩, ⟨90097652688436380, 0⟩)
  | .rough => (⟨90097616866243820000000, 0⟩, ⟨90097652688436380000000, 0⟩)

def priceD6Chunk098_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk081 compactSamplesD6Chunk081_checked ⟨0, by decide⟩]

theorem priceD6Chunk098_ledger : (compactLinkedCheck geometryD6Chunk098 priceD6Chunk098_scores priceD6Chunk098 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk098) 146932807680000000000000 1332028152000) = true := by decide +kernel

theorem priceD6Chunk098_checked : compactChargeCheck geometryD6Chunk098 priceD6Chunk098 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk098_ledger).1

theorem priceD6Chunk098_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk098) 146932807680000000000000 1332028152000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk098_ledger).2

end Goldbach.DS6.Finite
