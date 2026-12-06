import Goldbach.DoubleSieve6Data225GeometryD6Part55
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part114
import Goldbach.DoubleSieve6Data225SamplesD6Part115

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk271 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 398677477492346600000000⟩, ⟨0, 398677216327010600000000⟩)
  | .score2 => (⟨0, 141751937954331842148572⟩, ⟨0, 141751845095581111227452⟩)
  | .score3 => (⟨79735435291857793459788, 0⟩, ⟨79735487524919770153068, 0⟩)
  | .score4 => (⟨159470858623399097109258, 0⟩, ⟨159470963089515215535738, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨141751845095581111227452, 0⟩, ⟨141751937954331842148572, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨39867721632701060000000, 0⟩, ⟨39867747749234660000000, 0⟩)

def priceD6Chunk271_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk228 compactSamplesD6Chunk228_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk228 compactSamplesD6Chunk228_checked ⟨1, by decide⟩]

theorem priceD6Chunk271_ledger : (compactLinkedCheck geometryD6Chunk271 priceD6Chunk271_scores priceD6Chunk271 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk271) 146932807680000000000000 618871881600) = true := by decide +kernel

theorem priceD6Chunk271_checked : compactChargeCheck geometryD6Chunk271 priceD6Chunk271 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk271_ledger).1

theorem priceD6Chunk271_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk271) 146932807680000000000000 618871881600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk271_ledger).2

def priceD6Chunk272 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 401775669731764200000000⟩, ⟨0, 401775395650904600000000⟩)
  | .score2 => (⟨0, 142853516997258707471964⟩, ⟨0, 142853419546323558432932⟩)
  | .score3 => (⟨80355071094673006981908, 0⟩, ⟨80355125910839445364716, 0⟩)
  | .score4 => (⟨160710130136084144436678, 0⟩, ⟨160710239768408798776506, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨142853419546323558432932, 0⟩, ⟨142853516997258707471964, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨40177539565090460000000, 0⟩, ⟨40177566973176420000000, 0⟩)

def priceD6Chunk272_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk229 compactSamplesD6Chunk229_checked ⟨0, by decide⟩]

theorem priceD6Chunk272_ledger : (compactLinkedCheck geometryD6Chunk272 priceD6Chunk272_scores priceD6Chunk272 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk272) 146932807680000000000000 624567132000) = true := by decide +kernel

theorem priceD6Chunk272_checked : compactChargeCheck geometryD6Chunk272 priceD6Chunk272 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk272_ledger).1

theorem priceD6Chunk272_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk272) 146932807680000000000000 624567132000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk272_ledger).2

def priceD6Chunk273 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 651697526876343000000000⟩, ⟨0, 651696873702006000000000⟩)
  | .score2 => (⟨0, 231714587881479423429060⟩, ⟨0, 231714355641803698172520⟩)
  | .score3 => (⟨130339361706463725959880, 0⟩, ⟨130339492341318062473140, 0⟩)
  | .score4 => (⟨260678703862021240859580, 0⟩, ⟨260678965131710318655990, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨231714355641803698172520, 0⟩, ⟨231714587881479423429060, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨65169687370200600000000, 0⟩, ⟨65169752687634300000000, 0⟩)

def priceD6Chunk273_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk229 compactSamplesD6Chunk229_checked ⟨1, by decide⟩]

theorem priceD6Chunk273_ledger : (compactLinkedCheck geometryD6Chunk273 priceD6Chunk273_scores priceD6Chunk273 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk273) 146932807680000000000000 1011425032800) = true := by decide +kernel

theorem priceD6Chunk273_checked : compactChargeCheck geometryD6Chunk273 priceD6Chunk273 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk273_ledger).1

theorem priceD6Chunk273_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk273) 146932807680000000000000 1011425032800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk273_ledger).2

end Goldbach.DS6.Finite
