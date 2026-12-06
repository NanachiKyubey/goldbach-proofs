import Goldbach.DoubleSieve6Data225GeometryD6Part53B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part112

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk262 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3416570035927339850000000⟩, ⟨0, 3416566965700579380000000⟩)
  | .score2 => (⟨0, 1278715783245853062999460⟩, ⟨0, 1278714634155573784946568⟩)
  | .score3 => (⟨899096497993479506303592, 0⟩, ⟨899097305947825519950740, 0⟩)
  | .score4 => (⟨1438554260126888582062572, 0⟩, ⟨1438555552853719394827590, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1278714634155573784946568, 0⟩, ⟨1278715783245853062999460, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨359638627968482040000000, 0⟩, ⟨359638951150246300000000, 0⟩)

def priceD6Chunk262_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk223 compactSamplesD6Chunk223_checked ⟨0, by decide⟩]

theorem priceD6Chunk262_ledger : (compactLinkedCheck geometryD6Chunk262 priceD6Chunk262_scores priceD6Chunk262 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk262) 146932807680000000000000 5433772921200) = true := by decide +kernel

theorem priceD6Chunk262_checked : compactChargeCheck geometryD6Chunk262 priceD6Chunk262 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk262_ledger).1

theorem priceD6Chunk262_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk262) 146932807680000000000000 5433772921200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk262_ledger).2

def priceD6Chunk263 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7757864570692292200000000⟩, ⟨0, 7757858291497391920000000⟩)
  | .score2 => (⟨0, 2903527153405913309403920⟩, ⟨0, 2903524803298776434758112⟩)
  | .score3 => (⟨2041541492333875947423328, 0⟩, ⟨2041543144753454353846480, 0⟩)
  | .score4 => (⟨3266466077419869855981648, 0⟩, ⟨3266468721290944138462680, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2903524803298776434758112, 0⟩, ⟨2903527153405913309403920, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨816616662262883360000000, 0⟩, ⟨816617323230767600000000, 0⟩)

def priceD6Chunk263_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk223 compactSamplesD6Chunk223_checked ⟨1, by decide⟩]

theorem priceD6Chunk263_ledger : (compactLinkedCheck geometryD6Chunk263 priceD6Chunk263_scores priceD6Chunk263 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk263) 146932807680000000000000 12266096238900) = true := by decide +kernel

theorem priceD6Chunk263_checked : compactChargeCheck geometryD6Chunk263 priceD6Chunk263 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk263_ledger).1

theorem priceD6Chunk263_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk263) 146932807680000000000000 12266096238900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk263_ledger).2

def priceD6Chunk264 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2002169021064304320000000⟩, ⟨0, 2002168719418410590000000⟩)
  | .score2 => (⟨0, 749349523363692178426752⟩, ⟨0, 749349410467026455852524⟩)
  | .score3 => (⟨526886462959187641191356, 0⟩, ⟨526886542339679640751488, 0⟩)
  | .score4 => (⟨765741587282109071439294, 0⟩, ⟨765741702648413230379712, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨749349410467026455852524, 0⟩, ⟨749349523363692178426752, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨210754602044043220000000, 0⟩, ⟨210754633796242560000000, 0⟩)

def priceD6Chunk264_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk224 compactSamplesD6Chunk224_checked ⟨0, by decide⟩]

theorem priceD6Chunk264_ledger : (compactLinkedCheck geometryD6Chunk264 priceD6Chunk264_scores priceD6Chunk264 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk264) 146932807680000000000000 3178291429800) = true := by decide +kernel

theorem priceD6Chunk264_checked : compactChargeCheck geometryD6Chunk264 priceD6Chunk264 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk264_ledger).1

theorem priceD6Chunk264_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk264) 146932807680000000000000 3178291429800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk264_ledger).2

def priceD6Chunk265 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 817226476454089800000000⟩, ⟨0, 817225966077288800000000⟩)
  | .score2 => (⟨0, 290569303070754009556716⟩, ⟨0, 290569121603516171745296⟩)
  | .score3 => (⟨163445176870938438454224, 0⟩, ⟨163445278946288430918204, 0⟩)
  | .score4 => (⟨326890329225097894589784, 0⟩, ⟨326890533375782568213714, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨290569121603516171745296, 0⟩, ⟨290569303070754009556716, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨81722596607728880000000, 0⟩, ⟨81722647645408980000000, 0⟩)

def priceD6Chunk265_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk224 compactSamplesD6Chunk224_checked ⟨1, by decide⟩]

theorem priceD6Chunk265_ledger : (compactLinkedCheck geometryD6Chunk265 priceD6Chunk265_scores priceD6Chunk265 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk265) 146932807680000000000000 1243096024050) = true := by decide +kernel

theorem priceD6Chunk265_checked : compactChargeCheck geometryD6Chunk265 priceD6Chunk265 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk265_ledger).1

theorem priceD6Chunk265_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk265) 146932807680000000000000 1243096024050 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk265_ledger).2

end Goldbach.DS6.Finite
