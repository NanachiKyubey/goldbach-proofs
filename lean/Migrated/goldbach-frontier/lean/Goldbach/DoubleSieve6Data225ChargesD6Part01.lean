import Goldbach.DoubleSieve6Data225GeometryD6Part01
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part01
import Goldbach.DoubleSieve6Data225SamplesD6Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 16677303170647500000000⟩, ⟨0, 16677301427567520000000⟩)
  | .score2 => (⟨0, 208526887753420611017856⟩, ⟨0, 208526729095620709810916⟩)
  | .score3 => (⟨385537471286046060000000, 0⟩, ⟨385537783295026800000000, 0⟩)
  | .score4 => (⟨218409524242517761221536, 0⟩, ⟨218409683933216100367740, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨208526729095620709810916, 0⟩, ⟨208526887753420611017856, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨30254287183860708, 0⟩, ⟨30254322951581616, 0⟩)
  | .rough => (⟨27926138276078740000000, 0⟩, ⟨27926159309088120000000, 0⟩)

def priceD6Chunk001_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk001 compactSamplesD6Chunk001_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk001 compactSamplesD6Chunk001_checked ⟨1, by decide⟩]

theorem priceD6Chunk001_ledger : (compactLinkedCheck geometryD6Chunk001 priceD6Chunk001_scores priceD6Chunk001 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk001) 146932807680000000000000 383507783460) = true := by decide +kernel

theorem priceD6Chunk001_checked : compactChargeCheck geometryD6Chunk001 priceD6Chunk001 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk001_ledger).1

theorem priceD6Chunk001_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk001) 146932807680000000000000 383507783460 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk001_ledger).2

def priceD6Chunk002 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 39388772004690030000000⟩, ⟨0, 39388743621091410000000⟩)
  | .score2 => (⟨0, 182741036432832277746956⟩, ⟨0, 182740893930844058612816⟩)
  | .score3 => (⟨319260038690180250000000, 0⟩, ⟨319260293091331470000000, 0⟩)
  | .score4 => (⟨186221211110698645365692, 0⟩, ⟨186221353716478723936280, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨182740893930844058612816, 0⟩, ⟨182741036432832277746956, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨40218761565381204, 0⟩, ⟨40218795415452276, 0⟩)
  | .rough => (⟨24301459419636360000000, 0⟩, ⟨24301478283633420000000, 0⟩)

def priceD6Chunk002_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk002 compactSamplesD6Chunk002_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk002 compactSamplesD6Chunk002_checked ⟨1, by decide⟩]

theorem priceD6Chunk002_ledger : (compactLinkedCheck geometryD6Chunk002 priceD6Chunk002_scores priceD6Chunk002 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk002) 146932807680000000000000 336436783200) = true := by decide +kernel

theorem priceD6Chunk002_checked : compactChargeCheck geometryD6Chunk002 priceD6Chunk002 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk002_ledger).1

theorem priceD6Chunk002_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk002) 146932807680000000000000 336436783200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk002_ledger).2

def priceD6Chunk003 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 54529411408418520000000⟩, ⟨0, 54529380359704860000000⟩)
  | .score2 => (⟨0, 136538375213482132814496⟩, ⟨0, 136538297184572867500680⟩)
  | .score3 => (⟨212751776174181570000000, 0⟩, ⟨212751899236164060000000, 0⟩)
  | .score4 => (⟨139717965404254095119526, 0⟩, ⟨139718044104476384041236, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨136538297184572867500680, 0⟩, ⟨136538375213482132814496, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨26278733898257472, 0⟩, ⟨26278751168039088, 0⟩)
  | .rough => (⟨18176460119901620000000, 0⟩, ⟨18176470469472840000000, 0⟩)

def priceD6Chunk003_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk003 compactSamplesD6Chunk003_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk003 compactSamplesD6Chunk003_checked ⟨1, by decide⟩]

theorem priceD6Chunk003_ledger : (compactLinkedCheck geometryD6Chunk003 priceD6Chunk003_scores priceD6Chunk003 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk003) 146932807680000000000000 252158508000) = true := by decide +kernel

theorem priceD6Chunk003_checked : compactChargeCheck geometryD6Chunk003 priceD6Chunk003 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk003_ledger).1

theorem priceD6Chunk003_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk003) 146932807680000000000000 252158508000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk003_ledger).2

end Goldbach.DS6.Finite
