import Goldbach.DoubleSieve6Data225GeometryD7Part41C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part111
import Goldbach.DoubleSieve6Data225SamplesD7Part112

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk203 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1478684294200110000000⟩, ⟨0, 1478684130733500000000⟩)
  | .score2 => (⟨0, 5038475271689396347810⟩, ⟨0, 5038474714692561078500⟩)
  | .score3 => (⟨5421841812689500000000, 0⟩, ⟨5421842412067070000000, 0⟩)
  | .score4 => (⟨44200128984186554228100, 0⟩, ⟨44200133870453402188146, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5038474714692561078500, 0⟩, ⟨5038475271689396347810, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨985789420489000000000, 0⟩, ⟨985789529466740000000, 0⟩)

def priceD7Chunk203_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk222 compactSamplesD7Chunk222_checked ⟨0, by decide⟩]

theorem priceD7Chunk203_ledger : (compactLinkedCheck geometryD7Chunk203 priceD7Chunk203_scores priceD7Chunk203 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk203) 9330821018910720000000000000000 54441567687855600) = true := by decide +kernel

theorem priceD7Chunk203_checked : compactChargeCheck geometryD7Chunk203 priceD7Chunk203 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk203_ledger).1

theorem priceD7Chunk203_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk203) 9330821018910720000000000000000 54441567687855600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk203_ledger).2

def priceD7Chunk204 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨372738940769820000000, 0⟩, ⟨372739018736580000000, 0⟩)
  | .score2 => (⟨0, 2319261567989991651540⟩, ⟨0, 2319261082864204011660⟩)
  | .score3 => (⟨4845606230007660000000, 0⟩, ⟨4845607243575540000000, 0⟩)
  | .score4 => (⟨33610100418236700686868, 0⟩, ⟨33610107448547586564492, 0⟩)
  | .residual1 => (⟨372738940769820000000, 0⟩, ⟨372739018736580000000, 0⟩)
  | .residual2 => (⟨2319261082864204011660, 0⟩, ⟨2319261567989991651540, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨745477881539640000000, 0⟩, ⟨745478037473160000000, 0⟩)

def priceD7Chunk204_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk223 compactSamplesD7Chunk223_checked ⟨0, by decide⟩]

theorem priceD7Chunk204_ledger : (compactLinkedCheck geometryD7Chunk204 priceD7Chunk204_scores priceD7Chunk204 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk204) 9330821018910720000000000000000 41170621369802400) = true := by decide +kernel

theorem priceD7Chunk204_checked : compactChargeCheck geometryD7Chunk204 priceD7Chunk204 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk204_ledger).1

theorem priceD7Chunk204_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk204) 9330821018910720000000000000000 41170621369802400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk204_ledger).2

def priceD7Chunk205 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨1130419833402350000000, 0⟩, ⟨1130419970832350000000, 0⟩)
  | .score2 => (⟨0, 502406790928653798110⟩, ⟨0, 502406729848907280110⟩)
  | .score3 => (⟨3391259500207050000000, 0⟩, ⟨3391259912497050000000, 0⟩)
  | .score4 => (⟨20498275651545868645030, 0⟩, ⟨20498278143609383059030, 0⟩)
  | .residual1 => (⟨1130419833402350000000, 0⟩, ⟨1130419970832350000000, 0⟩)
  | .residual2 => (⟨502406729848907280110, 0⟩, ⟨502406790928653798110, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨452167933360940000000, 0⟩, ⟨452167988332940000000, 0⟩)

def priceD7Chunk205_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk224 compactSamplesD7Chunk224_checked ⟨0, by decide⟩]

theorem priceD7Chunk205_ledger : (compactLinkedCheck geometryD7Chunk205 priceD7Chunk205_scores priceD7Chunk205 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk205) 9330821018910720000000000000000 24973929305010000) = true := by decide +kernel

theorem priceD7Chunk205_checked : compactChargeCheck geometryD7Chunk205 priceD7Chunk205 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk205_ledger).1

theorem priceD7Chunk205_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk205) 9330821018910720000000000000000 24973929305010000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk205_ledger).2

end Goldbach.DS6.Finite
