import Goldbach.DoubleSieve6Data225GeometryD7Part40B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part108
import Goldbach.DoubleSieve6Data225SamplesD7Part109

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk197 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨490856890066500000000, 0⟩, ⟨490856940323320000000, 0⟩)
  | .score2 => (⟨0, 2508822098256632953580⟩, ⟨0, 2508821841388673582250⟩)
  | .score3 => (⟨3926855120532000000000, 0⟩, ⟨3926855522586560000000, 0⟩)
  | .score4 => (⟨22008694151894760977850, 0⟩, ⟨22008696405274519540428, 0⟩)
  | .residual1 => (⟨490856890066500000000, 0⟩, ⟨490856940323320000000, 0⟩)
  | .residual2 => (⟨2508821841388673582250, 0⟩, ⟨2508822098256632953580, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨490856890066500000000, 0⟩, ⟨490856940323320000000, 0⟩)

def priceD7Chunk197_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk216 compactSamplesD7Chunk216_checked ⟨0, by decide⟩]

theorem priceD7Chunk197_ledger : (compactLinkedCheck geometryD7Chunk197 priceD7Chunk197_scores priceD7Chunk197 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk197) 9330821018910720000000000000000 27220783843927800) = true := by decide +kernel

theorem priceD7Chunk197_checked : compactChargeCheck geometryD7Chunk197 priceD7Chunk197 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk197_ledger).1

theorem priceD7Chunk197_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk197) 9330821018910720000000000000000 27220783843927800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk197_ledger).2

def priceD7Chunk198 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨1113671014133520000000, 0⟩, ⟨1113671246217780000000, 0⟩)
  | .score2 => (⟨0, 1154916617657078591190⟩, ⟨0, 1154916376977461979960⟩)
  | .score3 => (⟨3341013042400560000000, 0⟩, ⟨3341013738653340000000, 0⟩)
  | .score4 => (⟨16736733820817270739208, 0⟩, ⟨16736737308680772909562, 0⟩)
  | .residual1 => (⟨1113671014133520000000, 0⟩, ⟨1113671246217780000000, 0⟩)
  | .residual2 => (⟨1154916376977461979960, 0⟩, ⟨1154916617657078591190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨371223671377840000000, 0⟩, ⟨371223748739260000000, 0⟩)

def priceD7Chunk198_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk217 compactSamplesD7Chunk217_checked ⟨0, by decide⟩]

theorem priceD7Chunk198_ledger : (compactLinkedCheck geometryD7Chunk198 priceD7Chunk198_scores priceD7Chunk198 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk198) 9330821018910720000000000000000 20585310684901200) = true := by decide +kernel

theorem priceD7Chunk198_checked : compactChargeCheck geometryD7Chunk198 priceD7Chunk198 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk198_ledger).1

theorem priceD7Chunk198_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk198) 9330821018910720000000000000000 20585310684901200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk198_ledger).2

def priceD7Chunk199 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨1125948589813300000000, 0⟩, ⟨1125948698307300000000, 0⟩)
  | .score2 => (⟨0, 250209783471156005490⟩, ⟨0, 250209759361478283290⟩)
  | .score3 => (⟨2251897179626600000000, 0⟩, ⟨2251897396614600000000, 0⟩)
  | .score4 => (⟨10208598558464744663170, 0⟩, ⟨10208599542143486323770, 0⟩)
  | .residual1 => (⟨1125948589813300000000, 0⟩, ⟨1125948698307300000000, 0⟩)
  | .residual2 => (⟨250209759361478283290, 0⟩, ⟨250209783471156005490, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨225189717962660000000, 0⟩, ⟨225189739661460000000, 0⟩)

def priceD7Chunk199_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk218 compactSamplesD7Chunk218_checked ⟨0, by decide⟩]

theorem priceD7Chunk199_ledger : (compactLinkedCheck geometryD7Chunk199 priceD7Chunk199_scores priceD7Chunk199 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk199) 9330821018910720000000000000000 12486964652505000) = true := by decide +kernel

theorem priceD7Chunk199_checked : compactChargeCheck geometryD7Chunk199 priceD7Chunk199 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk199_ledger).1

theorem priceD7Chunk199_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk199) 9330821018910720000000000000000 12486964652505000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk199_ledger).2

end Goldbach.DS6.Finite
