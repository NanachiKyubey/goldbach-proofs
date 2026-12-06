import Goldbach.DoubleSieve6Data225GeometryD6Part08
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part19
import Goldbach.DoubleSieve6Data225SamplesD6Part20
import Goldbach.DoubleSieve6Data225SamplesD6Part21

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk036 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 54647418665148000000000⟩, ⟨0, 54647366152683480000000⟩)
  | .score2 => (⟨0, 113342764718369462549600⟩, ⟨0, 113342655803656631511896⟩)
  | .score3 => (⟨136618415381708700000000, 0⟩, ⟨136618546662870000000000, 0⟩)
  | .score4 => (⟨180133837990680919950484, 0⟩, ⟨180134011087253404488400, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨113342655803656631511896, 0⟩, ⟨113342764718369462549600, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨18215788717561160000000, 0⟩, ⟨18215806221716000000000, 0⟩)

def priceD6Chunk036_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk038 compactSamplesD6Chunk038_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk038 compactSamplesD6Chunk038_checked ⟨1, by decide⟩]

theorem priceD6Chunk036_ledger : (compactLinkedCheck geometryD6Chunk036 priceD6Chunk036_scores priceD6Chunk036 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk036) 146932807680000000000000 240800817600) = true := by decide +kernel

theorem priceD6Chunk036_checked : compactChargeCheck geometryD6Chunk036 priceD6Chunk036 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk036_ledger).1

theorem priceD6Chunk036_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk036) 146932807680000000000000 240800817600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk036_ledger).2

def priceD6Chunk037 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 11408278060956300000000⟩, ⟨0, 11408276723011260000000⟩)
  | .score2 => (⟨0, 23043080469341299644128⟩, ⟨0, 23043078003142418096600⟩)
  | .score3 => (⟨32659184203328250000000, 0⟩, ⟨32659187435519670000000, 0⟩)
  | .score4 => (⟨36149585933591914490800, 0⟩, ⟨36149590424183187923284, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨23043078003142418096600, 0⟩, ⟨23043080469341299644128, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3802758907670420000000, 0⟩, ⟨3802759353652100000000, 0⟩)

def priceD6Chunk037_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk039 compactSamplesD6Chunk039_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk039 compactSamplesD6Chunk039_checked ⟨1, by decide⟩]

theorem priceD6Chunk037_ledger : (compactLinkedCheck geometryD6Chunk037 priceD6Chunk037_scores priceD6Chunk037 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk037) 146932807680000000000000 51031814400) = true := by decide +kernel

theorem priceD6Chunk037_checked : compactChargeCheck geometryD6Chunk037 priceD6Chunk037 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk037_ledger).1

theorem priceD6Chunk037_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk037) 146932807680000000000000 51031814400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk037_ledger).2

def priceD6Chunk038 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 94857308590562640000000⟩, ⟨0, 94857209077627530000000⟩)
  | .score2 => (⟨0, 50488559252514760429580⟩, ⟨0, 50488398207281943022568⟩)
  | .score3 => (⟨126476278770170040000000, 0⟩, ⟨126476411454083520000000, 0⟩)
  | .score4 => (⟨1539538830101347475983812, 0⟩, ⟨1539539435660919204339506, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨131160551195849114731804, 0⟩, ⟨131160688793945738710752, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨111835350823893960000000, 0⟩, ⟨111835399315856980000000, 0⟩)

def priceD6Chunk038_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk040 compactSamplesD6Chunk040_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk040 compactSamplesD6Chunk040_checked ⟨1, by decide⟩]

theorem priceD6Chunk038_ledger : (compactLinkedCheck geometryD6Chunk038 priceD6Chunk038_scores priceD6Chunk038 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk038) 146932807680000000000000 1341341199000) = true := by decide +kernel

theorem priceD6Chunk038_checked : compactChargeCheck geometryD6Chunk038 priceD6Chunk038 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk038_ledger).1

theorem priceD6Chunk038_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk038) 146932807680000000000000 1341341199000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk038_ledger).2

def priceD6Chunk039 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 971025153049260000000⟩, ⟨0, 971024686390710000000⟩)
  | .score2 => (⟨574810654753523939593032, 0⟩, ⟨574811092190722593721404, 0⟩)
  | .score3 => (⟨1294699581854280000000, 0⟩, ⟨1294700204065680000000, 0⟩)
  | .score4 => (⟨4303281056446660623347310, 0⟩, ⟨4303284480226675061692468, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1342651068170847869028, 0⟩, ⟨1342651713426946308168, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨296262058397998740000000, 0⟩, ⟨296262294888875820000000, 0⟩)

def priceD6Chunk039_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk041 compactSamplesD6Chunk041_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk041 compactSamplesD6Chunk041_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk042 compactSamplesD6Chunk042_checked ⟨0, by decide⟩]

theorem priceD6Chunk039_ledger : (compactLinkedCheck geometryD6Chunk039 priceD6Chunk039_scores priceD6Chunk039 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk039) 146932807680000000000000 3315456442800) = true := by decide +kernel

theorem priceD6Chunk039_checked : compactChargeCheck geometryD6Chunk039 priceD6Chunk039 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk039_ledger).1

theorem priceD6Chunk039_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk039) 146932807680000000000000 3315456442800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk039_ledger).2

end Goldbach.DS6.Finite
