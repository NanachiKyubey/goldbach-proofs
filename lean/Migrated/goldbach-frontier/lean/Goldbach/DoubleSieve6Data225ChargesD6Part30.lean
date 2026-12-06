import Goldbach.DoubleSieve6Data225GeometryD6Part30
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part65
import Goldbach.DoubleSieve6Data225SamplesD6Part66

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk146 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 456593036934242780000000⟩, ⟨0, 456592764379120280000000⟩)
  | .score2 => (⟨0, 370148646014904385388884⟩, ⟨0, 370148424004855454042692⟩)
  | .score3 => (⟨411101437881262409700262, 0⟩, ⟨411101687440602712887352, 0⟩)
  | .score4 => (⟨370958421460896150162154, 0⟩, ⟨370958643501727016998816, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨370148424004855454042692, 0⟩, ⟨370148646014904385388884, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨7397253063225498, 0⟩, ⟨7397257597729422, 0⟩)
  | .rough => (⟨75795042144482180000000, 0⟩, ⟨75795087558791000000000, 0⟩)

def priceD6Chunk146_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk130 compactSamplesD6Chunk130_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk131 compactSamplesD6Chunk131_checked ⟨0, by decide⟩]

theorem priceD6Chunk146_ledger : (compactLinkedCheck geometryD6Chunk146 priceD6Chunk146_scores priceD6Chunk146 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk146) 146932807680000000000000 1080400959720) = true := by decide +kernel

theorem priceD6Chunk146_checked : compactChargeCheck geometryD6Chunk146 priceD6Chunk146 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk146_ledger).1

theorem priceD6Chunk146_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk146) 146932807680000000000000 1080400959720 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk146_ledger).2

def priceD6Chunk147 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 308049623504802620000000⟩, ⟨0, 308049390863848060000000⟩)
  | .score2 => (⟨0, 205366351126137774231832⟩, ⟨0, 205366196032216811384216⟩)
  | .score3 => (⟨117352145966709824153828, 0⟩, ⟨117352234591833155192356, 0⟩)
  | .score4 => (⟨215145536395286115666234, 0⟩, ⟨215145698874630145417818, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨205366196032216811384216, 0⟩, ⟨205366351126137774231832, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨44007055837692580000000, 0⟩, ⟨44007089072114660000000, 0⟩)

def priceD6Chunk147_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk131 compactSamplesD6Chunk131_checked ⟨1, by decide⟩]

theorem priceD6Chunk147_ledger : (compactLinkedCheck geometryD6Chunk147 priceD6Chunk147_scores priceD6Chunk147 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk147) 146932807680000000000000 628559891460) = true := by decide +kernel

theorem priceD6Chunk147_checked : compactChargeCheck geometryD6Chunk147 priceD6Chunk147 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk147_ledger).1

theorem priceD6Chunk147_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk147) 146932807680000000000000 628559891460 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk147_ledger).2

end Goldbach.DS6.Finite
