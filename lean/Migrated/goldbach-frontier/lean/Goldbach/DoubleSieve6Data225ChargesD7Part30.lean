import Goldbach.DoubleSieve6Data225GeometryD7Part30
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part82
import Goldbach.DoubleSieve6Data225SamplesD7Part83

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk146 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨310003598111640000000, 0⟩, ⟨310003664547120000000, 0⟩)
  | .score2 => (⟨0, 264076957481767431380⟩, ⟨0, 264076900888631821610⟩)
  | .score3 => (⟨671674462575220000000, 0⟩, ⟨671674606518760000000, 0⟩)
  | .score4 => (⟨2316620354764248263226, 0⟩, ⟨2316620851228760881908, 0⟩)
  | .residual1 => (⟨310003598111640000000, 0⟩, ⟨310003664547120000000, 0⟩)
  | .residual2 => (⟨264076900888631821610, 0⟩, ⟨264076957481767431380, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨51667266351940000000, 0⟩, ⟨51667277424520000000, 0⟩)

def priceD7Chunk146_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk164 compactSamplesD7Chunk164_checked ⟨0, by decide⟩]

theorem priceD7Chunk146_ledger : (compactLinkedCheck geometryD7Chunk146 priceD7Chunk146_scores priceD7Chunk146 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk146) 9330821018910720000000000000000 2895861018355200) = true := by decide +kernel

theorem priceD7Chunk146_checked : compactChargeCheck geometryD7Chunk146 priceD7Chunk146 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk146_ledger).1

theorem priceD7Chunk146_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk146) 9330821018910720000000000000000 2895861018355200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk146_ledger).2

def priceD7Chunk147 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨311094172702240000000, 0⟩, ⟨311094244752800000000, 0⟩)
  | .score2 => (⟨0, 120980915870378371650⟩, ⟨0, 120980887850757678570⟩)
  | .score3 => (⟨544414802228920000000, 0⟩, ⟨544414928317400000000, 0⟩)
  | .score4 => (⟨1753222101381450447686, 0⟩, ⟨1753222507434167898670, 0⟩)
  | .residual1 => (⟨311094172702240000000, 0⟩, ⟨311094244752800000000, 0⟩)
  | .residual2 => (⟨120980887850757678570, 0⟩, ⟨120980915870378371650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨38886771587780000000, 0⟩, ⟨38886780594100000000, 0⟩)

def priceD7Chunk147_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk165 compactSamplesD7Chunk165_checked ⟨0, by decide⟩]

theorem priceD7Chunk147_ledger : (compactLinkedCheck geometryD7Chunk147 priceD7Chunk147_scores priceD7Chunk147 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk147) 9330821018910720000000000000000 2179366945862400) = true := by decide +kernel

theorem priceD7Chunk147_checked : compactChargeCheck geometryD7Chunk147 priceD7Chunk147 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk147_ledger).1

theorem priceD7Chunk147_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk147) 9330821018910720000000000000000 2179366945862400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk147_ledger).2

def priceD7Chunk148 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨234055566008400000000, 0⟩, ⟨234055587566600000000, 0⟩)
  | .score2 => (⟨0, 26006068470656844290⟩, ⟨0, 26006066075311229460⟩)
  | .score3 => (⟨351083349012600000000, 0⟩, ⟨351083381349900000000, 0⟩)
  | .score4 => (⟨1061051692488996692580, 0⟩, ⟨1061051790219484316170, 0⟩)
  | .residual1 => (⟨234055566008400000000, 0⟩, ⟨234055587566600000000, 0⟩)
  | .residual2 => (⟨26006066075311229460, 0⟩, ⟨26006068470656844290, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨23405556600840000000, 0⟩, ⟨23405558756660000000, 0⟩)

def priceD7Chunk148_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk166 compactSamplesD7Chunk166_checked ⟨0, by decide⟩]

theorem priceD7Chunk148_ledger : (compactLinkedCheck geometryD7Chunk148 priceD7Chunk148_scores priceD7Chunk148 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk148) 9330821018910720000000000000000 1311604797968640) = true := by decide +kernel

theorem priceD7Chunk148_checked : compactChargeCheck geometryD7Chunk148 priceD7Chunk148 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk148_ledger).1

theorem priceD7Chunk148_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk148) 9330821018910720000000000000000 1311604797968640 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk148_ledger).2

end Goldbach.DS6.Finite
