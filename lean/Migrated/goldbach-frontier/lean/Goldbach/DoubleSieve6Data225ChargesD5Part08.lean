import Goldbach.DoubleSieve6Data225GeometryD5Part08
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part15
import Goldbach.DoubleSieve6Data225SamplesD5Part16

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk036 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨91950678218396671820000000, 0⟩, ⟨91950796018312582240000000, 0⟩)
  | .score2 => (⟨160061601328226318733789698, 0⟩, ⟨160061712056032584772345868, 0⟩)
  | .score3 => (⟨52851296645304568056523890, 0⟩, ⟨52851335628128568953733972, 0⟩)
  | .score4 => (⟨56766364066714613195954078, 0⟩, ⟨56766409831079940950326638, 0⟩)
  | .residual1 => (⟨125592793074522078980000000, 0⟩, ⟨125592867993017679520000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨83984832773668270071692174, 0⟩, ⟨83984882722754115292917400, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨157287893863176949780000000, 0⟩, ⟨157288010466455145180000000, 0⟩)

def priceD5Chunk036_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk060 compactSamplesD5Chunk060_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk060 compactSamplesD5Chunk060_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk061 compactSamplesD5Chunk061_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk061 compactSamplesD5Chunk061_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk061 compactSamplesD5Chunk061_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk062 compactSamplesD5Chunk062_checked ⟨0, by decide⟩]

theorem priceD5Chunk036_ledger : (compactLinkedCheck geometryD5Chunk036 priceD5Chunk036_scores priceD5Chunk036 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk036) 18139852800000000 3826690992) = true := by decide +kernel

theorem priceD5Chunk036_checked : compactChargeCheck geometryD5Chunk036 priceD5Chunk036 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk036_ledger).1

theorem priceD5Chunk036_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk036) 18139852800000000 3826690992 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk036_ledger).2

def priceD5Chunk037 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨150065036519843011860000000, 0⟩, ⟨150065146545177047420000000, 0⟩)
  | .score2 => (⟨87167099611815247904078964, 0⟩, ⟨87167169901898067492861462, 0⟩)
  | .score3 => (⟨2759200038981295329867318, 0⟩, ⟨2759200694727328395257454, 0⟩)
  | .score4 => (⟨41817765977065276277500452, 0⟩, ⟨41817797943414626361995582, 0⟩)
  | .residual1 => (⟨150065036519843011860000000, 0⟩, ⟨150065146545177047420000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨147305836480861716530132682, 0⟩, ⟨147305945850449719024742546, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62616116842865535240000000, 0⟩, ⟨62616168904675109140000000, 0⟩)

def priceD5Chunk037_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk062 compactSamplesD5Chunk062_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk062 compactSamplesD5Chunk062_checked ⟨2, by decide⟩]

theorem priceD5Chunk037_ledger : (compactLinkedCheck geometryD5Chunk037 priceD5Chunk037_scores priceD5Chunk037 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk037) 18139852800000000 1627643214) = true := by decide +kernel

theorem priceD5Chunk037_checked : compactChargeCheck geometryD5Chunk037 priceD5Chunk037 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk037_ledger).1

theorem priceD5Chunk037_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk037) 18139852800000000 1627643214 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk037_ledger).2

def priceD5Chunk038 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨90409193332307488680000000, 0⟩, ⟨90409239841968372360000000, 0⟩)
  | .score2 => (⟨43530357033069185854462376, 0⟩, ⟨43530379426612022942063752, 0⟩)
  | .score3 => (⟨10045464921265350605472348, 0⟩, ⟨10045470089004932018129196, 0⟩)
  | .score4 => (⟨22207653163262016751162932, 0⟩, ⟨22207664587657916947811364, 0⟩)
  | .residual1 => (⟨90409193332307488680000000, 0⟩, ⟨90409239841968372360000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨80363728411042138074527652, 0⟩, ⟨80363769752963440341870804, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨30136397777435829560000000, 0⟩, ⟨30136413280656124120000000, 0⟩)

def priceD5Chunk038_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk063 compactSamplesD5Chunk063_checked ⟨0, by decide⟩]

theorem priceD5Chunk038_ledger : (compactLinkedCheck geometryD5Chunk038 priceD5Chunk038_scores priceD5Chunk038 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk038) 18139852800000000 766287972) = true := by decide +kernel

theorem priceD5Chunk038_checked : compactChargeCheck geometryD5Chunk038 priceD5Chunk038 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk038_ledger).1

theorem priceD5Chunk038_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk038) 18139852800000000 766287972 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk038_ledger).2

def priceD5Chunk039 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨248012909610344136674427024, 0⟩, ⟨248012985110638382470256172, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨41335484935057356112404504, 0⟩, ⟨41335497518439730411709362, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨248012860007772135120000000, 0⟩, ⟨248012935508051280860000000, 0⟩)

def priceD5Chunk039_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk063 compactSamplesD5Chunk063_checked ⟨1, by decide⟩]

theorem priceD5Chunk039_ledger : (compactLinkedCheck geometryD5Chunk039 priceD5Chunk039_scores priceD5Chunk039 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk039) 18139852800000000 6395718618) = true := by decide +kernel

theorem priceD5Chunk039_checked : compactChargeCheck geometryD5Chunk039 priceD5Chunk039 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk039_ledger).1

theorem priceD5Chunk039_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk039) 18139852800000000 6395718618 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk039_ledger).2

end Goldbach.DS6.Finite
