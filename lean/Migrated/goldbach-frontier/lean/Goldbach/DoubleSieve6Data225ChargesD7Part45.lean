import Goldbach.DoubleSieve6Data225GeometryD7Part45
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part125
import Goldbach.DoubleSieve6Data225SamplesD7Part126
import Goldbach.DoubleSieve6Data225SamplesD7Part127

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk221 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 246057260803700000000⟩, ⟨0, 246057199769000000000⟩)
  | .score2 => (⟨0, 437434914334093294530⟩, ⟨0, 437434805828013536100⟩)
  | .score3 => (⟨328076258156760007700, 0⟩, ⟨328076339536357973210, 0⟩)
  | .score4 => (⟨1774443144717381952300, 0⟩, ⟨1774443584869529934790, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨437434805828013536100, 0⟩, ⟨437434914334093294530, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨49211439953800000000, 0⟩, ⟨49211452160740000000, 0⟩)

def priceD7Chunk221_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk250 compactSamplesD7Chunk250_checked ⟨0, by decide⟩]

theorem priceD7Chunk221_ledger : (compactLinkedCheck geometryD7Chunk221 priceD7Chunk221_scores priceD7Chunk221 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk221) 9330821018910720000000000000000 2715564831285600) = true := by decide +kernel

theorem priceD7Chunk221_checked : compactChargeCheck geometryD7Chunk221 priceD7Chunk221 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk221_ledger).1

theorem priceD7Chunk221_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk221) 9330821018910720000000000000000 2715564831285600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk221_ledger).2

def priceD7Chunk222 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 221321338429560000000⟩, ⟨0, 221321274460860000000⟩)
  | .score2 => (⟨0, 541007389097390987428⟩, ⟨0, 541007232729552185618⟩)
  | .score3 => (⟨565598800215460307730, 0⟩, ⟨565598963691023420580, 0⟩)
  | .score4 => (⟨2678396813692527883466, 0⟩, ⟨2678397587832125052436, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨541007232729552185618, 0⟩, ⟨541007389097390987428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨73773758153620000000, 0⟩, ⟨73773779476520000000, 0⟩)

def priceD7Chunk222_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk251 compactSamplesD7Chunk251_checked ⟨0, by decide⟩]

theorem priceD7Chunk222_ledger : (compactLinkedCheck geometryD7Chunk222 priceD7Chunk222_scores priceD7Chunk222 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk222) 9330821018910720000000000000000 4073347246928400) = true := by decide +kernel

theorem priceD7Chunk222_checked : compactChargeCheck geometryD7Chunk222 priceD7Chunk222 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk222_ledger).1

theorem priceD7Chunk222_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk222) 9330821018910720000000000000000 4073347246928400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk222_ledger).2

def priceD7Chunk223 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 123350198910300000000⟩, ⟨0, 123350138968500000000⟩)
  | .score2 => (⟨0, 219289134233136512070⟩, ⟨0, 219289027669989127650⟩)
  | .score3 => (⟨164466847846328701050, 0⟩, ⟨164466927768726702990, 0⟩)
  | .score4 => (⟨889540353617268838950, 0⟩, ⟨889540785887961149010, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨219289027669989127650, 0⟩, ⟨219289134233136512070, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24670027793700000000, 0⟩, ⟨24670039782060000000, 0⟩)

def priceD7Chunk223_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk252 compactSamplesD7Chunk252_checked ⟨0, by decide⟩]

theorem priceD7Chunk223_ledger : (compactLinkedCheck geometryD7Chunk223 priceD7Chunk223_scores priceD7Chunk223 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk223) 9330821018910720000000000000000 1357782415642800) = true := by decide +kernel

theorem priceD7Chunk223_checked : compactChargeCheck geometryD7Chunk223 priceD7Chunk223 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk223_ledger).1

theorem priceD7Chunk223_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk223) 9330821018910720000000000000000 1357782415642800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk223_ledger).2

def priceD7Chunk224 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 197213312284960000000⟩, ⟨0, 197213258906320000000⟩)
  | .score2 => (⟨0, 646355187469363679528⟩, ⟨0, 646355014087961171656⟩)
  | .score3 => (⟨805166853159861229480, 0⟩, ⟨805167068222670167320, 0⟩)
  | .score4 => (⟨3591713287368856247832, 0⟩, ⟨3591714248045648822656, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨646355014087961171656, 0⟩, ⟨646355187469363679528, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨98593472623120000000, 0⟩, ⟨98593498996080000000, 0⟩)

def priceD7Chunk224_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk253 compactSamplesD7Chunk253_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk254 compactSamplesD7Chunk254_checked ⟨0, by decide⟩]

theorem priceD7Chunk224_ledger : (compactLinkedCheck geometryD7Chunk224 priceD7Chunk224_scores priceD7Chunk224 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk224) 9330821018910720000000000000000 5431129662571200) = true := by decide +kernel

theorem priceD7Chunk224_checked : compactChargeCheck geometryD7Chunk224 priceD7Chunk224 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk224_ledger).1

theorem priceD7Chunk224_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk224) 9330821018910720000000000000000 5431129662571200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk224_ledger).2

end Goldbach.DS6.Finite
