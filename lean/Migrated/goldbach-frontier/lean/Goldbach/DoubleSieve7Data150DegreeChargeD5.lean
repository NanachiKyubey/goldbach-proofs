import Goldbach.DoubleSieve7Data150Base
import Goldbach.DoubleSieve7Data150DegreeChargeD5Values
import Goldbach.DoubleSieve7Data150DegreeD5
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page001
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page002
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page003
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page004
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page005
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page006
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page007
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page008
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page009
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page010
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page011
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page012
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page013
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page014
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page015
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page016
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page017
import Goldbach.DoubleSieve7Data150DegreeChargeD5Page018

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)
open MeasureTheory
noncomputable section

def w150D5Verified : CheckedDegree witness150Grid small150.exponent 4 where
  packets := w150D5Packets
  orders := [1, 2, 3, 4, 5]
  unit := 96745881600000000
  target := 607191552000
  checked := w150D5Packets_checked
  signatures := w150D5Packets_signatures
  rules := w150D5Packets_rules
  volume := w150D5Packets_volume
  root := w150D5Packets_root

theorem w150D5Charge_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Packets) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge b := by
  have h1 := w150D5ChargePage001_price hb
  have h2 := w150D5ChargePage002_price hb
  have h3 := w150D5ChargePage003_price hb
  have h4 := w150D5ChargePage004_price hb
  have h5 := w150D5ChargePage005_price hb
  have h6 := w150D5ChargePage006_price hb
  have h7 := w150D5ChargePage007_price hb
  have h8 := w150D5ChargePage008_price hb
  have h9 := w150D5ChargePage009_price hb
  have h10 := w150D5ChargePage010_price hb
  have h11 := w150D5ChargePage011_price hb
  have h12 := w150D5ChargePage012_price hb
  have h13 := w150D5ChargePage013_price hb
  have h14 := w150D5ChargePage014_price hb
  have h15 := w150D5ChargePage015_price hb
  have h16 := w150D5ChargePage016_price hb
  have h17 := w150D5ChargePage017_price hb
  have h18 := w150D5ChargePage018_price hb
  simp only [w150D5Packets, w150D5Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5Charge_bounds {b : Component} (hb : b ∈ MeshSide.shared.components) :
    (priceInterval 20000000 (w150D5Charge b)).Contains (∫ x : Fin 4 → ℝ in sortedSlice small150.exponent 4,
      witness150Tables.function witness150Grid witness150Grid b (.composite 5 (DS5Plan.closeSlice x)) /
        ∏ i, DS5Plan.closeSlice x i) :=
  w150D5Verified.price witness150Grid_valid witness150Grid_short small150_range (by decide) (by norm_num [small150])
    witness150Tables witness150_scale (by norm_num) b (w150D5Charge b) (w150D5Charge_price hb)

theorem w150D5Charge_peak :
    packetPeaks (w150D5Packets) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Packets, w150D5Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5ChargePage001_peak, w150D5ChargePage002_peak, w150D5ChargePage003_peak, w150D5ChargePage004_peak, w150D5ChargePage005_peak, w150D5ChargePage006_peak, w150D5ChargePage007_peak, w150D5ChargePage008_peak, w150D5ChargePage009_peak, w150D5ChargePage010_peak, w150D5ChargePage011_peak, w150D5ChargePage012_peak, w150D5ChargePage013_peak, w150D5ChargePage014_peak, w150D5ChargePage015_peak, w150D5ChargePage016_peak, w150D5ChargePage017_peak, w150D5ChargePage018_peak]

theorem w150D5Charge_terminal {u : Fin 5 → ℝ} (hu : witness150Grid.openType (.composite 5 u)) :
    witness150Tables.function witness150Grid witness150Grid (.residual .fifth) (.composite 5 u) ≤ (180 : ℝ) / 20000000 :=
  w150D5Verified.peak witness150Grid_valid witness150Grid_short (small150_range.2.le.trans (by norm_num))
    (by decide) (by norm_num [small150]) witness150Tables witness150_scale (by norm_num)
    (.residual .fifth) w150D5Charge_peak hu


end

end Goldbach.DS7.Finite
