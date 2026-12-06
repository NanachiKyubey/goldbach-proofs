import Goldbach.DoubleSieve7Data150Base
import Goldbach.DoubleSieve7Data150DegreeChargeD7Values
import Goldbach.DoubleSieve7Data150DegreeD7
import Goldbach.DoubleSieve7Data150DegreeChargeD7Page001
import Goldbach.DoubleSieve7Data150DegreeChargeD7Page002
import Goldbach.DoubleSieve7Data150DegreeChargeD7Page003
import Goldbach.DoubleSieve7Data150DegreeChargeD7Page004
import Goldbach.DoubleSieve7Data150DegreeChargeD7Page005
import Goldbach.DoubleSieve7Data150DegreeChargeD7Page006

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)
open MeasureTheory
noncomputable section

def w150D7Verified : CheckedDegree witness150Grid small150.exponent 6 where
  packets := w150D7Packets
  orders := [3, 4, 5]
  unit := 431982454579200000000000000000
  target := 252260381915136000
  checked := w150D7Packets_checked
  signatures := w150D7Packets_signatures
  rules := w150D7Packets_rules
  volume := w150D7Packets_volume
  root := w150D7Packets_root

theorem w150D7Charge_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D7Packets) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge b := by
  have h1 := w150D7ChargePage001_price hb
  have h2 := w150D7ChargePage002_price hb
  have h3 := w150D7ChargePage003_price hb
  have h4 := w150D7ChargePage004_price hb
  have h5 := w150D7ChargePage005_price hb
  have h6 := w150D7ChargePage006_price hb
  simp only [w150D7Packets, w150D7Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D7Charge_bounds {b : Component} (hb : b ∈ MeshSide.shared.components) :
    (priceInterval 20000000 (w150D7Charge b)).Contains (∫ x : Fin 6 → ℝ in sortedSlice small150.exponent 6,
      witness150Tables.function witness150Grid witness150Grid b (.composite 7 (DS5Plan.closeSlice x)) /
        ∏ i, DS5Plan.closeSlice x i) :=
  w150D7Verified.price witness150Grid_valid witness150Grid_short small150_range (by decide) (by norm_num [small150])
    witness150Tables witness150_scale (by norm_num) b (w150D7Charge b) (w150D7Charge_price hb)

theorem w150D7Charge_peak :
    packetPeaks (w150D7Packets) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D7Packets, w150D7Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D7ChargePage001_peak, w150D7ChargePage002_peak, w150D7ChargePage003_peak, w150D7ChargePage004_peak, w150D7ChargePage005_peak, w150D7ChargePage006_peak]

theorem w150D7Charge_terminal {u : Fin 7 → ℝ} (hu : witness150Grid.openType (.composite 7 u)) :
    witness150Tables.function witness150Grid witness150Grid (.residual .fifth) (.composite 7 u) ≤ (180 : ℝ) / 20000000 :=
  w150D7Verified.peak witness150Grid_valid witness150Grid_short (small150_range.2.le.trans (by norm_num))
    (by decide) (by norm_num [small150]) witness150Tables witness150_scale (by norm_num)
    (.residual .fifth) w150D7Charge_peak hu


end

end Goldbach.DS7.Finite
