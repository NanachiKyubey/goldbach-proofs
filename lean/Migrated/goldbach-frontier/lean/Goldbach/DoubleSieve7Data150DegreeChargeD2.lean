import Goldbach.DoubleSieve7Data150Base
import Goldbach.DoubleSieve7Data150DegreeChargeD2Values
import Goldbach.DoubleSieve7Data150DegreeD2
import Goldbach.DoubleSieve7Data150DegreeChargeD2Page001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)
open MeasureTheory
noncomputable section

def w150D2Verified : CheckedDegree witness150Grid small150.exponent 1 where
  packets := w150D2Packets
  orders := [1, 2, 3, 4]
  unit := 3600
  target := 1344
  checked := w150D2Packets_checked
  signatures := w150D2Packets_signatures
  rules := w150D2Packets_rules
  volume := w150D2Packets_volume
  root := w150D2Packets_root

theorem w150D2Charge_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D2Packets) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D2Charge b := by
  have h1 := w150D2ChargePage001_price hb
  simp only [w150D2Packets, w150D2Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D2Charge_bounds {b : Component} (hb : b ∈ MeshSide.shared.components) :
    (priceInterval 20000000 (w150D2Charge b)).Contains (∫ x : Fin 1 → ℝ in sortedSlice small150.exponent 1,
      witness150Tables.function witness150Grid witness150Grid b (.composite 2 (DS5Plan.closeSlice x)) /
        ∏ i, DS5Plan.closeSlice x i) :=
  w150D2Verified.price witness150Grid_valid witness150Grid_short small150_range (by decide) (by norm_num [small150])
    witness150Tables witness150_scale (by norm_num) b (w150D2Charge b) (w150D2Charge_price hb)

theorem w150D2Charge_peak :
    packetPeaks (w150D2Packets) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D2Packets, w150D2Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D2ChargePage001_peak]

theorem w150D2Charge_terminal {u : Fin 2 → ℝ} (hu : witness150Grid.openType (.composite 2 u)) :
    witness150Tables.function witness150Grid witness150Grid (.residual .fifth) (.composite 2 u) ≤ (180 : ℝ) / 20000000 :=
  w150D2Verified.peak witness150Grid_valid witness150Grid_short (small150_range.2.le.trans (by norm_num))
    (by decide) (by norm_num [small150]) witness150Tables witness150_scale (by norm_num)
    (.residual .fifth) w150D2Charge_peak hu


end

end Goldbach.DS7.Finite
