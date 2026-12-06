import Goldbach.DoubleSieve7Data150Base
import Goldbach.DoubleSieve7Data150DegreeChargeD4Values
import Goldbach.DoubleSieve7Data150DegreeD4
import Goldbach.DoubleSieve7Data150DegreeChargeD4Page001
import Goldbach.DoubleSieve7Data150DegreeChargeD4Page002
import Goldbach.DoubleSieve7Data150DegreeChargeD4Page003
import Goldbach.DoubleSieve7Data150DegreeChargeD4Page004
import Goldbach.DoubleSieve7Data150DegreeChargeD4Page005

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)
open MeasureTheory
noncomputable section

def w150D4Verified : CheckedDegree witness150Grid small150.exponent 3 where
  packets := w150D4Packets
  orders := [1, 2, 3, 4, 5]
  unit := 1679616000000
  target := 1400454144
  checked := w150D4Packets_checked
  signatures := w150D4Packets_signatures
  rules := w150D4Packets_rules
  volume := w150D4Packets_volume
  root := w150D4Packets_root

theorem w150D4Charge_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D4Packets) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge b := by
  have h1 := w150D4ChargePage001_price hb
  have h2 := w150D4ChargePage002_price hb
  have h3 := w150D4ChargePage003_price hb
  have h4 := w150D4ChargePage004_price hb
  have h5 := w150D4ChargePage005_price hb
  simp only [w150D4Packets, w150D4Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D4Charge_bounds {b : Component} (hb : b ∈ MeshSide.shared.components) :
    (priceInterval 20000000 (w150D4Charge b)).Contains (∫ x : Fin 3 → ℝ in sortedSlice small150.exponent 3,
      witness150Tables.function witness150Grid witness150Grid b (.composite 4 (DS5Plan.closeSlice x)) /
        ∏ i, DS5Plan.closeSlice x i) :=
  w150D4Verified.price witness150Grid_valid witness150Grid_short small150_range (by decide) (by norm_num [small150])
    witness150Tables witness150_scale (by norm_num) b (w150D4Charge b) (w150D4Charge_price hb)

theorem w150D4Charge_peak :
    packetPeaks (w150D4Packets) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D4Packets, w150D4Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D4ChargePage001_peak, w150D4ChargePage002_peak, w150D4ChargePage003_peak, w150D4ChargePage004_peak, w150D4ChargePage005_peak]

theorem w150D4Charge_terminal {u : Fin 4 → ℝ} (hu : witness150Grid.openType (.composite 4 u)) :
    witness150Tables.function witness150Grid witness150Grid (.residual .fifth) (.composite 4 u) ≤ (180 : ℝ) / 20000000 :=
  w150D4Verified.peak witness150Grid_valid witness150Grid_short (small150_range.2.le.trans (by norm_num))
    (by decide) (by norm_num [small150]) witness150Tables witness150_scale (by norm_num)
    (.residual .fifth) w150D4Charge_peak hu


end

end Goldbach.DS7.Finite
