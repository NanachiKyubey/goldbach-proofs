import Goldbach.DoubleSieve7Data150Base
import Goldbach.DoubleSieve7Data150DegreeChargeD6Values
import Goldbach.DoubleSieve7Data150DegreeD6
import Goldbach.DoubleSieve7Data150DegreeChargeD6Group001
import Goldbach.DoubleSieve7Data150DegreeChargeD6Group002
import Goldbach.DoubleSieve7Data150DegreeChargeD6Group003
import Goldbach.DoubleSieve7Data150DegreeChargeD6Group004
import Goldbach.DoubleSieve7Data150DegreeChargeD6Group005
import Goldbach.DoubleSieve7Data150DegreeChargeD6Group006
import Goldbach.DoubleSieve7Data150DegreeChargeD6Group007
import Goldbach.DoubleSieve7Data150DegreeChargeD6Group008
import Goldbach.DoubleSieve7Data150DegreeChargeD6Group009

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)
open MeasureTheory
noncomputable section

def w150D6Verified : CheckedDegree witness150Grid small150.exponent 5 where
  packets := w150D6Packets
  orders := [1, 2, 3, 4, 5]
  unit := 32651735040000000000000
  target := 300918390128640
  checked := w150D6Packets_checked
  signatures := w150D6Packets_signatures
  rules := w150D6Packets_rules
  volume := w150D6Packets_volume
  root := w150D6Packets_root

attribute [local irreducible] packetPrices packetPeaks w150D6Group001 w150D6Group002 w150D6Group003 w150D6Group004 w150D6Group005 w150D6Group006 w150D6Group007 w150D6Group008 w150D6Group009

theorem w150D6Charge_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Packets) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge b := by
  have h1 := w150D6ChargeGroup001_price hb
  have h2 := w150D6ChargeGroup002_price hb
  have h3 := w150D6ChargeGroup003_price hb
  have h4 := w150D6ChargeGroup004_price hb
  have h5 := w150D6ChargeGroup005_price hb
  have h6 := w150D6ChargeGroup006_price hb
  have h7 := w150D6ChargeGroup007_price hb
  have h8 := w150D6ChargeGroup008_price hb
  have h9 := w150D6ChargeGroup009_price hb
  simp only [w150D6Packets, w150D6Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6Charge_bounds {b : Component} (hb : b ∈ MeshSide.shared.components) :
    (priceInterval 20000000 (w150D6Charge b)).Contains (∫ x : Fin 5 → ℝ in sortedSlice small150.exponent 5,
      witness150Tables.function witness150Grid witness150Grid b (.composite 6 (DS5Plan.closeSlice x)) /
        ∏ i, DS5Plan.closeSlice x i) :=
  w150D6Verified.price witness150Grid_valid witness150Grid_short small150_range (by decide) (by norm_num [small150])
    witness150Tables witness150_scale (by norm_num) b (w150D6Charge b) (w150D6Charge_price hb)

theorem w150D6Charge_peak :
    packetPeaks (w150D6Packets) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Packets, w150D6Blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargeGroup001_peak, w150D6ChargeGroup002_peak, w150D6ChargeGroup003_peak, w150D6ChargeGroup004_peak, w150D6ChargeGroup005_peak, w150D6ChargeGroup006_peak, w150D6ChargeGroup007_peak, w150D6ChargeGroup008_peak, w150D6ChargeGroup009_peak]

theorem w150D6Charge_terminal {u : Fin 6 → ℝ} (hu : witness150Grid.openType (.composite 6 u)) :
    witness150Tables.function witness150Grid witness150Grid (.residual .fifth) (.composite 6 u) ≤ (180 : ℝ) / 20000000 :=
  w150D6Verified.peak witness150Grid_valid witness150Grid_short (small150_range.2.le.trans (by norm_num))
    (by decide) (by norm_num [small150]) witness150Tables witness150_scale (by norm_num)
    (.residual .fifth) w150D6Charge_peak hu


end

end Goldbach.DS7.Finite
