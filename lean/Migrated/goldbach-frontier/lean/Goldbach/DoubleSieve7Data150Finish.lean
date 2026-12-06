import Goldbach.DoubleSieve7Data150Base

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)
noncomputable section

def witness150Intervals : Component → Interval
  | .rough => ⟨0, 11081439557067635439983 / 2500000000000000000000⟩
  | .score .first => ⟨40163953608230615464175900283 / 25000000000000000000000000000, 10040989871763278659234320451 / 6250000000000000000000000000⟩
  | .score .second => ⟨41958493427730282843663 / 25000000000000000000000, 10489624707971846691837 / 6250000000000000000000⟩
  | .score .third => ⟨160879663605667460182317209999 / 100000000000000000000000000000, 40219922014017672830704631579 / 25000000000000000000000000000⟩
  | .score .fourth => ⟨41039300435687195430480942241 / 100000000000000000000000000000, 1282478737717293341088719861 / 3125000000000000000000000000⟩
  | .score .fifth => ⟨3577536335048446958066956273 / 50000000000000000000000000000, 715507728589493591784070947 / 10000000000000000000000000000⟩
  | .residual .first => ⟨40102757773289107870783064811 / 50000000000000000000000000000, 80205532557506824105011408659 / 100000000000000000000000000000⟩
  | .residual .second => ⟨993238963037509205459 / 6250000000000000000000, 7945914802335296106333 / 50000000000000000000000⟩
  | .residual .third => ⟨918952134688428494844967961 / 100000000000000000000000000000, 918952944671992538431388191 / 100000000000000000000000000000⟩
  | .residual .fourth => ⟨1352766573281817954963637361 / 100000000000000000000000000000, 84547959116595226319172161 / 6250000000000000000000000000⟩
  | .residual .fifth => ⟨20906963133575295828957 / 100000000000000000000000000000, 1306685675345702521581 / 6250000000000000000000000000⟩

def small150Means : Prop :=
  ∀ b, (witness150Intervals b).Contains (typeMean small150.exponent (witness150Tables.function witness150Grid witness150Grid b))

theorem small150_margin_gt : (1 / 34000 : ℚ) < small150.margin := by
  norm_num [small150, fiveWitness]

theorem small150_net_of_means (hm : small150Means) : (small150.margin : ℝ) ≤ small150.net := by
  have hn := fiveNetLower_sound small150.exponent witness150Grid witness150Grid witness150Tables
    small150.terminalSlot small150.peak small150.margin witness150Intervals hm
    (by norm_num [witness150Intervals]) (by norm_num [small150, fiveWitness])
    (by norm_num [witness150Intervals]) (by norm_num [witness150Intervals])
  refine le_trans ?_ hn
  norm_num [small150, fiveWitness, fiveNetLower, witness150Intervals, Interval.upperProduct, allowance, max_def]

theorem small150_certificate_of_checks (hm : small150Means)
    (hp : small150.state.terminalBound small150.terminalSlot small150.peak
      small150.leftGrid.openType small150.rightGrid.openType) : DS7.Certificate small150 where
  range := small150_range
  leftGrid := witness150Grid_valid
  rightGrid := witness150Grid_valid
  firstScale := by change 0 < (10000000 : ℕ); decide
  pairScales := by
    intro pair hp
    change pair ∈ [(witness150D2.table, witness150D3.table),
      (witness150D4.table, witness150D5.table)] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> change 0 < (10000000 : ℕ) ∧ 0 < (10000000 : ℕ) <;> decide
  lastScale := by
    intro D hD
    change D ∈ ([] : List Table) at hD
    simp at hD
  prime := small150_prime
  peak := by norm_num [small150, fiveWitness]
  terminal := hp
  margin := ⟨by norm_num [small150, fiveWitness], small150_net_of_means hm⟩

end

end Goldbach.DS7.Finite
