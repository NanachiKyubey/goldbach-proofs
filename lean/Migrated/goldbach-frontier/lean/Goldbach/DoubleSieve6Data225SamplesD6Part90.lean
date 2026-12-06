import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk179 : List (CompactSampleData 6) := [
  ⟨⟨![7293, 7330, 7441, 8564, 9008, 14364], 15⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7140000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![3897, 3971, 4082, 4602, 4713, 7535], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7100000000⟩, ⟨7203698414, 7058293692⟩⟩⟩]

theorem compactSamplesD6Chunk179_component0_pos : compactSamplesD6Chunk179.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk179_component0_neg : compactSamplesD6Chunk179.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk179_component0 : compactSamplesD6Chunk179.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk179_component0_pos compactSamplesD6Chunk179_component0_neg

theorem compactSamplesD6Chunk179_component1_pos : compactSamplesD6Chunk179.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk179_component1_neg : compactSamplesD6Chunk179.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk179_component1 : compactSamplesD6Chunk179.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk179_component1_pos compactSamplesD6Chunk179_component1_neg

theorem compactSamplesD6Chunk179_component2_pos : compactSamplesD6Chunk179.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk179_component2_neg : compactSamplesD6Chunk179.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk179_component2 : compactSamplesD6Chunk179.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk179_component2_pos compactSamplesD6Chunk179_component2_neg

theorem compactSamplesD6Chunk179_component3_pos : compactSamplesD6Chunk179.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk179_component3_neg : compactSamplesD6Chunk179.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk179_component3 : compactSamplesD6Chunk179.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk179_component3_pos compactSamplesD6Chunk179_component3_neg

theorem compactSamplesD6Chunk179_checked : compactSamplesD6Chunk179.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk179_component0 compactSamplesD6Chunk179_component1 compactSamplesD6Chunk179_component2 compactSamplesD6Chunk179_component3

def compactSamplesD6Chunk180 : List (CompactSampleData 6) := [
  ⟨⟨![3971, 4045, 4082, 4602, 4639, 7461], 8⟩, ⟨⟨7220000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7080000000⟩, ⟨7203698414, 7053333376⟩⟩⟩,
  ⟨⟨![3786, 3860, 3934, 4602, 4787, 7831], 8⟩, ⟨⟨7240000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7180000000⟩, ⟨7204071430, 7078134956⟩⟩⟩]

theorem compactSamplesD6Chunk180_component0_pos : compactSamplesD6Chunk180.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk180_component0_neg : compactSamplesD6Chunk180.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk180_component0 : compactSamplesD6Chunk180.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk180_component0_pos compactSamplesD6Chunk180_component0_neg

theorem compactSamplesD6Chunk180_component1_pos : compactSamplesD6Chunk180.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk180_component1_neg : compactSamplesD6Chunk180.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk180_component1 : compactSamplesD6Chunk180.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk180_component1_pos compactSamplesD6Chunk180_component1_neg

theorem compactSamplesD6Chunk180_component2_pos : compactSamplesD6Chunk180.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk180_component2_neg : compactSamplesD6Chunk180.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk180_component2 : compactSamplesD6Chunk180.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk180_component2_pos compactSamplesD6Chunk180_component2_neg

theorem compactSamplesD6Chunk180_component3_pos : compactSamplesD6Chunk180.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk180_component3_neg : compactSamplesD6Chunk180.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk180_component3 : compactSamplesD6Chunk180.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk180_component3_pos compactSamplesD6Chunk180_component3_neg

theorem compactSamplesD6Chunk180_checked : compactSamplesD6Chunk180.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk180_component0 compactSamplesD6Chunk180_component1 compactSamplesD6Chunk180_component2 compactSamplesD6Chunk180_component3

end Goldbach.DS6.Finite
