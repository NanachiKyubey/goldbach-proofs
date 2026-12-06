import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk023 : List (CompactSampleData 6) := [
  ⟨⟨![7528, 8105, 8313, 8417, 8884, 16353], 16⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11755555630⟩⟩⟩,
  ⟨⟨![8683, 8977, 9139, 9470, 9858, 18673], 18⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11744444518⟩⟩⟩]

theorem compactSamplesD6Chunk023_component0_pos : compactSamplesD6Chunk023.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk023_component0_neg : compactSamplesD6Chunk023.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk023_component0 : compactSamplesD6Chunk023.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk023_component0_pos compactSamplesD6Chunk023_component0_neg

theorem compactSamplesD6Chunk023_component1_pos : compactSamplesD6Chunk023.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk023_component1_neg : compactSamplesD6Chunk023.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk023_component1 : compactSamplesD6Chunk023.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk023_component1_pos compactSamplesD6Chunk023_component1_neg

theorem compactSamplesD6Chunk023_component2_pos : compactSamplesD6Chunk023.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk023_component2_neg : compactSamplesD6Chunk023.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk023_component2 : compactSamplesD6Chunk023.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk023_component2_pos compactSamplesD6Chunk023_component2_neg

theorem compactSamplesD6Chunk023_component3_pos : compactSamplesD6Chunk023.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk023_component3_neg : compactSamplesD6Chunk023.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk023_component3 : compactSamplesD6Chunk023.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk023_component3_pos compactSamplesD6Chunk023_component3_neg

theorem compactSamplesD6Chunk023_checked : compactSamplesD6Chunk023.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk023_component0 compactSamplesD6Chunk023_component1 compactSamplesD6Chunk023_component2 compactSamplesD6Chunk023_component3

def compactSamplesD6Chunk024 : List (CompactSampleData 6) := [
  ⟨⟨![5765, 5962, 6188, 6385, 6750, 12150], 12⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11766666742⟩⟩⟩,
  ⟨⟨![11756, 11846, 12026, 12814, 13342, 24616], 24⟩, ⟨⟨11900000000, 11900000000⟩, ⟨12422222216, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11755555630⟩⟩⟩]

theorem compactSamplesD6Chunk024_component0_pos : compactSamplesD6Chunk024.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk024_component0_neg : compactSamplesD6Chunk024.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk024_component0 : compactSamplesD6Chunk024.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk024_component0_pos compactSamplesD6Chunk024_component0_neg

theorem compactSamplesD6Chunk024_component1_pos : compactSamplesD6Chunk024.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk024_component1_neg : compactSamplesD6Chunk024.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk024_component1 : compactSamplesD6Chunk024.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk024_component1_pos compactSamplesD6Chunk024_component1_neg

theorem compactSamplesD6Chunk024_component2_pos : compactSamplesD6Chunk024.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk024_component2_neg : compactSamplesD6Chunk024.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk024_component2 : compactSamplesD6Chunk024.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk024_component2_pos compactSamplesD6Chunk024_component2_neg

theorem compactSamplesD6Chunk024_component3_pos : compactSamplesD6Chunk024.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk024_component3_neg : compactSamplesD6Chunk024.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk024_component3 : compactSamplesD6Chunk024.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk024_component3_pos compactSamplesD6Chunk024_component3_neg

theorem compactSamplesD6Chunk024_checked : compactSamplesD6Chunk024.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk024_component0 compactSamplesD6Chunk024_component1 compactSamplesD6Chunk024_component2 compactSamplesD6Chunk024_component3

end Goldbach.DS6.Finite
