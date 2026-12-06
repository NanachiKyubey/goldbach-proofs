import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk131 : List (CompactSampleData 6) := [
  ⟨⟨![6566, 7570, 7734, 8815, 8865, 10850], 14⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7160000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![9396, 10483, 11098, 12471, 12613, 15939], 20⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk131_component0_pos : compactSamplesD6Chunk131.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk131_component0_neg : compactSamplesD6Chunk131.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk131_component0 : compactSamplesD6Chunk131.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk131_component0_pos compactSamplesD6Chunk131_component0_neg

theorem compactSamplesD6Chunk131_component1_pos : compactSamplesD6Chunk131.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk131_component1_neg : compactSamplesD6Chunk131.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk131_component1 : compactSamplesD6Chunk131.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk131_component1_pos compactSamplesD6Chunk131_component1_neg

theorem compactSamplesD6Chunk131_component2_pos : compactSamplesD6Chunk131.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk131_component2_neg : compactSamplesD6Chunk131.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk131_component2 : compactSamplesD6Chunk131.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk131_component2_pos compactSamplesD6Chunk131_component2_neg

theorem compactSamplesD6Chunk131_component3_pos : compactSamplesD6Chunk131.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk131_component3_neg : compactSamplesD6Chunk131.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk131_component3 : compactSamplesD6Chunk131.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk131_component3_pos compactSamplesD6Chunk131_component3_neg

theorem compactSamplesD6Chunk131_checked : compactSamplesD6Chunk131.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk131_component0 compactSamplesD6Chunk131_component1 compactSamplesD6Chunk131_component2 compactSamplesD6Chunk131_component3

def compactSamplesD6Chunk132 : List (CompactSampleData 6) := [
  ⟨⟨![13371, 14756, 15254, 16819, 17211, 23389], 28⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7106666698⟩⟩⟩,
  ⟨⟨![6591, 7620, 7766, 8790, 8840, 10793], 14⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7130000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

theorem compactSamplesD6Chunk132_component0_pos : compactSamplesD6Chunk132.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk132_component0_neg : compactSamplesD6Chunk132.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk132_component0 : compactSamplesD6Chunk132.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk132_component0_pos compactSamplesD6Chunk132_component0_neg

theorem compactSamplesD6Chunk132_component1_pos : compactSamplesD6Chunk132.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk132_component1_neg : compactSamplesD6Chunk132.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk132_component1 : compactSamplesD6Chunk132.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk132_component1_pos compactSamplesD6Chunk132_component1_neg

theorem compactSamplesD6Chunk132_component2_pos : compactSamplesD6Chunk132.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk132_component2_neg : compactSamplesD6Chunk132.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk132_component2 : compactSamplesD6Chunk132.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk132_component2_pos compactSamplesD6Chunk132_component2_neg

theorem compactSamplesD6Chunk132_component3_pos : compactSamplesD6Chunk132.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk132_component3_neg : compactSamplesD6Chunk132.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk132_component3 : compactSamplesD6Chunk132.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk132_component3_pos compactSamplesD6Chunk132_component3_neg

theorem compactSamplesD6Chunk132_checked : compactSamplesD6Chunk132.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk132_component0 compactSamplesD6Chunk132_component1 compactSamplesD6Chunk132_component2 compactSamplesD6Chunk132_component3

end Goldbach.DS6.Finite
