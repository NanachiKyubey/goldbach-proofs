import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk189 : List (CompactSampleData 6) := [
  ⟨⟨![4825, 4862, 4936, 5734, 6289, 9354], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7497777776, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7203698414, 7068214324⟩⟩⟩,
  ⟨⟨![5252, 5289, 5363, 6300, 7040, 10356], 11⟩, ⟨⟨7180000000, 7300000000⟩, ⟨7526666666, 7568888864⟩, ⟨7219999998, 7200000000⟩, ⟨7204071430, 7068214324⟩⟩⟩]

theorem compactSamplesD6Chunk189_component0_pos : compactSamplesD6Chunk189.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk189_component0_neg : compactSamplesD6Chunk189.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk189_component0 : compactSamplesD6Chunk189.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk189_component0_pos compactSamplesD6Chunk189_component0_neg

theorem compactSamplesD6Chunk189_component1_pos : compactSamplesD6Chunk189.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk189_component1_neg : compactSamplesD6Chunk189.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk189_component1 : compactSamplesD6Chunk189.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk189_component1_pos compactSamplesD6Chunk189_component1_neg

theorem compactSamplesD6Chunk189_component2_pos : compactSamplesD6Chunk189.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk189_component2_neg : compactSamplesD6Chunk189.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk189_component2 : compactSamplesD6Chunk189.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk189_component2_pos compactSamplesD6Chunk189_component2_neg

theorem compactSamplesD6Chunk189_component3_pos : compactSamplesD6Chunk189.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk189_component3_neg : compactSamplesD6Chunk189.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk189_component3 : compactSamplesD6Chunk189.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk189_component3_pos compactSamplesD6Chunk189_component3_neg

theorem compactSamplesD6Chunk189_checked : compactSamplesD6Chunk189.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk189_component0 compactSamplesD6Chunk189_component1 compactSamplesD6Chunk189_component2 compactSamplesD6Chunk189_component3

def compactSamplesD6Chunk190 : List (CompactSampleData 6) := [
  ⟨⟨![5147, 5210, 6416, 6722, 6828, 9277], 11⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5133333312⟩, ⟨4839999996, 4800000000⟩, ⟨4800000000, 4734880962⟩⟩⟩,
  ⟨⟨![8919, 9102, 10916, 11171, 11397, 16895], 19⟩, ⟨⟨4880000000, 5020000000⟩, ⟨5075555560, 5133333312⟩, ⟨4839999996, 4800000000⟩, ⟨4803333334, 4745547628⟩⟩⟩]

theorem compactSamplesD6Chunk190_component0_pos : compactSamplesD6Chunk190.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk190_component0_neg : compactSamplesD6Chunk190.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk190_component0 : compactSamplesD6Chunk190.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk190_component0_pos compactSamplesD6Chunk190_component0_neg

theorem compactSamplesD6Chunk190_component1_pos : compactSamplesD6Chunk190.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk190_component1_neg : compactSamplesD6Chunk190.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk190_component1 : compactSamplesD6Chunk190.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk190_component1_pos compactSamplesD6Chunk190_component1_neg

theorem compactSamplesD6Chunk190_component2_pos : compactSamplesD6Chunk190.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk190_component2_neg : compactSamplesD6Chunk190.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk190_component2 : compactSamplesD6Chunk190.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk190_component2_pos compactSamplesD6Chunk190_component2_neg

theorem compactSamplesD6Chunk190_component3_pos : compactSamplesD6Chunk190.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk190_component3_neg : compactSamplesD6Chunk190.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk190_component3 : compactSamplesD6Chunk190.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk190_component3_pos compactSamplesD6Chunk190_component3_neg

theorem compactSamplesD6Chunk190_checked : compactSamplesD6Chunk190.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk190_component0 compactSamplesD6Chunk190_component1 compactSamplesD6Chunk190_component2 compactSamplesD6Chunk190_component3

end Goldbach.DS6.Finite
