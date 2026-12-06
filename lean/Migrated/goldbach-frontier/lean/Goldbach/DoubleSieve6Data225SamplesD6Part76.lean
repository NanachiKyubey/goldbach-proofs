import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk151 : List (CompactSampleData 6) := [
  ⟨⟨![9474, 9742, 11032, 11802, 13620, 16330], 20⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7098293682⟩⟩⟩,
  ⟨⟨![9474, 9816, 10902, 11728, 12988, 17092], 20⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7180000000⟩, ⟨7200000000, 7102738126⟩⟩⟩]

theorem compactSamplesD6Chunk151_component0_pos : compactSamplesD6Chunk151.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk151_component0_neg : compactSamplesD6Chunk151.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk151_component0 : compactSamplesD6Chunk151.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk151_component0_pos compactSamplesD6Chunk151_component0_neg

theorem compactSamplesD6Chunk151_component1_pos : compactSamplesD6Chunk151.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk151_component1_neg : compactSamplesD6Chunk151.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk151_component1 : compactSamplesD6Chunk151.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk151_component1_pos compactSamplesD6Chunk151_component1_neg

theorem compactSamplesD6Chunk151_component2_pos : compactSamplesD6Chunk151.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk151_component2_neg : compactSamplesD6Chunk151.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk151_component2 : compactSamplesD6Chunk151.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk151_component2_pos compactSamplesD6Chunk151_component2_neg

theorem compactSamplesD6Chunk151_component3_pos : compactSamplesD6Chunk151.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk151_component3_neg : compactSamplesD6Chunk151.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk151_component3 : compactSamplesD6Chunk151.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk151_component3_pos compactSamplesD6Chunk151_component3_neg

theorem compactSamplesD6Chunk151_checked : compactSamplesD6Chunk151.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk151_component0 compactSamplesD6Chunk151_component1 compactSamplesD6Chunk151_component2 compactSamplesD6Chunk151_component3

def compactSamplesD6Chunk152 : List (CompactSampleData 6) := [
  ⟨⟨![10147, 11054, 11430, 12061, 15385, 15523], 21⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![13696, 14529, 15104, 16254, 20192, 21025], 28⟩, ⟨⟨7140000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7160000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

theorem compactSamplesD6Chunk152_component0_pos : compactSamplesD6Chunk152.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk152_component0_neg : compactSamplesD6Chunk152.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk152_component0 : compactSamplesD6Chunk152.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk152_component0_pos compactSamplesD6Chunk152_component0_neg

theorem compactSamplesD6Chunk152_component1_pos : compactSamplesD6Chunk152.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk152_component1_neg : compactSamplesD6Chunk152.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk152_component1 : compactSamplesD6Chunk152.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk152_component1_pos compactSamplesD6Chunk152_component1_neg

theorem compactSamplesD6Chunk152_component2_pos : compactSamplesD6Chunk152.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk152_component2_neg : compactSamplesD6Chunk152.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk152_component2 : compactSamplesD6Chunk152.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk152_component2_pos compactSamplesD6Chunk152_component2_neg

theorem compactSamplesD6Chunk152_component3_pos : compactSamplesD6Chunk152.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk152_component3_neg : compactSamplesD6Chunk152.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk152_component3 : compactSamplesD6Chunk152.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk152_component3_pos compactSamplesD6Chunk152_component3_neg

theorem compactSamplesD6Chunk152_checked : compactSamplesD6Chunk152.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk152_component0 compactSamplesD6Chunk152_component1 compactSamplesD6Chunk152_component2 compactSamplesD6Chunk152_component3

end Goldbach.DS6.Finite
