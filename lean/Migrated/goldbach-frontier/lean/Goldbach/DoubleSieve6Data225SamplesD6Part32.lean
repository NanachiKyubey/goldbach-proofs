import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk063 : List (CompactSampleData 6) := [
  ⟨⟨![8710, 9011, 9087, 9450, 12288, 12654], 17⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![9883, 10004, 10103, 10596, 13814, 14000], 19⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk063_component0_pos : compactSamplesD6Chunk063.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk063_component0_neg : compactSamplesD6Chunk063.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk063_component0 : compactSamplesD6Chunk063.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk063_component0_pos compactSamplesD6Chunk063_component0_neg

theorem compactSamplesD6Chunk063_component1_pos : compactSamplesD6Chunk063.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk063_component1_neg : compactSamplesD6Chunk063.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk063_component1 : compactSamplesD6Chunk063.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk063_component1_pos compactSamplesD6Chunk063_component1_neg

theorem compactSamplesD6Chunk063_component2_pos : compactSamplesD6Chunk063.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk063_component2_neg : compactSamplesD6Chunk063.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk063_component2 : compactSamplesD6Chunk063.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk063_component2_pos compactSamplesD6Chunk063_component2_neg

theorem compactSamplesD6Chunk063_component3_pos : compactSamplesD6Chunk063.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk063_component3_neg : compactSamplesD6Chunk063.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk063_component3 : compactSamplesD6Chunk063.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk063_component3_pos compactSamplesD6Chunk063_component3_neg

theorem compactSamplesD6Chunk063_checked : compactSamplesD6Chunk063.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk063_component0 compactSamplesD6Chunk063_component1 compactSamplesD6Chunk063_component2 compactSamplesD6Chunk063_component3

def compactSamplesD6Chunk064 : List (CompactSampleData 6) := [
  ⟨⟨![7228, 7362, 7496, 7738, 10033, 10543], 14⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![14024, 14306, 14454, 14882, 17329, 22205], 27⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9480000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk064_component0_pos : compactSamplesD6Chunk064.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk064_component0_neg : compactSamplesD6Chunk064.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk064_component0 : compactSamplesD6Chunk064.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk064_component0_pos compactSamplesD6Chunk064_component0_neg

theorem compactSamplesD6Chunk064_component1_pos : compactSamplesD6Chunk064.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk064_component1_neg : compactSamplesD6Chunk064.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk064_component1 : compactSamplesD6Chunk064.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk064_component1_pos compactSamplesD6Chunk064_component1_neg

theorem compactSamplesD6Chunk064_component2_pos : compactSamplesD6Chunk064.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk064_component2_neg : compactSamplesD6Chunk064.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk064_component2 : compactSamplesD6Chunk064.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk064_component2_pos compactSamplesD6Chunk064_component2_neg

theorem compactSamplesD6Chunk064_component3_pos : compactSamplesD6Chunk064.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk064_component3_neg : compactSamplesD6Chunk064.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk064_component3 : compactSamplesD6Chunk064.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk064_component3_pos compactSamplesD6Chunk064_component3_neg

theorem compactSamplesD6Chunk064_checked : compactSamplesD6Chunk064.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk064_component0 compactSamplesD6Chunk064_component1 compactSamplesD6Chunk064_component2 compactSamplesD6Chunk064_component3

end Goldbach.DS6.Finite
