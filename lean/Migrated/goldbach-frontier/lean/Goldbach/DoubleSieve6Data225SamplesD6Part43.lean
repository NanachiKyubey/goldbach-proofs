import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk085 : List (CompactSampleData 6) := [
  ⟨⟨![3256, 3298, 3354, 3382, 4092, 4218], 6⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![5436, 5520, 5576, 5632, 6226, 7610], 10⟩, ⟨⟨9360000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9560000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk085_component0_pos : compactSamplesD6Chunk085.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk085_component0_neg : compactSamplesD6Chunk085.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk085_component0 : compactSamplesD6Chunk085.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk085_component0_pos compactSamplesD6Chunk085_component0_neg

theorem compactSamplesD6Chunk085_component1_pos : compactSamplesD6Chunk085.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk085_component1_neg : compactSamplesD6Chunk085.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk085_component1 : compactSamplesD6Chunk085.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk085_component1_pos compactSamplesD6Chunk085_component1_neg

theorem compactSamplesD6Chunk085_component2_pos : compactSamplesD6Chunk085.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk085_component2_neg : compactSamplesD6Chunk085.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk085_component2 : compactSamplesD6Chunk085.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk085_component2_pos compactSamplesD6Chunk085_component2_neg

theorem compactSamplesD6Chunk085_component3_pos : compactSamplesD6Chunk085.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk085_component3_neg : compactSamplesD6Chunk085.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk085_component3 : compactSamplesD6Chunk085.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk085_component3_pos compactSamplesD6Chunk085_component3_neg

theorem compactSamplesD6Chunk085_checked : compactSamplesD6Chunk085.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk085_component0 compactSamplesD6Chunk085_component1 compactSamplesD6Chunk085_component2 compactSamplesD6Chunk085_component3

def compactSamplesD6Chunk086 : List (CompactSampleData 6) := [
  ⟨⟨![4360, 4444, 4486, 4514, 5484, 5512], 8⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![4374, 4430, 4472, 4514, 5484, 5526], 8⟩, ⟨⟨9340000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9580000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk086_component0_pos : compactSamplesD6Chunk086.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk086_component0_neg : compactSamplesD6Chunk086.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk086_component0 : compactSamplesD6Chunk086.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk086_component0_pos compactSamplesD6Chunk086_component0_neg

theorem compactSamplesD6Chunk086_component1_pos : compactSamplesD6Chunk086.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk086_component1_neg : compactSamplesD6Chunk086.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk086_component1 : compactSamplesD6Chunk086.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk086_component1_pos compactSamplesD6Chunk086_component1_neg

theorem compactSamplesD6Chunk086_component2_pos : compactSamplesD6Chunk086.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk086_component2_neg : compactSamplesD6Chunk086.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk086_component2 : compactSamplesD6Chunk086.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk086_component2_pos compactSamplesD6Chunk086_component2_neg

theorem compactSamplesD6Chunk086_component3_pos : compactSamplesD6Chunk086.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk086_component3_neg : compactSamplesD6Chunk086.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk086_component3 : compactSamplesD6Chunk086.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk086_component3_pos compactSamplesD6Chunk086_component3_neg

theorem compactSamplesD6Chunk086_checked : compactSamplesD6Chunk086.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk086_component0 compactSamplesD6Chunk086_component1 compactSamplesD6Chunk086_component2 compactSamplesD6Chunk086_component3

end Goldbach.DS6.Finite
