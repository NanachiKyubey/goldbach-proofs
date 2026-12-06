import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk017 : List (CompactSampleData 6) := [
  ⟨⟨![8838, 9156, 9308, 9572, 10002, 17924], 18⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11880000000⟩, ⟨12002222222, 11771111188⟩⟩⟩,
  ⟨⟨![9972, 10025, 10131, 10741, 10934, 20197], 20⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11760000076⟩⟩⟩]

theorem compactSamplesD6Chunk017_component0_pos : compactSamplesD6Chunk017.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk017_component0_neg : compactSamplesD6Chunk017.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk017_component0 : compactSamplesD6Chunk017.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk017_component0_pos compactSamplesD6Chunk017_component0_neg

theorem compactSamplesD6Chunk017_component1_pos : compactSamplesD6Chunk017.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk017_component1_neg : compactSamplesD6Chunk017.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk017_component1 : compactSamplesD6Chunk017.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk017_component1_pos compactSamplesD6Chunk017_component1_neg

theorem compactSamplesD6Chunk017_component2_pos : compactSamplesD6Chunk017.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk017_component2_neg : compactSamplesD6Chunk017.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk017_component2 : compactSamplesD6Chunk017.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk017_component2_pos compactSamplesD6Chunk017_component2_neg

theorem compactSamplesD6Chunk017_component3_pos : compactSamplesD6Chunk017.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk017_component3_neg : compactSamplesD6Chunk017.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk017_component3 : compactSamplesD6Chunk017.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk017_component3_pos compactSamplesD6Chunk017_component3_neg

theorem compactSamplesD6Chunk017_checked : compactSamplesD6Chunk017.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk017_component0 compactSamplesD6Chunk017_component1 compactSamplesD6Chunk017_component2 compactSamplesD6Chunk017_component3

def compactSamplesD6Chunk018 : List (CompactSampleData 6) := [
  ⟨⟨![7908, 8084, 8260, 8436, 8480, 16432], 16⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11970000000⟩, ⟨12002222222, 11737777852⟩⟩⟩,
  ⟨⟨![8344, 8710, 9011, 9087, 9450, 16598], 17⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11793333412⟩⟩⟩]

theorem compactSamplesD6Chunk018_component0_pos : compactSamplesD6Chunk018.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk018_component0_neg : compactSamplesD6Chunk018.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk018_component0 : compactSamplesD6Chunk018.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk018_component0_pos compactSamplesD6Chunk018_component0_neg

theorem compactSamplesD6Chunk018_component1_pos : compactSamplesD6Chunk018.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk018_component1_neg : compactSamplesD6Chunk018.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk018_component1 : compactSamplesD6Chunk018.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk018_component1_pos compactSamplesD6Chunk018_component1_neg

theorem compactSamplesD6Chunk018_component2_pos : compactSamplesD6Chunk018.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk018_component2_neg : compactSamplesD6Chunk018.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk018_component2 : compactSamplesD6Chunk018.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk018_component2_pos compactSamplesD6Chunk018_component2_neg

theorem compactSamplesD6Chunk018_component3_pos : compactSamplesD6Chunk018.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk018_component3_neg : compactSamplesD6Chunk018.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk018_component3 : compactSamplesD6Chunk018.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk018_component3_pos compactSamplesD6Chunk018_component3_neg

theorem compactSamplesD6Chunk018_checked : compactSamplesD6Chunk018.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk018_component0 compactSamplesD6Chunk018_component1 compactSamplesD6Chunk018_component2 compactSamplesD6Chunk018_component3

end Goldbach.DS6.Finite
