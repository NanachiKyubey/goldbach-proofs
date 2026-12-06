import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk021 : List (CompactSampleData 6) := [
  ⟨⟨![10593, 10779, 10886, 11050, 11728, 20564], 21⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11820000000⟩, ⟨12002222222, 11793333412⟩⟩⟩,
  ⟨⟨![8634, 8786, 9011, 9087, 9450, 16232], 17⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11760000000⟩, ⟨12002222222, 11815555636⟩⟩⟩]

theorem compactSamplesD6Chunk021_component0_pos : compactSamplesD6Chunk021.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk021_component0_neg : compactSamplesD6Chunk021.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk021_component0 : compactSamplesD6Chunk021.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk021_component0_pos compactSamplesD6Chunk021_component0_neg

theorem compactSamplesD6Chunk021_component1_pos : compactSamplesD6Chunk021.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk021_component1_neg : compactSamplesD6Chunk021.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk021_component1 : compactSamplesD6Chunk021.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk021_component1_pos compactSamplesD6Chunk021_component1_neg

theorem compactSamplesD6Chunk021_component2_pos : compactSamplesD6Chunk021.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk021_component2_neg : compactSamplesD6Chunk021.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk021_component2 : compactSamplesD6Chunk021.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk021_component2_pos compactSamplesD6Chunk021_component2_neg

theorem compactSamplesD6Chunk021_component3_pos : compactSamplesD6Chunk021.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk021_component3_neg : compactSamplesD6Chunk021.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk021_component3 : compactSamplesD6Chunk021.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk021_component3_pos compactSamplesD6Chunk021_component3_neg

theorem compactSamplesD6Chunk021_checked : compactSamplesD6Chunk021.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk021_component0 compactSamplesD6Chunk021_component1 compactSamplesD6Chunk021_component2 compactSamplesD6Chunk021_component3

def compactSamplesD6Chunk022 : List (CompactSampleData 6) := [
  ⟨⟨![9274, 9408, 9475, 9676, 9974, 16993], 18⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11730000000⟩, ⟨12002222222, 11826666748⟩⟩⟩,
  ⟨⟨![11976, 12110, 12177, 12311, 12660, 21566], 23⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11700000000⟩, ⟨12002222222, 11837777860⟩⟩⟩]

theorem compactSamplesD6Chunk022_component0_pos : compactSamplesD6Chunk022.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk022_component0_neg : compactSamplesD6Chunk022.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk022_component0 : compactSamplesD6Chunk022.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk022_component0_pos compactSamplesD6Chunk022_component0_neg

theorem compactSamplesD6Chunk022_component1_pos : compactSamplesD6Chunk022.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk022_component1_neg : compactSamplesD6Chunk022.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk022_component1 : compactSamplesD6Chunk022.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk022_component1_pos compactSamplesD6Chunk022_component1_neg

theorem compactSamplesD6Chunk022_component2_pos : compactSamplesD6Chunk022.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk022_component2_neg : compactSamplesD6Chunk022.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk022_component2 : compactSamplesD6Chunk022.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk022_component2_pos compactSamplesD6Chunk022_component2_neg

theorem compactSamplesD6Chunk022_component3_pos : compactSamplesD6Chunk022.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk022_component3_neg : compactSamplesD6Chunk022.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk022_component3 : compactSamplesD6Chunk022.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk022_component3_pos compactSamplesD6Chunk022_component3_neg

theorem compactSamplesD6Chunk022_checked : compactSamplesD6Chunk022.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk022_component0 compactSamplesD6Chunk022_component1 compactSamplesD6Chunk022_component2 compactSamplesD6Chunk022_component3

end Goldbach.DS6.Finite
