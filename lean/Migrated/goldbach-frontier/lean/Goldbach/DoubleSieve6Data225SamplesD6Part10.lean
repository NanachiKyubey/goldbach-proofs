import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk019 : List (CompactSampleData 6) := [
  ⟨⟨![10392, 10606, 10971, 11140, 11714, 20777], 21⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11850000000⟩, ⟨12002222222, 11782222300⟩⟩⟩,
  ⟨⟨![6500, 6606, 6942, 6995, 7172, 12585], 13⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11790000000⟩, ⟨12002222222, 11804444524⟩⟩⟩]

theorem compactSamplesD6Chunk019_component0_pos : compactSamplesD6Chunk019.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk019_component0_neg : compactSamplesD6Chunk019.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk019_component0 : compactSamplesD6Chunk019.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk019_component0_pos compactSamplesD6Chunk019_component0_neg

theorem compactSamplesD6Chunk019_component1_pos : compactSamplesD6Chunk019.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk019_component1_neg : compactSamplesD6Chunk019.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk019_component1 : compactSamplesD6Chunk019.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk019_component1_pos compactSamplesD6Chunk019_component1_neg

theorem compactSamplesD6Chunk019_component2_pos : compactSamplesD6Chunk019.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk019_component2_neg : compactSamplesD6Chunk019.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk019_component2 : compactSamplesD6Chunk019.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk019_component2_pos compactSamplesD6Chunk019_component2_neg

theorem compactSamplesD6Chunk019_component3_pos : compactSamplesD6Chunk019.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk019_component3_neg : compactSamplesD6Chunk019.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk019_component3 : compactSamplesD6Chunk019.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk019_component3_pos compactSamplesD6Chunk019_component3_neg

theorem compactSamplesD6Chunk019_checked : compactSamplesD6Chunk019.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk019_component0 compactSamplesD6Chunk019_component1 compactSamplesD6Chunk019_component2 compactSamplesD6Chunk019_component3

def compactSamplesD6Chunk020 : List (CompactSampleData 6) := [
  ⟨⟨![7952, 8128, 8216, 8392, 8436, 16476], 16⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11726666740⟩⟩⟩,
  ⟨⟨![9499, 9883, 10004, 10103, 10596, 18315], 19⟩, ⟨⟨11870000000, 11870000000⟩, ⟨12386666660, 12511111072⟩, ⟨12000000000, 11790000000⟩, ⟨12002222222, 11804444524⟩⟩⟩]

theorem compactSamplesD6Chunk020_component0_pos : compactSamplesD6Chunk020.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk020_component0_neg : compactSamplesD6Chunk020.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk020_component0 : compactSamplesD6Chunk020.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk020_component0_pos compactSamplesD6Chunk020_component0_neg

theorem compactSamplesD6Chunk020_component1_pos : compactSamplesD6Chunk020.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk020_component1_neg : compactSamplesD6Chunk020.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk020_component1 : compactSamplesD6Chunk020.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk020_component1_pos compactSamplesD6Chunk020_component1_neg

theorem compactSamplesD6Chunk020_component2_pos : compactSamplesD6Chunk020.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk020_component2_neg : compactSamplesD6Chunk020.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk020_component2 : compactSamplesD6Chunk020.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk020_component2_pos compactSamplesD6Chunk020_component2_neg

theorem compactSamplesD6Chunk020_component3_pos : compactSamplesD6Chunk020.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk020_component3_neg : compactSamplesD6Chunk020.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk020_component3 : compactSamplesD6Chunk020.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk020_component3_pos compactSamplesD6Chunk020_component3_neg

theorem compactSamplesD6Chunk020_checked : compactSamplesD6Chunk020.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk020_component0 compactSamplesD6Chunk020_component1 compactSamplesD6Chunk020_component2 compactSamplesD6Chunk020_component3

end Goldbach.DS6.Finite
