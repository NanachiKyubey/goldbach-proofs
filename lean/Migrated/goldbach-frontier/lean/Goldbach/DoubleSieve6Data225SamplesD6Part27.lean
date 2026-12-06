import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk053 : List (CompactSampleData 6) := [
  ⟨⟨![5788, 6184, 6272, 6316, 9232, 9408], 12⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![9539, 10278, 10486, 11018, 15022, 15657], 20⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

theorem compactSamplesD6Chunk053_component0_pos : compactSamplesD6Chunk053.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk053_component0_neg : compactSamplesD6Chunk053.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk053_component0 : compactSamplesD6Chunk053.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk053_component0_pos compactSamplesD6Chunk053_component0_neg

theorem compactSamplesD6Chunk053_component1_pos : compactSamplesD6Chunk053.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk053_component1_neg : compactSamplesD6Chunk053.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk053_component1 : compactSamplesD6Chunk053.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk053_component1_pos compactSamplesD6Chunk053_component1_neg

theorem compactSamplesD6Chunk053_component2_pos : compactSamplesD6Chunk053.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk053_component2_neg : compactSamplesD6Chunk053.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk053_component2 : compactSamplesD6Chunk053.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk053_component2_pos compactSamplesD6Chunk053_component2_neg

theorem compactSamplesD6Chunk053_component3_pos : compactSamplesD6Chunk053.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk053_component3_neg : compactSamplesD6Chunk053.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk053_component3 : compactSamplesD6Chunk053.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk053_component3_pos compactSamplesD6Chunk053_component3_neg

theorem compactSamplesD6Chunk053_checked : compactSamplesD6Chunk053.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk053_component0 compactSamplesD6Chunk053_component1 compactSamplesD6Chunk053_component2 compactSamplesD6Chunk053_component3

def compactSamplesD6Chunk054 : List (CompactSampleData 6) := [
  ⟨⟨![7755, 8049, 8211, 8710, 12122, 12753], 16⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10071111076⟩, ⟨9600000000, 9600000000⟩, ⟨9600000000, 9457777832⟩⟩⟩,
  ⟨⟨![8221, 8548, 8830, 9464, 13008, 13129], 17⟩, ⟨⟨9440000000, 9560000000⟩, ⟨9964444440, 10075555520⟩, ⟨9600000000, 9570000000⟩, ⟨9600000000, 9462222276⟩⟩⟩]

theorem compactSamplesD6Chunk054_component0_pos : compactSamplesD6Chunk054.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk054_component0_neg : compactSamplesD6Chunk054.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk054_component0 : compactSamplesD6Chunk054.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk054_component0_pos compactSamplesD6Chunk054_component0_neg

theorem compactSamplesD6Chunk054_component1_pos : compactSamplesD6Chunk054.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk054_component1_neg : compactSamplesD6Chunk054.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk054_component1 : compactSamplesD6Chunk054.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk054_component1_pos compactSamplesD6Chunk054_component1_neg

theorem compactSamplesD6Chunk054_component2_pos : compactSamplesD6Chunk054.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk054_component2_neg : compactSamplesD6Chunk054.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk054_component2 : compactSamplesD6Chunk054.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk054_component2_pos compactSamplesD6Chunk054_component2_neg

theorem compactSamplesD6Chunk054_component3_pos : compactSamplesD6Chunk054.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk054_component3_neg : compactSamplesD6Chunk054.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk054_component3 : compactSamplesD6Chunk054.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk054_component3_pos compactSamplesD6Chunk054_component3_neg

theorem compactSamplesD6Chunk054_checked : compactSamplesD6Chunk054.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk054_component0 compactSamplesD6Chunk054_component1 compactSamplesD6Chunk054_component2 compactSamplesD6Chunk054_component3

end Goldbach.DS6.Finite
