import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk077 : List (CompactSampleData 5) := [
  ⟨⟨![12484, 13264, 13807, 14665, 21380], 21⟩, ⟨⟨140000000, 180000000⟩, ⟨104444448, 91111112⟩, ⟨0, 0⟩, ⟨6666670, 0⟩⟩⟩,
  ⟨⟨![4596, 4698, 4902, 6214, 8390], 8⟩, ⟨⟨180000000, 200000000⟩, ⟨108888892, 93333334⟩, ⟨0, 0⟩, ⟨8888892, 2222222⟩⟩⟩,
  ⟨⟨![6352, 6686, 7006, 7209, 12347], 11⟩, ⟨⟨140000000, 180000000⟩, ⟨95555560, 86666666⟩, ⟨0, 0⟩, ⟨4444444, 0⟩⟩⟩]

theorem compactSamplesD5Chunk077_component0_pos : compactSamplesD5Chunk077.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk077_component0_neg : compactSamplesD5Chunk077.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk077_component0 : compactSamplesD5Chunk077.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk077_component0_pos compactSamplesD5Chunk077_component0_neg

theorem compactSamplesD5Chunk077_component1_pos : compactSamplesD5Chunk077.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk077_component1_neg : compactSamplesD5Chunk077.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk077_component1 : compactSamplesD5Chunk077.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk077_component1_pos compactSamplesD5Chunk077_component1_neg

theorem compactSamplesD5Chunk077_component2_pos : compactSamplesD5Chunk077.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk077_component2_neg : compactSamplesD5Chunk077.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk077_component2 : compactSamplesD5Chunk077.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk077_component2_pos compactSamplesD5Chunk077_component2_neg

theorem compactSamplesD5Chunk077_component3_pos : compactSamplesD5Chunk077.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk077_component3_neg : compactSamplesD5Chunk077.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk077_component3 : compactSamplesD5Chunk077.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk077_component3_pos compactSamplesD5Chunk077_component3_neg

theorem compactSamplesD5Chunk077_checked : compactSamplesD5Chunk077.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk077_component0 compactSamplesD5Chunk077_component1 compactSamplesD5Chunk077_component2 compactSamplesD5Chunk077_component3

def compactSamplesD5Chunk078 : List (CompactSampleData 5) := [
  ⟨⟨![4596, 4698, 4902, 5439, 9165], 8⟩, ⟨⟨180000000, 200000000⟩, ⟨97777782, 88888888⟩, ⟨0, 0⟩, ⟨7777778, 4444444⟩⟩⟩,
  ⟨⟨![2864, 2915, 3068, 3170, 5983], 5⟩, ⟨⟨220000000, 220000000⟩, ⟨100000004, 91111110⟩, ⟨0, 0⟩, ⟨11111112, 8888888⟩⟩⟩,
  ⟨⟨![2864, 2949, 3000, 3102, 6085], 5⟩, ⟨⟨260000000, 240000000⟩, ⟨102222226, 93333332⟩, ⟨0, 0⟩, ⟨14444446, 13333332⟩⟩⟩]

theorem compactSamplesD5Chunk078_component0_pos : compactSamplesD5Chunk078.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk078_component0_neg : compactSamplesD5Chunk078.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk078_component0 : compactSamplesD5Chunk078.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk078_component0_pos compactSamplesD5Chunk078_component0_neg

theorem compactSamplesD5Chunk078_component1_pos : compactSamplesD5Chunk078.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk078_component1_neg : compactSamplesD5Chunk078.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk078_component1 : compactSamplesD5Chunk078.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk078_component1_pos compactSamplesD5Chunk078_component1_neg

theorem compactSamplesD5Chunk078_component2_pos : compactSamplesD5Chunk078.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk078_component2_neg : compactSamplesD5Chunk078.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk078_component2 : compactSamplesD5Chunk078.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk078_component2_pos compactSamplesD5Chunk078_component2_neg

theorem compactSamplesD5Chunk078_component3_pos : compactSamplesD5Chunk078.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk078_component3_neg : compactSamplesD5Chunk078.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk078_component3 : compactSamplesD5Chunk078.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk078_component3_pos compactSamplesD5Chunk078_component3_neg

theorem compactSamplesD5Chunk078_checked : compactSamplesD5Chunk078.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk078_component0 compactSamplesD5Chunk078_component1 compactSamplesD5Chunk078_component2 compactSamplesD5Chunk078_component3

def compactSamplesD5Chunk079 : List (CompactSampleData 5) := [
  ⟨⟨![2864, 2898, 2949, 3051, 6238], 5⟩, ⟨⟨300000000, 260000000⟩, ⟨104444448, 95555554⟩, ⟨0, 0⟩, ⟨17777780, 17777776⟩⟩⟩,
  ⟨⟨![4008, 4031, 4077, 6519, 6565], 7⟩, ⟨⟨240000000, 140000000⟩, ⟨97777776, 75555558⟩, ⟨0, 0⟩, ⟨12206354, 2595238⟩⟩⟩]

theorem compactSamplesD5Chunk079_component0_pos : compactSamplesD5Chunk079.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk079_component0_neg : compactSamplesD5Chunk079.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk079_component0 : compactSamplesD5Chunk079.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk079_component0_pos compactSamplesD5Chunk079_component0_neg

theorem compactSamplesD5Chunk079_component1_pos : compactSamplesD5Chunk079.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk079_component1_neg : compactSamplesD5Chunk079.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk079_component1 : compactSamplesD5Chunk079.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk079_component1_pos compactSamplesD5Chunk079_component1_neg

theorem compactSamplesD5Chunk079_component2_pos : compactSamplesD5Chunk079.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk079_component2_neg : compactSamplesD5Chunk079.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk079_component2 : compactSamplesD5Chunk079.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk079_component2_pos compactSamplesD5Chunk079_component2_neg

theorem compactSamplesD5Chunk079_component3_pos : compactSamplesD5Chunk079.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk079_component3_neg : compactSamplesD5Chunk079.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk079_component3 : compactSamplesD5Chunk079.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk079_component3_pos compactSamplesD5Chunk079_component3_neg

theorem compactSamplesD5Chunk079_checked : compactSamplesD5Chunk079.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk079_component0 compactSamplesD5Chunk079_component1 compactSamplesD5Chunk079_component2 compactSamplesD5Chunk079_component3

end Goldbach.DS6.Finite
