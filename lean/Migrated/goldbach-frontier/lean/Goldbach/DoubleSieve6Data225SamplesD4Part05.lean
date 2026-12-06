import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD4Chunk017 : List (CompactSampleData 4) := [
  ⟨⟨![5316, 5344, 5400, 5540], 6⟩, ⟨⟨140000000, 140000000⟩, ⟨66666662, 62222224⟩, ⟨0, 0⟩, ⟨26666664, 0⟩⟩⟩,
  ⟨⟨![4592, 5400, 5512, 6096], 6⟩, ⟨⟨140000000, 140000000⟩, ⟨64444440, 57777780⟩, ⟨0, 0⟩, ⟨16666666, 4444444⟩⟩⟩,
  ⟨⟨![7424, 7832, 8088, 9056], 9⟩, ⟨⟨140000000, 140000000⟩, ⟨66666662, 57777780⟩, ⟨0, 0⟩, ⟨15555554, 6666666⟩⟩⟩,
  ⟨⟨![3646, 5400, 5512, 7042], 6⟩, ⟨⟨100000000, 100000000⟩, ⟨53333334, 53333334⟩, ⟨0, 0⟩, ⟨8888888, 0⟩⟩⟩]

theorem compactSamplesD4Chunk017_component0_pos : compactSamplesD4Chunk017.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk017_component0_neg : compactSamplesD4Chunk017.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk017_component0 : compactSamplesD4Chunk017.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk017_component0_pos compactSamplesD4Chunk017_component0_neg

theorem compactSamplesD4Chunk017_component1_pos : compactSamplesD4Chunk017.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk017_component1_neg : compactSamplesD4Chunk017.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk017_component1 : compactSamplesD4Chunk017.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk017_component1_pos compactSamplesD4Chunk017_component1_neg

theorem compactSamplesD4Chunk017_component2_pos : compactSamplesD4Chunk017.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk017_component2_neg : compactSamplesD4Chunk017.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk017_component2 : compactSamplesD4Chunk017.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk017_component2_pos compactSamplesD4Chunk017_component2_neg

theorem compactSamplesD4Chunk017_component3_pos : compactSamplesD4Chunk017.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk017_component3_neg : compactSamplesD4Chunk017.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk017_component3 : compactSamplesD4Chunk017.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk017_component3_pos compactSamplesD4Chunk017_component3_neg

theorem compactSamplesD4Chunk017_checked : compactSamplesD4Chunk017.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk017_component0 compactSamplesD4Chunk017_component1 compactSamplesD4Chunk017_component2 compactSamplesD4Chunk017_component3

def compactSamplesD4Chunk018 : List (CompactSampleData 4) := [
  ⟨⟨![4996, 6392, 7080, 10332], 8⟩, ⟨⟨100000000, 100000000⟩, ⟨53333334, 53333334⟩, ⟨0, 0⟩, ⟨8888888, 4444444⟩⟩⟩,
  ⟨⟨![5293, 5585, 6486, 11436], 8⟩, ⟨⟨80000000, 80000000⟩, ⟨53333336, 53333334⟩, ⟨0, 0⟩, ⟨4444444, 0⟩⟩⟩,
  ⟨⟨![2644, 3572, 3684, 4500], 4⟩, ⟨⟨120000000, 120000000⟩, ⟨53333332, 53333334⟩, ⟨0, 0⟩, ⟨13333332, 4444444⟩⟩⟩,
  ⟨⟨![4212, 4852, 5396, 7140], 6⟩, ⟨⟨120000000, 120000000⟩, ⟨53333332, 53333334⟩, ⟨0, 0⟩, ⟨13333332, 8888888⟩⟩⟩]

theorem compactSamplesD4Chunk018_component0_pos : compactSamplesD4Chunk018.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk018_component0_neg : compactSamplesD4Chunk018.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk018_component0 : compactSamplesD4Chunk018.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk018_component0_pos compactSamplesD4Chunk018_component0_neg

theorem compactSamplesD4Chunk018_component1_pos : compactSamplesD4Chunk018.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk018_component1_neg : compactSamplesD4Chunk018.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk018_component1 : compactSamplesD4Chunk018.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk018_component1_pos compactSamplesD4Chunk018_component1_neg

theorem compactSamplesD4Chunk018_component2_pos : compactSamplesD4Chunk018.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk018_component2_neg : compactSamplesD4Chunk018.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk018_component2 : compactSamplesD4Chunk018.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk018_component2_pos compactSamplesD4Chunk018_component2_neg

theorem compactSamplesD4Chunk018_component3_pos : compactSamplesD4Chunk018.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk018_component3_neg : compactSamplesD4Chunk018.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk018_component3 : compactSamplesD4Chunk018.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk018_component3_pos compactSamplesD4Chunk018_component3_neg

theorem compactSamplesD4Chunk018_checked : compactSamplesD4Chunk018.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk018_component0 compactSamplesD4Chunk018_component1 compactSamplesD4Chunk018_component2 compactSamplesD4Chunk018_component3

def compactSamplesD4Chunk019 : List (CompactSampleData 4) := [
  ⟨⟨![2700, 3600, 3656, 4444], 4⟩, ⟨⟨140000000, 140000000⟩, ⟨53333330, 53333334⟩, ⟨0, 0⟩, ⟨17777776, 8888888⟩⟩⟩,
  ⟨⟨![4460, 5072, 5272, 6796], 6⟩, ⟨⟨140000000, 140000000⟩, ⟨53333330, 53333334⟩, ⟨0, 0⟩, ⟨17777776, 13333332⟩⟩⟩,
  ⟨⟨![7599, 8058, 9367, 18176], 12⟩, ⟨⟨80000000, 80000000⟩, ⟨53333336, 48888890⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4896, 5114, 5550, 13240], 8⟩, ⟨⟨80000000, 80000000⟩, ⟨53333336, 53333334⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem compactSamplesD4Chunk019_component0_pos : compactSamplesD4Chunk019.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk019_component0_neg : compactSamplesD4Chunk019.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk019_component0 : compactSamplesD4Chunk019.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk019_component0_pos compactSamplesD4Chunk019_component0_neg

theorem compactSamplesD4Chunk019_component1_pos : compactSamplesD4Chunk019.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk019_component1_neg : compactSamplesD4Chunk019.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk019_component1 : compactSamplesD4Chunk019.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk019_component1_pos compactSamplesD4Chunk019_component1_neg

theorem compactSamplesD4Chunk019_component2_pos : compactSamplesD4Chunk019.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk019_component2_neg : compactSamplesD4Chunk019.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk019_component2 : compactSamplesD4Chunk019.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk019_component2_pos compactSamplesD4Chunk019_component2_neg

theorem compactSamplesD4Chunk019_component3_pos : compactSamplesD4Chunk019.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk019_component3_neg : compactSamplesD4Chunk019.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk019_component3 : compactSamplesD4Chunk019.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk019_component3_pos compactSamplesD4Chunk019_component3_neg

theorem compactSamplesD4Chunk019_checked : compactSamplesD4Chunk019.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk019_component0 compactSamplesD4Chunk019_component1 compactSamplesD4Chunk019_component2 compactSamplesD4Chunk019_component3

def compactSamplesD4Chunk020 : List (CompactSampleData 4) := [
  ⟨⟨![2298, 2349, 2451, 7302], 4⟩, ⟨⟨100000000, 100000000⟩, ⟨53333336, 53333334⟩, ⟨20000000, 0⟩, ⟨3333334, 0⟩⟩⟩,
  ⟨⟨![5154, 6890, 8151, 8605], 8⟩, ⟨⟨120000000, 120000000⟩, ⟨57777776, 53333336⟩, ⟨0, 0⟩, ⟨6666668, 4444444⟩⟩⟩,
  ⟨⟨![2960, 3136, 3976, 4328], 4⟩, ⟨⟨120000000, 120000000⟩, ⟨57777776, 53333336⟩, ⟨0, 0⟩, ⟨6666668, 4444444⟩⟩⟩,
  ⟨⟨![4448, 5312, 5744, 6096], 6⟩, ⟨⟨140000000, 140000000⟩, ⟨57777774, 53333336⟩, ⟨0, 0⟩, ⟨11111112, 7039682⟩⟩⟩]

theorem compactSamplesD4Chunk020_component0_pos : compactSamplesD4Chunk020.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk020_component0_neg : compactSamplesD4Chunk020.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk020_component0 : compactSamplesD4Chunk020.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk020_component0_pos compactSamplesD4Chunk020_component0_neg

theorem compactSamplesD4Chunk020_component1_pos : compactSamplesD4Chunk020.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk020_component1_neg : compactSamplesD4Chunk020.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk020_component1 : compactSamplesD4Chunk020.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk020_component1_pos compactSamplesD4Chunk020_component1_neg

theorem compactSamplesD4Chunk020_component2_pos : compactSamplesD4Chunk020.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk020_component2_neg : compactSamplesD4Chunk020.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk020_component2 : compactSamplesD4Chunk020.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk020_component2_pos compactSamplesD4Chunk020_component2_neg

theorem compactSamplesD4Chunk020_component3_pos : compactSamplesD4Chunk020.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk020_component3_neg : compactSamplesD4Chunk020.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk020_component3 : compactSamplesD4Chunk020.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk020_component3_pos compactSamplesD4Chunk020_component3_neg

theorem compactSamplesD4Chunk020_checked : compactSamplesD4Chunk020.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk020_component0 compactSamplesD4Chunk020_component1 compactSamplesD4Chunk020_component2 compactSamplesD4Chunk020_component3

end Goldbach.DS6.Finite
