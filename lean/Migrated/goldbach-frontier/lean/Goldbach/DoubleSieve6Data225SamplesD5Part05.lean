import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk017 : List (CompactSampleData 5) := [
  ⟨⟨![6578, 7176, 7288, 8304, 17454], 13⟩, ⟨⟨3470000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![4360, 4416, 4500, 6158, 9366], 8⟩, ⟨⟨3340000000, 3360000000⟩, ⟨3551111106, 3555555544⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3349333348⟩⟩⟩,
  ⟨⟨![3270, 3298, 3382, 4190, 7460], 6⟩, ⟨⟨3380000000, 3380000000⟩, ⟨3557777774, 3557777766⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3343111128⟩⟩⟩]

theorem compactSamplesD5Chunk017_component0_pos : compactSamplesD5Chunk017.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk017_component0_neg : compactSamplesD5Chunk017.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk017_component0 : compactSamplesD5Chunk017.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk017_component0_pos compactSamplesD5Chunk017_component0_neg

theorem compactSamplesD5Chunk017_component1_pos : compactSamplesD5Chunk017.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk017_component1_neg : compactSamplesD5Chunk017.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk017_component1 : compactSamplesD5Chunk017.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk017_component1_pos compactSamplesD5Chunk017_component1_neg

theorem compactSamplesD5Chunk017_component2_pos : compactSamplesD5Chunk017.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk017_component2_neg : compactSamplesD5Chunk017.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk017_component2 : compactSamplesD5Chunk017.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk017_component2_pos compactSamplesD5Chunk017_component2_neg

theorem compactSamplesD5Chunk017_component3_pos : compactSamplesD5Chunk017.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk017_component3_neg : compactSamplesD5Chunk017.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk017_component3 : compactSamplesD5Chunk017.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk017_component3_pos compactSamplesD5Chunk017_component3_neg

theorem compactSamplesD5Chunk017_checked : compactSamplesD5Chunk017.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk017_component0 compactSamplesD5Chunk017_component1 compactSamplesD5Chunk017_component2 compactSamplesD5Chunk017_component3

def compactSamplesD5Chunk018 : List (CompactSampleData 5) := [
  ⟨⟨![2718, 2774, 2816, 3438, 6254], 5⟩, ⟨⟨3420000000, 3400000000⟩, ⟨3564444442, 3559999988⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3336888908⟩⟩⟩,
  ⟨⟨![4360, 4416, 4500, 5006, 10518], 8⟩, ⟨⟨3460000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![4416, 4472, 4500, 6046, 9366], 8⟩, ⟨⟨3330000000, 3360000000⟩, ⟨3551111106, 3555555544⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3349333348⟩⟩⟩]

theorem compactSamplesD5Chunk018_component0_pos : compactSamplesD5Chunk018.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk018_component0_neg : compactSamplesD5Chunk018.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk018_component0 : compactSamplesD5Chunk018.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk018_component0_pos compactSamplesD5Chunk018_component0_neg

theorem compactSamplesD5Chunk018_component1_pos : compactSamplesD5Chunk018.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk018_component1_neg : compactSamplesD5Chunk018.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk018_component1 : compactSamplesD5Chunk018.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk018_component1_pos compactSamplesD5Chunk018_component1_neg

theorem compactSamplesD5Chunk018_component2_pos : compactSamplesD5Chunk018.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk018_component2_neg : compactSamplesD5Chunk018.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk018_component2 : compactSamplesD5Chunk018.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk018_component2_pos compactSamplesD5Chunk018_component2_neg

theorem compactSamplesD5Chunk018_component3_pos : compactSamplesD5Chunk018.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk018_component3_neg : compactSamplesD5Chunk018.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk018_component3 : compactSamplesD5Chunk018.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk018_component3_pos compactSamplesD5Chunk018_component3_neg

theorem compactSamplesD5Chunk018_checked : compactSamplesD5Chunk018.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk018_component0 compactSamplesD5Chunk018_component1 compactSamplesD5Chunk018_component2 compactSamplesD5Chunk018_component3

def compactSamplesD5Chunk019 : List (CompactSampleData 5) := [
  ⟨⟨![2760, 2788, 2816, 3438, 6198], 5⟩, ⟨⟨3370000000, 3380000000⟩, ⟨3557777774, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3343111128⟩⟩⟩,
  ⟨⟨![2746, 2802, 2816, 3410, 6226], 5⟩, ⟨⟨3410000000, 3400000000⟩, ⟨3564444442, 3559999988⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3336888908⟩⟩⟩,
  ⟨⟨![4416, 4472, 4500, 4978, 10434], 8⟩, ⟨⟨3450000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3330666688⟩⟩⟩]

theorem compactSamplesD5Chunk019_component0_pos : compactSamplesD5Chunk019.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk019_component0_neg : compactSamplesD5Chunk019.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk019_component0 : compactSamplesD5Chunk019.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk019_component0_pos compactSamplesD5Chunk019_component0_neg

theorem compactSamplesD5Chunk019_component1_pos : compactSamplesD5Chunk019.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk019_component1_neg : compactSamplesD5Chunk019.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk019_component1 : compactSamplesD5Chunk019.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk019_component1_pos compactSamplesD5Chunk019_component1_neg

theorem compactSamplesD5Chunk019_component2_pos : compactSamplesD5Chunk019.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk019_component2_neg : compactSamplesD5Chunk019.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk019_component2 : compactSamplesD5Chunk019.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk019_component2_pos compactSamplesD5Chunk019_component2_neg

theorem compactSamplesD5Chunk019_component3_pos : compactSamplesD5Chunk019.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk019_component3_neg : compactSamplesD5Chunk019.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk019_component3 : compactSamplesD5Chunk019.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk019_component3_pos compactSamplesD5Chunk019_component3_neg

theorem compactSamplesD5Chunk019_checked : compactSamplesD5Chunk019.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk019_component0 compactSamplesD5Chunk019_component1 compactSamplesD5Chunk019_component2 compactSamplesD5Chunk019_component3

def compactSamplesD5Chunk020 : List (CompactSampleData 5) := [
  ⟨⟨![5020, 5140, 5200, 5757, 14883], 10⟩, ⟨⟨3500000000, 3420000000⟩, ⟨3553333328, 3557777766⟩, ⟨3360000000, 3300000000⟩, ⟨3360000000, 3317333350⟩⟩⟩,
  ⟨⟨![2394, 2468, 2579, 2904, 7655], 5⟩, ⟨⟨3460000000, 3420000000⟩, ⟨3544444440, 3557777766⟩, ⟨3360000000, 3320000000⟩, ⟨3360000000, 3313404778⟩⟩⟩,
  ⟨⟨![4380, 4574, 4829, 5265, 13352], 9⟩, ⟨⟨3480000000, 3420000000⟩, ⟨3553333328, 3557777766⟩, ⟨3360000000, 3320000000⟩, ⟨3360000000, 3317333350⟩⟩⟩]

theorem compactSamplesD5Chunk020_component0_pos : compactSamplesD5Chunk020.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk020_component0_neg : compactSamplesD5Chunk020.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk020_component0 : compactSamplesD5Chunk020.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk020_component0_pos compactSamplesD5Chunk020_component0_neg

theorem compactSamplesD5Chunk020_component1_pos : compactSamplesD5Chunk020.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk020_component1_neg : compactSamplesD5Chunk020.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk020_component1 : compactSamplesD5Chunk020.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk020_component1_pos compactSamplesD5Chunk020_component1_neg

theorem compactSamplesD5Chunk020_component2_pos : compactSamplesD5Chunk020.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk020_component2_neg : compactSamplesD5Chunk020.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk020_component2 : compactSamplesD5Chunk020.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk020_component2_pos compactSamplesD5Chunk020_component2_neg

theorem compactSamplesD5Chunk020_component3_pos : compactSamplesD5Chunk020.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk020_component3_neg : compactSamplesD5Chunk020.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk020_component3 : compactSamplesD5Chunk020.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk020_component3_pos compactSamplesD5Chunk020_component3_neg

theorem compactSamplesD5Chunk020_checked : compactSamplesD5Chunk020.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk020_component0 compactSamplesD5Chunk020_component1 compactSamplesD5Chunk020_component2 compactSamplesD5Chunk020_component3

end Goldbach.DS6.Finite
