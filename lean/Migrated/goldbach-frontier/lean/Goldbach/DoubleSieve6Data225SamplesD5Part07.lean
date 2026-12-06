import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk025 : List (CompactSampleData 5) := [
  ⟨⟨![5015, 5339, 5488, 9655, 10503], 10⟩, ⟨⟨3400000000, 3360000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3329706372⟩⟩⟩,
  ⟨⟨![4853, 5177, 5400, 9905, 10665], 10⟩, ⟨⟨3360000000, 3360000000⟩, ⟨3551111112, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3331555578⟩⟩⟩,
  ⟨⟨![4676, 4968, 5052, 8748, 8956], 9⟩, ⟨⟨3410000000, 3300000000⟩, ⟨3564444444, 3542222214⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3307484152⟩⟩⟩]

theorem compactSamplesD5Chunk025_component0_pos : compactSamplesD5Chunk025.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk025_component0_neg : compactSamplesD5Chunk025.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk025_component0 : compactSamplesD5Chunk025.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk025_component0_pos compactSamplesD5Chunk025_component0_neg

theorem compactSamplesD5Chunk025_component1_pos : compactSamplesD5Chunk025.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk025_component1_neg : compactSamplesD5Chunk025.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk025_component1 : compactSamplesD5Chunk025.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk025_component1_pos compactSamplesD5Chunk025_component1_neg

theorem compactSamplesD5Chunk025_component2_pos : compactSamplesD5Chunk025.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk025_component2_neg : compactSamplesD5Chunk025.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk025_component2 : compactSamplesD5Chunk025.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk025_component2_pos compactSamplesD5Chunk025_component2_neg

theorem compactSamplesD5Chunk025_component3_pos : compactSamplesD5Chunk025.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk025_component3_neg : compactSamplesD5Chunk025.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk025_component3 : compactSamplesD5Chunk025.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk025_component3_pos compactSamplesD5Chunk025_component3_neg

theorem compactSamplesD5Chunk025_checked : compactSamplesD5Chunk025.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk025_component0 compactSamplesD5Chunk025_component1 compactSamplesD5Chunk025_component2 compactSamplesD5Chunk025_component3

def compactSamplesD5Chunk026 : List (CompactSampleData 5) := [
  ⟨⟨![4050, 4388, 4500, 7762, 8100], 8⟩, ⟨⟨3400000000, 3330000000⟩, ⟨3560000000, 3542222214⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3318595262⟩⟩⟩,
  ⟨⟨![2348, 2732, 2816, 5038, 5066], 5⟩, ⟨⟨3390000000, 3360000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3329706372⟩⟩⟩,
  ⟨⟨![4412, 4968, 5052, 8588, 9380], 9⟩, ⟨⟨3390000000, 3360000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3329706372⟩⟩⟩]

theorem compactSamplesD5Chunk026_component0_pos : compactSamplesD5Chunk026.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk026_component0_neg : compactSamplesD5Chunk026.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk026_component0 : compactSamplesD5Chunk026.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk026_component0_pos compactSamplesD5Chunk026_component0_neg

theorem compactSamplesD5Chunk026_component1_pos : compactSamplesD5Chunk026.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk026_component1_neg : compactSamplesD5Chunk026.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk026_component1 : compactSamplesD5Chunk026.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk026_component1_pos compactSamplesD5Chunk026_component1_neg

theorem compactSamplesD5Chunk026_component2_pos : compactSamplesD5Chunk026.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk026_component2_neg : compactSamplesD5Chunk026.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk026_component2 : compactSamplesD5Chunk026.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk026_component2_pos compactSamplesD5Chunk026_component2_neg

theorem compactSamplesD5Chunk026_component3_pos : compactSamplesD5Chunk026.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk026_component3_neg : compactSamplesD5Chunk026.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk026_component3 : compactSamplesD5Chunk026.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk026_component3_pos compactSamplesD5Chunk026_component3_neg

theorem compactSamplesD5Chunk026_checked : compactSamplesD5Chunk026.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk026_component0 compactSamplesD5Chunk026_component1 compactSamplesD5Chunk026_component2 compactSamplesD5Chunk026_component3

def compactSamplesD5Chunk027 : List (CompactSampleData 5) := [
  ⟨⟨![6156, 6318, 6504, 11349, 12873], 12⟩, ⟨⟨3390000000, 3390000000⟩, ⟨3551111112, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3340817482⟩⟩⟩,
  ⟨⟨![5994, 6156, 6416, 11599, 13035], 12⟩, ⟨⟨3350000000, 3390000000⟩, ⟨3546666668, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3342666688⟩⟩⟩,
  ⟨⟨![4360, 4416, 4500, 7621, 7903], 8⟩, ⟨⟨3400000000, 3300000000⟩, ⟨3564444444, 3542222214⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3307484152⟩⟩⟩]

theorem compactSamplesD5Chunk027_component0_pos : compactSamplesD5Chunk027.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk027_component0_neg : compactSamplesD5Chunk027.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk027_component0 : compactSamplesD5Chunk027.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk027_component0_pos compactSamplesD5Chunk027_component0_neg

theorem compactSamplesD5Chunk027_component1_pos : compactSamplesD5Chunk027.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk027_component1_neg : compactSamplesD5Chunk027.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk027_component1 : compactSamplesD5Chunk027.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk027_component1_pos compactSamplesD5Chunk027_component1_neg

theorem compactSamplesD5Chunk027_component2_pos : compactSamplesD5Chunk027.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk027_component2_neg : compactSamplesD5Chunk027.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk027_component2 : compactSamplesD5Chunk027.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk027_component2_pos compactSamplesD5Chunk027_component2_neg

theorem compactSamplesD5Chunk027_component3_pos : compactSamplesD5Chunk027.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk027_component3_neg : compactSamplesD5Chunk027.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk027_component3 : compactSamplesD5Chunk027.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk027_component3_pos compactSamplesD5Chunk027_component3_neg

theorem compactSamplesD5Chunk027_checked : compactSamplesD5Chunk027.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk027_component0 compactSamplesD5Chunk027_component1 compactSamplesD5Chunk027_component2 compactSamplesD5Chunk027_component3

def compactSamplesD5Chunk028 : List (CompactSampleData 5) := [
  ⟨⟨![2718, 2746, 2816, 4668, 5052], 5⟩, ⟨⟨3390000000, 3330000000⟩, ⟨3560000000, 3542222214⟩, ⟨3360000000, 3350000000⟩, ⟨3364444444, 3318595262⟩⟩⟩,
  ⟨⟨![4416, 4472, 4500, 7565, 7847], 8⟩, ⟨⟨3390000000, 3300000000⟩, ⟨3564444444, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3307484152⟩⟩⟩,
  ⟨⟨![4853, 5015, 5312, 9530, 11290], 10⟩, ⟨⟨3320000000, 3360000000⟩, ⟨3533333330, 3537777768⟩, ⟨3360000000, 3360000000⟩, ⟨3366666666, 3349333354⟩⟩⟩]

theorem compactSamplesD5Chunk028_component0_pos : compactSamplesD5Chunk028.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk028_component0_neg : compactSamplesD5Chunk028.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk028_component0 : compactSamplesD5Chunk028.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk028_component0_pos compactSamplesD5Chunk028_component0_neg

theorem compactSamplesD5Chunk028_component1_pos : compactSamplesD5Chunk028.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk028_component1_neg : compactSamplesD5Chunk028.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk028_component1 : compactSamplesD5Chunk028.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk028_component1_pos compactSamplesD5Chunk028_component1_neg

theorem compactSamplesD5Chunk028_component2_pos : compactSamplesD5Chunk028.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk028_component2_neg : compactSamplesD5Chunk028.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk028_component2 : compactSamplesD5Chunk028.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk028_component2_pos compactSamplesD5Chunk028_component2_neg

theorem compactSamplesD5Chunk028_component3_pos : compactSamplesD5Chunk028.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk028_component3_neg : compactSamplesD5Chunk028.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk028_component3 : compactSamplesD5Chunk028.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk028_component3_pos compactSamplesD5Chunk028_component3_neg

theorem compactSamplesD5Chunk028_checked : compactSamplesD5Chunk028.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk028_component0 compactSamplesD5Chunk028_component1 compactSamplesD5Chunk028_component2 compactSamplesD5Chunk028_component3

end Goldbach.DS6.Finite
