import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk021 : List (CompactSampleData 5) := [
  ⟨⟨![3786, 3934, 4342, 4676, 12062], 8⟩, ⟨⟨3440000000, 3420000000⟩, ⟨3544444440, 3557777766⟩, ⟨3360000000, 3340000000⟩, ⟨3360000000, 3313404778⟩⟩⟩,
  ⟨⟨![2357, 2468, 2542, 2904, 7729], 5⟩, ⟨⟨3420000000, 3420000000⟩, ⟨3535555552, 3557777766⟩, ⟨3360000000, 3340000000⟩, ⟨3360000000, 3309476206⟩⟩⟩,
  ⟨⟨![3791, 4124, 4254, 4773, 11858], 8⟩, ⟨⟨3460000000, 3420000000⟩, ⟨3553333328, 3557777766⟩, ⟨3360000000, 3340000000⟩, ⟨3360000000, 3317333350⟩⟩⟩]

theorem compactSamplesD5Chunk021_component0_pos : compactSamplesD5Chunk021.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk021_component0_neg : compactSamplesD5Chunk021.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk021_component0 : compactSamplesD5Chunk021.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk021_component0_pos compactSamplesD5Chunk021_component0_neg

theorem compactSamplesD5Chunk021_component1_pos : compactSamplesD5Chunk021.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk021_component1_neg : compactSamplesD5Chunk021.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk021_component1 : compactSamplesD5Chunk021.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk021_component1_pos compactSamplesD5Chunk021_component1_neg

theorem compactSamplesD5Chunk021_component2_pos : compactSamplesD5Chunk021.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk021_component2_neg : compactSamplesD5Chunk021.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk021_component2 : compactSamplesD5Chunk021.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk021_component2_pos compactSamplesD5Chunk021_component2_neg

theorem compactSamplesD5Chunk021_component3_pos : compactSamplesD5Chunk021.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk021_component3_neg : compactSamplesD5Chunk021.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk021_component3 : compactSamplesD5Chunk021.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk021_component3_pos compactSamplesD5Chunk021_component3_neg

theorem compactSamplesD5Chunk021_checked : compactSamplesD5Chunk021.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk021_component0 compactSamplesD5Chunk021_component1 compactSamplesD5Chunk021_component2 compactSamplesD5Chunk021_component3

def compactSamplesD5Chunk022 : List (CompactSampleData 5) := [
  ⟨⟨![3359, 3396, 3470, 4036, 10939], 7⟩, ⟨⟨3380000000, 3420000000⟩, ⟨3526666664, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3360000000, 3305547634⟩⟩⟩,
  ⟨⟨![2371, 2422, 2524, 3251, 7432], 5⟩, ⟨⟨3440000000, 3420000000⟩, ⟨3553333328, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3360000000, 3317333350⟩⟩⟩,
  ⟨⟨![3322, 3359, 3433, 4036, 11050], 7⟩, ⟨⟨3420000000, 3420000000⟩, ⟨3557777776, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3360000000, 3305547634⟩⟩⟩]

theorem compactSamplesD5Chunk022_component0_pos : compactSamplesD5Chunk022.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk022_component0_neg : compactSamplesD5Chunk022.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk022_component0 : compactSamplesD5Chunk022.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk022_component0_pos compactSamplesD5Chunk022_component0_neg

theorem compactSamplesD5Chunk022_component1_pos : compactSamplesD5Chunk022.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk022_component1_neg : compactSamplesD5Chunk022.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk022_component1 : compactSamplesD5Chunk022.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk022_component1_pos compactSamplesD5Chunk022_component1_neg

theorem compactSamplesD5Chunk022_component2_pos : compactSamplesD5Chunk022.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk022_component2_neg : compactSamplesD5Chunk022.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk022_component2 : compactSamplesD5Chunk022.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk022_component2_pos compactSamplesD5Chunk022_component2_neg

theorem compactSamplesD5Chunk022_component3_pos : compactSamplesD5Chunk022.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk022_component3_neg : compactSamplesD5Chunk022.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk022_component3 : compactSamplesD5Chunk022.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk022_component3_pos compactSamplesD5Chunk022_component3_neg

theorem compactSamplesD5Chunk022_checked : compactSamplesD5Chunk022.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk022_component0 compactSamplesD5Chunk022_component1 compactSamplesD5Chunk022_component2 compactSamplesD5Chunk022_component3

def compactSamplesD5Chunk023 : List (CompactSampleData 5) := [
  ⟨⟨![7295, 7429, 7608, 13879, 14189], 14⟩, ⟨⟨3420000000, 3300000000⟩, ⟨3564444444, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3307484152⟩⟩⟩,
  ⟨⟨![4572, 4660, 4704, 9144, 9320], 9⟩, ⟨⟨3380000000, 3300000000⟩, ⟨3560000000, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3309333358⟩⟩⟩,
  ⟨⟨![6641, 6849, 7186, 12777, 13347], 13⟩, ⟨⟨3410000000, 3330000000⟩, ⟨3560000000, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3318595262⟩⟩⟩]

theorem compactSamplesD5Chunk023_component0_pos : compactSamplesD5Chunk023.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk023_component0_neg : compactSamplesD5Chunk023.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk023_component0 : compactSamplesD5Chunk023.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk023_component0_pos compactSamplesD5Chunk023_component0_neg

theorem compactSamplesD5Chunk023_component1_pos : compactSamplesD5Chunk023.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk023_component1_neg : compactSamplesD5Chunk023.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk023_component1 : compactSamplesD5Chunk023.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk023_component1_pos compactSamplesD5Chunk023_component1_neg

theorem compactSamplesD5Chunk023_component2_pos : compactSamplesD5Chunk023.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk023_component2_neg : compactSamplesD5Chunk023.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk023_component2 : compactSamplesD5Chunk023.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk023_component2_pos compactSamplesD5Chunk023_component2_neg

theorem compactSamplesD5Chunk023_component3_pos : compactSamplesD5Chunk023.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk023_component3_neg : compactSamplesD5Chunk023.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk023_component3 : compactSamplesD5Chunk023.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk023_component3_pos compactSamplesD5Chunk023_component3_neg

theorem compactSamplesD5Chunk023_checked : compactSamplesD5Chunk023.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk023_component0 compactSamplesD5Chunk023_component1 compactSamplesD5Chunk023_component2 compactSamplesD5Chunk023_component3

def compactSamplesD5Chunk024 : List (CompactSampleData 5) := [
  ⟨⟨![4934, 5096, 5400, 10067, 10503], 10⟩, ⟨⟨3370000000, 3330000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3320444468⟩⟩⟩,
  ⟨⟨![3909, 4191, 4500, 8072, 8128], 8⟩, ⟨⟨3400000000, 3360000000⟩, ⟨3555555556, 3542222214⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3329706372⟩⟩⟩,
  ⟨⟨![4294, 4530, 4964, 9227, 9385], 9⟩, ⟨⟨3360000000, 3360000000⟩, ⟨3551111112, 3542222214⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3331555578⟩⟩⟩]

theorem compactSamplesD5Chunk024_component0_pos : compactSamplesD5Chunk024.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk024_component0_neg : compactSamplesD5Chunk024.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk024_component0 : compactSamplesD5Chunk024.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk024_component0_pos compactSamplesD5Chunk024_component0_neg

theorem compactSamplesD5Chunk024_component1_pos : compactSamplesD5Chunk024.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk024_component1_neg : compactSamplesD5Chunk024.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk024_component1 : compactSamplesD5Chunk024.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk024_component1_pos compactSamplesD5Chunk024_component1_neg

theorem compactSamplesD5Chunk024_component2_pos : compactSamplesD5Chunk024.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk024_component2_neg : compactSamplesD5Chunk024.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk024_component2 : compactSamplesD5Chunk024.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk024_component2_pos compactSamplesD5Chunk024_component2_neg

theorem compactSamplesD5Chunk024_component3_pos : compactSamplesD5Chunk024.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk024_component3_neg : compactSamplesD5Chunk024.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk024_component3 : compactSamplesD5Chunk024.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk024_component3_pos compactSamplesD5Chunk024_component3_neg

theorem compactSamplesD5Chunk024_checked : compactSamplesD5Chunk024.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk024_component0 compactSamplesD5Chunk024_component1 compactSamplesD5Chunk024_component2 compactSamplesD5Chunk024_component3

end Goldbach.DS6.Finite
