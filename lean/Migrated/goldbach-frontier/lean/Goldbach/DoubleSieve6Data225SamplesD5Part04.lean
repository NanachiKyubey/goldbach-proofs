import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk013 : List (CompactSampleData 5) := [
  ⟨⟨![4398, 4968, 5052, 5316, 12666], 9⟩, ⟨⟨3490000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3320000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![8174, 8498, 8740, 13326, 18862], 16⟩, ⟨⟨3360000000, 3360000000⟩, ⟨3551111106, 3555555544⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3349333348⟩⟩⟩,
  ⟨⟨![7850, 8174, 8564, 13812, 19200], 16⟩, ⟨⟨3320000000, 3360000000⟩, ⟨3546666662, 3555555544⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3349333348⟩⟩⟩]

theorem compactSamplesD5Chunk013_component0_pos : compactSamplesD5Chunk013.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk013_component0_neg : compactSamplesD5Chunk013.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk013_component0 : compactSamplesD5Chunk013.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk013_component0_pos compactSamplesD5Chunk013_component0_neg

theorem compactSamplesD5Chunk013_component1_pos : compactSamplesD5Chunk013.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk013_component1_neg : compactSamplesD5Chunk013.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk013_component1 : compactSamplesD5Chunk013.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk013_component1_pos compactSamplesD5Chunk013_component1_neg

theorem compactSamplesD5Chunk013_component2_pos : compactSamplesD5Chunk013.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk013_component2_neg : compactSamplesD5Chunk013.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk013_component2 : compactSamplesD5Chunk013.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk013_component2_pos compactSamplesD5Chunk013_component2_neg

theorem compactSamplesD5Chunk013_component3_pos : compactSamplesD5Chunk013.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk013_component3_neg : compactSamplesD5Chunk013.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk013_component3 : compactSamplesD5Chunk013.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk013_component3_pos compactSamplesD5Chunk013_component3_neg

theorem compactSamplesD5Chunk013_checked : compactSamplesD5Chunk013.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk013_component0 compactSamplesD5Chunk013_component1 compactSamplesD5Chunk013_component2 compactSamplesD5Chunk013_component3

def compactSamplesD5Chunk014 : List (CompactSampleData 5) := [
  ⟨⟨![5590, 5826, 6068, 8263, 13853], 11⟩, ⟨⟨3400000000, 3380000000⟩, ⟨3557777774, 3557777766⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3343111128⟩⟩⟩,
  ⟨⟨![5354, 5590, 5980, 8661, 14015], 11⟩, ⟨⟨3360000000, 3380000000⟩, ⟨3553333330, 3557777766⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3343111128⟩⟩⟩,
  ⟨⟨![5015, 5339, 5488, 7335, 12823], 10⟩, ⟨⟨3440000000, 3400000000⟩, ⟨3564444442, 3559999988⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3336888908⟩⟩⟩]

theorem compactSamplesD5Chunk014_component0_pos : compactSamplesD5Chunk014.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk014_component0_neg : compactSamplesD5Chunk014.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk014_component0 : compactSamplesD5Chunk014.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk014_component0_pos compactSamplesD5Chunk014_component0_neg

theorem compactSamplesD5Chunk014_component1_pos : compactSamplesD5Chunk014.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk014_component1_neg : compactSamplesD5Chunk014.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk014_component1 : compactSamplesD5Chunk014.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk014_component1_pos compactSamplesD5Chunk014_component1_neg

theorem compactSamplesD5Chunk014_component2_pos : compactSamplesD5Chunk014.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk014_component2_neg : compactSamplesD5Chunk014.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk014_component2 : compactSamplesD5Chunk014.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk014_component2_pos compactSamplesD5Chunk014_component2_neg

theorem compactSamplesD5Chunk014_component3_pos : compactSamplesD5Chunk014.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk014_component3_neg : compactSamplesD5Chunk014.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk014_component3 : compactSamplesD5Chunk014.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk014_component3_pos compactSamplesD5Chunk014_component3_neg

theorem compactSamplesD5Chunk014_checked : compactSamplesD5Chunk014.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk014_component0 compactSamplesD5Chunk014_component1 compactSamplesD5Chunk014_component2 compactSamplesD5Chunk014_component3

def compactSamplesD5Chunk015 : List (CompactSampleData 5) := [
  ⟨⟨![4853, 5177, 5400, 7585, 12985], 10⟩, ⟨⟨3400000000, 3400000000⟩, ⟨3559999998, 3559999988⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3336888908⟩⟩⟩,
  ⟨⟨![6040, 6624, 6736, 9744, 14056], 12⟩, ⟨⟨3350000000, 3360000000⟩, ⟨3551111106, 3555555544⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3349333348⟩⟩⟩,
  ⟨⟨![4022, 4388, 4500, 5934, 9956], 8⟩, ⟨⟨3390000000, 3380000000⟩, ⟨3557777774, 3557777766⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3343111128⟩⟩⟩]

theorem compactSamplesD5Chunk015_component0_pos : compactSamplesD5Chunk015.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk015_component0_neg : compactSamplesD5Chunk015.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk015_component0 : compactSamplesD5Chunk015.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk015_component0_pos compactSamplesD5Chunk015_component0_neg

theorem compactSamplesD5Chunk015_component1_pos : compactSamplesD5Chunk015.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk015_component1_neg : compactSamplesD5Chunk015.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk015_component1 : compactSamplesD5Chunk015.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk015_component1_pos compactSamplesD5Chunk015_component1_neg

theorem compactSamplesD5Chunk015_component2_pos : compactSamplesD5Chunk015.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk015_component2_neg : compactSamplesD5Chunk015.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk015_component2 : compactSamplesD5Chunk015.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk015_component2_pos compactSamplesD5Chunk015_component2_neg

theorem compactSamplesD5Chunk015_component3_pos : compactSamplesD5Chunk015.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk015_component3_neg : compactSamplesD5Chunk015.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk015_component3 : compactSamplesD5Chunk015.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk015_component3_pos compactSamplesD5Chunk015_component3_neg

theorem compactSamplesD5Chunk015_checked : compactSamplesD5Chunk015.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk015_component0 compactSamplesD5Chunk015_component1 compactSamplesD5Chunk015_component2 compactSamplesD5Chunk015_component3

def compactSamplesD5Chunk016 : List (CompactSampleData 5) := [
  ⟨⟨![4950, 5534, 5618, 7140, 12758], 10⟩, ⟨⟨3430000000, 3400000000⟩, ⟨3564444442, 3559999988⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3336888908⟩⟩⟩,
  ⟨⟨![9250, 9588, 9830, 11672, 24460], 18⟩, ⟨⟨3480000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3330000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![8829, 9204, 9594, 12269, 24904], 18⟩, ⟨⟨3440000000, 3420000000⟩, ⟨3566666666, 3562222210⟩, ⟨3360000000, 3360000000⟩, ⟨3364444444, 3330666688⟩⟩⟩]

theorem compactSamplesD5Chunk016_component0_pos : compactSamplesD5Chunk016.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk016_component0_neg : compactSamplesD5Chunk016.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk016_component0 : compactSamplesD5Chunk016.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk016_component0_pos compactSamplesD5Chunk016_component0_neg

theorem compactSamplesD5Chunk016_component1_pos : compactSamplesD5Chunk016.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk016_component1_neg : compactSamplesD5Chunk016.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk016_component1 : compactSamplesD5Chunk016.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk016_component1_pos compactSamplesD5Chunk016_component1_neg

theorem compactSamplesD5Chunk016_component2_pos : compactSamplesD5Chunk016.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk016_component2_neg : compactSamplesD5Chunk016.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk016_component2 : compactSamplesD5Chunk016.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk016_component2_pos compactSamplesD5Chunk016_component2_neg

theorem compactSamplesD5Chunk016_component3_pos : compactSamplesD5Chunk016.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk016_component3_neg : compactSamplesD5Chunk016.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk016_component3 : compactSamplesD5Chunk016.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk016_component3_pos compactSamplesD5Chunk016_component3_neg

theorem compactSamplesD5Chunk016_checked : compactSamplesD5Chunk016.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk016_component0 compactSamplesD5Chunk016_component1 compactSamplesD5Chunk016_component2 compactSamplesD5Chunk016_component3

end Goldbach.DS6.Finite
