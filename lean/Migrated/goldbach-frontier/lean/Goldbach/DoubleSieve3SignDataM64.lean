import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_82_83 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 81 82 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_83_84 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 81 83 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_84_85 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 81 84 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_85_87 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 81 85 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_87_89 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 81 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_89_92 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 81 89 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_92_97 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 81 92 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_97_132 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 81 97 132 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_132_524 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 81 132 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_82_82_83 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 82 82 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_82_83_84 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 82 83 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_82_84_85 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 82 84 85 = true := by
  decide +kernel

end Goldbach.DS3Sign
