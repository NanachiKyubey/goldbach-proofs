import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_82_85_87 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 82 85 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_82_87_89 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 82 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_82_89_92 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 82 89 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_82_92_97 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 82 92 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_82_97_142 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 82 97 142 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_82_142_524 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 82 142 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_84 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 83 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_84_85 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 84 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_87 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 85 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_89 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_89_92 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 89 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_92_97 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 92 97 = true := by
  decide +kernel

end Goldbach.DS3Sign
