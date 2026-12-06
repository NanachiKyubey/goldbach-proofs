import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_81_102_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 80 81 102 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_82_83 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 80 82 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_83_84 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 80 83 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_84_85 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 80 84 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_85_87 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 80 85 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_87_89 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 80 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_89_92 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 80 89 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_92_96 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 80 92 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_96_110 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 80 96 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_110_524 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 80 110 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_81_81_106 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 81 81 81 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_81_81_106_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 81 81 106 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
