import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_82_83 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 79 82 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_83_84 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 79 83 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_84_85 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 79 84 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_85_86 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 79 85 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_86_88 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 79 86 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_88_90 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 79 88 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_90_93 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 79 90 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_93_98 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 79 93 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_98_524 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 79 98 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_80_80_89 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 80 80 80 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_80_89_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 80 80 89 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_80_81_81_102 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 80 81 81 102 = true := by
  decide +kernel

end Goldbach.DS3Sign
