import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_80_80_85 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 74 80 80 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_80_85_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 74 80 85 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_81_81_88 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 74 81 81 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_81_88_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 74 81 88 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_82_82_100 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 74 82 82 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_82_100_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 74 82 100 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_83_84 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 83 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_84_85 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 84 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_85_86 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 85 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_86_87 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 86 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_87_89 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_89_91 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 89 91 = true := by
  decide +kernel

end Goldbach.DS3Sign
