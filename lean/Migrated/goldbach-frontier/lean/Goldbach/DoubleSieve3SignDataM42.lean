import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_78_78_80 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 78 78 80 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_78_80_84 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 78 80 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_78_84_107 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 78 84 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_78_107_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 78 107 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_79_79_82 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 79 79 82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_79_82_89 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 79 82 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_79_89_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 79 89 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_80_80_84 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 80 80 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_80_84_118 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 80 84 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_80_118_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 80 118 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_81_81_87 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 81 81 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_81_87_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 81 87 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
