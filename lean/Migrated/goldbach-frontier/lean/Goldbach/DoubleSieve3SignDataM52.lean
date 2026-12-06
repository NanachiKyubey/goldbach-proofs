import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_91_94 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 91 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_94_99 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 94 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_99_137 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 99 137 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_74_137_524 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 74 137 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_75_75_76 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 75 75 76 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_75_76_78 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 75 76 78 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_75_78_80 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 75 78 80 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_75_80_84 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 75 80 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_75_84_107 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 75 84 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_75_107_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 75 107 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_76_76_78 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 76 76 78 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_76_78_80 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 76 78 80 = true := by
  decide +kernel

end Goldbach.DS3Sign
