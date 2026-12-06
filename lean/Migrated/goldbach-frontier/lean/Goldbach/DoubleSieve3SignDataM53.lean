import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_76_80_84 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 76 80 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_76_84_111 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 76 84 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_76_111_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 76 111 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_77_77_79 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 77 77 79 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_77_79_82 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 77 79 82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_77_82_91 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 77 82 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_77_91_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 77 91 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_78_78_81 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 78 78 81 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_78_81_87 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 78 81 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_78_87_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 78 87 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_79_79_83 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 79 79 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_75_79_83_107 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 75 79 83 107 = true := by
  decide +kernel

end Goldbach.DS3Sign
