import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_75_80_83 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 75 80 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_75_83_90 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 75 83 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_75_90_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 75 90 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_76_76_78 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 76 76 78 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_76_78_80 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 76 78 80 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_76_80_83 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 76 80 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_76_83_92 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 76 83 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_76_92_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 76 92 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_77_77_79 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 77 77 79 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_77_79_82 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 77 79 82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_77_82_88 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 77 82 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_77_88_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 77 88 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
