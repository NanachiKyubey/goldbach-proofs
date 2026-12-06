import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_78_86_88 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 78 86 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_78_88_90 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 78 88 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_78_90_93 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 78 90 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_78_93_98 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 78 93 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_78_98_139 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 78 98 139 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_78_139_524 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 78 139 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_79_79_84 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 79 79 79 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_79_84_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 79 79 84 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_80_80_88 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 79 80 80 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_80_88_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 79 80 88 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_81_81_99 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 79 81 81 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_79_81_99_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 79 81 99 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
