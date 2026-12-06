import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_86_87 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 70 86 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_87_88 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 70 87 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_88_90 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 70 88 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_90_92 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 70 90 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_92_95 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 70 92 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_95_100 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 70 95 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_100_136 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 70 100 136 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_136_524 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 70 136 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_71_71_71_0_87 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 71 71 71 0 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_71_71_71_87_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 71 71 71 87 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_71_71_72_0_103 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 71 71 72 0 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_71_71_72_103_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 71 71 72 103 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
