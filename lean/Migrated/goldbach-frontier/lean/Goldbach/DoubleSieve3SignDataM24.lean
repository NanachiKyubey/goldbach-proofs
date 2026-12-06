import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_70_78_80 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 70 78 80 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_70_80_82 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 70 80 82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_70_82_85 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 70 82 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_70_85_94 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 70 85 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_70_94_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 70 94 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_71_0_85 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 70 71 71 0 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_71_85_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 70 71 71 85 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_72_0_96 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 70 71 72 0 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_72_96_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 70 71 72 96 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_73_74 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 73 74 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_74_75 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 74 75 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_75_76 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 75 76 = true := by
  decide +kernel

end Goldbach.DS3Sign
