import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_76_77 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 76 77 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_77_78 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 77 78 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_78_80 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 78 80 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_80_82 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 80 82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_82_85 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 82 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_85_95 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 85 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_71_95_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 71 95 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_72_72_0_103 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 70 72 72 0 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_72_72_103_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 70 72 72 103 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_72_73_74 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 72 73 74 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_72_74_75 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 72 74 75 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_70_72_75_76 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 70 72 75 76 = true := by
  decide +kernel

end Goldbach.DS3Sign
