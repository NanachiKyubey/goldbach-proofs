import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_70_78_80 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 70 78 80 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_70_80_82 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 70 80 82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_70_82_85 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 70 82 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_70_85_92 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 70 85 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_70_92_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 70 92 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_71_71_0_82 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 71 71 0 82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_71_71_82_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 71 71 82 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_71_72_0_91 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 71 72 0 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_71_72_91_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 71 72 91 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_71_73_74 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 71 73 74 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_71_74_75 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 71 74 75 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_71_75_76 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 71 75 76 = true := by
  decide +kernel

end Goldbach.DS3Sign
