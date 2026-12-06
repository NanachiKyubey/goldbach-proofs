import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_82_82_95 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 82 82 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_82_95_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 82 95 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_83_83_111 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 83 83 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_83_111_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 72 83 111 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_84_85 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 72 84 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_85_86 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 72 85 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_86_87 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 72 86 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_87_89 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 72 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_89_91 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 72 89 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_91_94 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 72 91 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_94_98 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 72 94 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_72_98_111 : ds3Chunk1 tabM1 tabM2 tabM3 tabM4 false 72 98 111 = true := by
  decide +kernel

end Goldbach.DS3Sign
