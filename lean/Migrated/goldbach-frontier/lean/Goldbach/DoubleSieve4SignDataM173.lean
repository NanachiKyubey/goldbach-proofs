import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_98_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 98 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_98_107_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 98 107 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_98_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 98 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_99_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_99_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 99 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_99_104_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 99 104 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_99_111_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 99 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_100_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 100 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_100_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 100 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_100_106_124 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 100 106 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_100_124_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 100 124 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_101_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 101 101 104 = true := by
  decide +kernel

end Goldbach.DS4Sign
