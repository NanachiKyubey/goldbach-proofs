import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 88 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 88 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 88 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 88 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_106_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 88 106 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_110_129 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 88 110 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 88 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_89_0_99 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 89 89 0 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_89_99_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 89 89 99 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_90_0_103 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 89 90 0 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_90_103_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 89 90 103 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_91_0_107 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 89 91 0 107 = true := by
  decide +kernel

end Goldbach.DS4Sign
