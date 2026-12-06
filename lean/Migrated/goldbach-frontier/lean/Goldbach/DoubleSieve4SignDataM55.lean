import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_107_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 87 107 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_111_130 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 87 111 130 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_130_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 87 130 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_88_0_92 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 88 88 0 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_88_92_106 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 88 88 92 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_88_106_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 88 88 106 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_89_0_96 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 88 89 0 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_89_96_116 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 88 89 96 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_89_116_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 88 89 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_90_0_101 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 88 90 0 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_90_101_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 88 90 101 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_88_91_0_105 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 88 91 0 105 = true := by
  decide +kernel

end Goldbach.DS4Sign
