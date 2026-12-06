import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_86_105_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 86 105 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_86_107_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 86 107 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_86_111_129 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 86 111 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_86_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 86 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_87_0_89 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 87 87 0 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_87_89_94 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 87 87 89 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_87_94_110 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 87 87 94 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_87_110_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 87 87 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_88_0_92 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 87 88 0 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_88_92_105 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 87 88 92 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_88_105_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 87 88 105 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_87_89_0_96 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 87 89 0 96 = true := by
  decide +kernel

end Goldbach.DS4Sign
