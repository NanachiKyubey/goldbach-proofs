import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 89 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 89 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_106_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 89 106 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_110_129 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 89 110 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 89 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_90_0_103 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 90 90 0 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_90_103_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 90 90 103 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_91_0_107 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 90 91 0 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_91_107_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 90 91 107 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_92_0_110 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 90 92 0 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_92_110_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 90 92 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_93_0_113 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 90 93 0 113 = true := by
  decide +kernel

end Goldbach.DS4Sign
