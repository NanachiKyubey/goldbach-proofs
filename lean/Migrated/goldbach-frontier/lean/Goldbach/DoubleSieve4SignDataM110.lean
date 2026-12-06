import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_88_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 88 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_88_106_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 88 106 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_88_110_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 88 110 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_88_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 88 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_89_0_99 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 89 89 0 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_89_99_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 89 89 99 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_90_0_103 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 89 90 0 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_90_103_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 89 90 103 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_91_0_106 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 89 91 0 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_91_106_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 89 91 106 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_92_0_109 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 89 92 0 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_89_92_109_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 89 92 109 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
