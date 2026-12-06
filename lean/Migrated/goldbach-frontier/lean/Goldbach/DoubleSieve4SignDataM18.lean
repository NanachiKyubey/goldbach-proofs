import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_86_109_116 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 86 109 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_86_116_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 86 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_87_0_89 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 87 0 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_87_89_93 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 87 89 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_87_93_107 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 87 93 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_87_107_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 87 107 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_88_0_91 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 88 0 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_88_91_102 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 88 91 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_88_102_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 88 102 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_89_0_95 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 89 0 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_89_95_113 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 89 95 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_89_113_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 87 89 113 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
