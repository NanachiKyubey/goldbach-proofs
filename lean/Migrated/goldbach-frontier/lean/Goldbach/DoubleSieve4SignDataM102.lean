import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_129_160 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 85 129 160 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_160_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 85 160 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_86_0_88 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 86 0 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_86_88_91 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 86 88 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_86_91_102 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 86 91 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_86_102_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 86 102 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_87_0_89 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 87 0 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_87_89_95 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 87 89 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_87_95_113 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 87 95 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_87_113_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 87 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_88_0_92 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 88 0 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_86_88_92_106 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 86 88 92 106 = true := by
  decide +kernel

end Goldbach.DS4Sign
