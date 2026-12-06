import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_101_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 101 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_101_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 101 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_101_107_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 101 107 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_101_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 101 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_102_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 102 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_102_105_116 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 102 105 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_102_116_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 102 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_103_103_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 103 103 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_103_108_137 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 103 108 137 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_103_137_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 103 137 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_104_104_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 104 104 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_104_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 104 113 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
