import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_108_108_141 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 108 108 141 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_108_141_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 108 141 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_109_110 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 110 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_111_112 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 111 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_112_113 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 112 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_113_114 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 113 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_114_115 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 114 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_115_116 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 115 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_116_117 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 116 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_117_119 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 117 119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_119_121 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 83 119 121 = true := by
  decide +kernel

end Goldbach.DS4Sign
