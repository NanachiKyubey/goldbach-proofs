import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_116_118 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 116 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_118_120 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 118 120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_120_123 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 120 123 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_123_127 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 123 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_127_146 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 127 146 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_146_641 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 146 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_88_88_0_95 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 88 88 88 0 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_88_88_95_115 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 88 88 88 95 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_88_88_115_641 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 88 88 88 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_88_89_0_99 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 88 88 89 0 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_88_89_99_641 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 88 88 89 99 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_88_90_0_103 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 88 88 90 0 103 = true := by
  decide +kernel

end Goldbach.DS4Sign
