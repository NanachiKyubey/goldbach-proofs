import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_105_105_120 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 86 105 105 120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_105_120_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 86 105 120 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_106_106_128 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 86 106 106 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_106_128_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 86 106 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_107_107_137 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 86 107 107 137 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_107_137_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 86 107 137 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_108_109 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 108 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_109_110 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_110_111 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 110 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_111_112 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 111 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_112_113 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 112 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_113_114 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 113 114 = true := by
  decide +kernel

end Goldbach.DS4Sign
