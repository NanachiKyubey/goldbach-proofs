import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_83_121_124 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 83 121 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_83_124_128 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 83 124 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_83_128_146 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 83 128 146 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_83_146_641 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 83 146 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_84_84_84_0_85 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 84 84 84 0 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_84_84_84_85_86 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 84 84 84 85 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_84_84_84_86_87 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 84 84 84 86 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_84_84_84_87_88 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 84 84 84 87 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_84_84_84_88_90 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 84 84 84 88 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_84_84_84_90_94 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 84 84 84 90 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_84_84_84_94_108 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 84 84 84 94 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_84_84_84_108_641 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 84 84 84 108 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
