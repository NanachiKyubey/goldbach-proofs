import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_123_128 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 88 123 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_128_157 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 88 128 157 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_157_641 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 88 157 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_89_0_101 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 89 89 89 0 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_89_101_641 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 89 89 89 101 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_90_0_104 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 89 89 90 0 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_90_104_641 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 89 89 90 104 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_91_0_108 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 89 89 91 0 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_91_108_641 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 89 89 91 108 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_92_0_110 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 89 89 92 0 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_92_110_641 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 89 89 92 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_93_0_114 : ds4Chunk3 tabP1 tabP2 tabP3 tabP4 true 89 89 93 0 114 = true := by
  decide +kernel

end Goldbach.DS4Sign
