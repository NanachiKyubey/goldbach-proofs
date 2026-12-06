import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_99_99_101 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_99_101_103 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 99 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_99_103_107 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 99 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_99_107_127 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 99 107 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_99_127_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 99 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_100_100_102 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 100 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_100_102_105 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 100 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_100_105_116 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 100 105 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_100_116_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 100 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_101_101_104 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 101 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_101_104_112 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 101 104 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_101_112_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 88 101 112 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
