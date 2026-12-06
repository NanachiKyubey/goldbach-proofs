import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_102_102_108 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 102 102 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_102_108_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 102 108 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_103_103_115 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 103 103 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_103_115_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 103 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_104_104_122 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 104 104 122 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_104_122_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 104 122 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_105_105_130 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 105 105 130 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_105_130_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 105 130 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_106_106_144 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 106 106 144 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_106_144_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 93 106 144 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_107_108 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 93 107 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_108_109 : ds4Chunk1 tabP1 tabP2 tabP3 tabP4 true 93 108 109 = true := by
  decide +kernel

end Goldbach.DS4Sign
