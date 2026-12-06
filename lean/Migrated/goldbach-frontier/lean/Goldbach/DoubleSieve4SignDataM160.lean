import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_102_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 102 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_102_106_125 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 102 106 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_102_125_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 102 125 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_103_103_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 103 103 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_103_109_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 103 109 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_104_104_116 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 104 104 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_104_116_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 104 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_105_105_123 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 105 105 123 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_105_123_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 105 123 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_106_106_131 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 106 106 131 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_106_131_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 106 131 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_107_107_142 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 107 107 142 = true := by
  decide +kernel

end Goldbach.DS4Sign
