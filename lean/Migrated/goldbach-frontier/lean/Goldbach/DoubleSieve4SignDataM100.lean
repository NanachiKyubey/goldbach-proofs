import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_103_107_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 103 107 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_103_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 103 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_104_104_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 104 104 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_104_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 104 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_105_105_119 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 105 105 119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_105_119_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 105 119 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_106_106_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 106 106 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_106_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 106 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_107_107_135 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 107 107 135 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_107_135_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 107 135 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_108_108_198 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 108 108 198 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_108_198_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 108 198 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
