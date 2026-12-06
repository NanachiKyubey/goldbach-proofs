import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_102_107_137 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 102 107 137 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_102_137_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 102 137 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_103_103_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 103 103 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_103_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 103 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_104_104_119 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 104 104 119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_104_119_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 104 119 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_105_105_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 105 105 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_105_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 105 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_106_106_137 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 106 106 137 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_106_137_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 106 137 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_107_108 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 91 107 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_108_109 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 91 108 109 = true := by
  decide +kernel

end Goldbach.DS4Sign
