import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_96_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 96 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_96_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 96 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_96_106_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 96 106 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_96_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 96 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_97_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 97 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_97_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 97 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_97_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 97 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_97_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 97 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_97_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 97 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_97_104_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 97 104 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_97_108_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 97 108 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_97_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 97 126 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
