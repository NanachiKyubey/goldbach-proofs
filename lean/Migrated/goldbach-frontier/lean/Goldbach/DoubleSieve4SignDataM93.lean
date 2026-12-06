import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_92_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 92 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_92_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 92 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_92_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 92 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_92_107_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 92 107 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_92_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 92 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_93_0_114 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 93 93 0 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_93_114_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 93 93 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_94_0_119 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 93 94 0 119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_94_119_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 93 94 119 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 97 98 = true := by
  decide +kernel

end Goldbach.DS4Sign
