import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_92_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 92 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_92_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 92 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_92_106_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 92 106 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_92_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 92 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_93_93_0_116 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 93 93 0 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_93_93_116_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 93 93 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_93_94_0_181 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 93 94 0 181 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_93_94_181_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 93 94 181 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_93_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 93 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_93_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 93 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_93_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 93 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_93_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 93 98 99 = true := by
  decide +kernel

end Goldbach.DS4Sign
