import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_93_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 93 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_93_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 93 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_93_107_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 93 107 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_93_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 93 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_94_94_0_119 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 94 94 0 119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_94_94_119_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 84 94 94 119 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_94_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 94 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_94_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 94 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_94_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 94 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_94_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 94 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_94_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 94 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_94_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 94 100 101 = true := by
  decide +kernel

end Goldbach.DS4Sign
