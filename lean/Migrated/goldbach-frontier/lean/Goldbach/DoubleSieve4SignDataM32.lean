import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_107_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 107 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_94_0_118 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 94 94 0 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_94_118_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 94 94 118 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 98 99 = true := by
  decide +kernel

end Goldbach.DS4Sign
