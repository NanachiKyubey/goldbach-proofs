import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_105_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 105 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_109_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 109 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_94_94_0_159 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 94 94 0 159 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_94_94_159_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 94 94 159 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_94_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 94 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_94_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 94 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_94_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 94 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_94_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 94 98 99 = true := by
  decide +kernel

end Goldbach.DS4Sign
