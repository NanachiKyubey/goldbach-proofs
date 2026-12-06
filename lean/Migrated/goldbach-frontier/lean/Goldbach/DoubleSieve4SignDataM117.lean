import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_92_105_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 92 105 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_92_109_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 92 109 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_92_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 92 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_93_0_114 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 93 93 0 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_93_114_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 93 93 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_94_0_128 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 93 94 0 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_94_128_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 93 94 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_93_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 93 99 100 = true := by
  decide +kernel

end Goldbach.DS4Sign
