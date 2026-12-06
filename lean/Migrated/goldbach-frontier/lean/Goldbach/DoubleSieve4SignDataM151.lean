import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_90_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 90 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_90_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 90 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_90_105_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 90 105 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_90_109_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 90 109 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_90_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 90 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_91_91_0_108 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 91 91 0 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_91_91_108_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 91 91 108 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_91_92_0_111 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 91 92 0 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_91_92_111_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 91 92 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_91_93_0_114 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 91 93 0 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_91_93_114_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 91 93 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_91_94_0_124 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 91 94 0 124 = true := by
  decide +kernel

end Goldbach.DS4Sign
