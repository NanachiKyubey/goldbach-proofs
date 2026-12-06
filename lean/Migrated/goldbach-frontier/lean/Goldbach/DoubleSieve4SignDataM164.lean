import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_89_109_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 89 109 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_89_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 89 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_90_0_105 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 90 0 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_90_105_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 90 105 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_91_0_108 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 91 0 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_91_108_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 91 108 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_92_0_111 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 92 0 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_92_111_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 92 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_93_0_114 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 93 0 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_93_114_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 93 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_94_0_123 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 94 0 123 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_94_123_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 90 94 123 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
