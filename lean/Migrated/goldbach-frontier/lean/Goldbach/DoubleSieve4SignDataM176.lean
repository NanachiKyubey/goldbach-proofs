import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_118_120 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 89 118 120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_120_123 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 89 120 123 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_123_128 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 89 123 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_128_160 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 89 128 160 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_160_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 89 160 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_90_90_0_105 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 90 90 0 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_90_90_105_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 90 90 105 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_90_91_0_108 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 90 91 0 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_90_91_108_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 90 91 108 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_90_92_0_111 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 90 92 0 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_90_92_111_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 90 92 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_90_93_0_115 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 90 93 0 115 = true := by
  decide +kernel

end Goldbach.DS4Sign
