import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_105_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 105 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_109_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 109 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_90_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 90 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_91_91_0_108 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 91 91 0 108 = true := by
  decide +kernel

end Goldbach.DS4Sign
