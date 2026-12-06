import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_95_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 95 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_95_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 95 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_95_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 95 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_95_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 95 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_95_105_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 95 105 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_95_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 95 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_96_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 96 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_96_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 96 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_96_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 96 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_96_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 96 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_96_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 96 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_96_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 96 103 107 = true := by
  decide +kernel

end Goldbach.DS4Sign
