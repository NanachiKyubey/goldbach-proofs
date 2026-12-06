import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_95_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 95 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_95_105_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 95 105 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_95_109_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 95 109 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_95_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 95 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_96_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 96 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_96_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 96 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_96_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 96 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_96_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 96 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_96_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 96 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_96_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 96 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_96_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 96 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_84_96_106_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 84 96 106 113 = true := by
  decide +kernel

end Goldbach.DS4Sign
