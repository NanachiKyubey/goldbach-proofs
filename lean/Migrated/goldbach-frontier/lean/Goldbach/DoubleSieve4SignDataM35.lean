import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_96_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 96 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_96_105_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 96 105 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_96_109_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 96 109 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_96_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 96 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_97_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 97 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_97_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 97 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_97_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 97 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_97_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 97 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_97_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 97 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_97_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 97 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_97_106_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 97 106 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_97_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 97 113 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
