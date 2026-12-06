import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 88 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 88 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_102_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 88 102 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 88 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_105_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 88 105 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_107_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 88 107 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_111_130 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 88 111 130 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_130_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 88 130 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_89_89_0_96 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 89 89 0 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_89_89_96_116 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 89 89 96 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_89_89_116_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 89 89 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_89_90_0_101 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 89 90 0 101 = true := by
  decide +kernel

end Goldbach.DS4Sign
