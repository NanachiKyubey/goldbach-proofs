import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_87_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 87 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_88_0_92 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 88 0 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_88_92_105 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 88 92 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_88_105_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 88 105 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_89_0_96 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 89 0 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_89_96_116 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 89 96 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_89_116_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 89 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_90_0_100 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 90 0 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_90_100_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 90 100 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_91_0_104 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 91 0 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_91_104_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 91 104 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_88_92_0_107 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 88 92 0 107 = true := by
  decide +kernel

end Goldbach.DS4Sign
