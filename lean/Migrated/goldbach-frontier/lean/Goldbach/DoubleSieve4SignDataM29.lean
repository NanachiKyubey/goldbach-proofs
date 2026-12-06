import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_91_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 91 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_91_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 91 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_91_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 91 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_91_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 91 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_91_106_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 91 106 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_91_110_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 91 110 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_91_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 91 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_92_92_0_109 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 92 92 0 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_92_92_109_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 92 92 109 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_92_93_0_112 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 92 93 0 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_92_93_112_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 92 93 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_92_94_0_116 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 92 94 0 116 = true := by
  decide +kernel

end Goldbach.DS4Sign
