import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_91_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 91 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_91_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 91 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_91_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 91 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_91_106_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 91 106 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_91_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 91 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_92_0_112 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 92 92 0 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_92_112_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 92 92 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_93_0_116 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 92 93 0 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_93_116_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 92 93 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_94_0_179 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 92 94 0 179 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_94_179_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 92 94 179 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 95 96 = true := by
  decide +kernel

end Goldbach.DS4Sign
