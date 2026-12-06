import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_126_143 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 90 126 143 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_143_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 90 143 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_91_0_109 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 91 91 0 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_91_109_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 91 91 109 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_92_0_112 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 91 92 0 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_92_112_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 91 92 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_93_0_117 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 91 93 0 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_93_117_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 91 93 117 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_94_95 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 94 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_91_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 91 97 98 = true := by
  decide +kernel

end Goldbach.DS4Sign
