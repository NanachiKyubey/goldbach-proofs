import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_92_105_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 92 105 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_92_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 92 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_93_0_155 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 92 93 93 0 155 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_93_155_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 92 93 93 155 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_94_95 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 93 94 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 93 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 93 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 93 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 93 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 93 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 93 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_93_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 93 102 105 = true := by
  decide +kernel

end Goldbach.DS4Sign
