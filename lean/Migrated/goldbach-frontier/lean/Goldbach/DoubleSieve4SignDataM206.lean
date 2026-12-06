import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_127_157 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 92 127 157 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_157_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 92 157 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_93_0_179 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 93 93 93 0 179 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_93_179_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 93 93 93 179 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_94_95 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 93 94 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 93 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 93 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 93 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 93 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 93 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 93 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_93_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 93 103 107 = true := by
  decide +kernel

end Goldbach.DS4Sign
