import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_104_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 104 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_108_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 108 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_92_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 92 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_93_93_0_130 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 93 93 0 130 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_93_93_130_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 91 93 93 130 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
