import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_107_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 107 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_92_92_0_110 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 92 92 0 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_92_92_110_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 92 92 110 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
