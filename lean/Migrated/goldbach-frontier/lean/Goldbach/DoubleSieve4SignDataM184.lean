import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_96_107_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 96 107 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_96_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 96 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_97_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 97 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_97_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 97 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_97_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 97 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_97_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 97 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_97_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 97 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_97_107_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 97 107 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_97_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 97 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_98_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 98 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_98_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 98 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_98_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 98 101 104 = true := by
  decide +kernel

end Goldbach.DS4Sign
