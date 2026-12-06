import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_88_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 88 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_88_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 88 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_88_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 88 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_88_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 88 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_88_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 88 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_88_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 88 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_88_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 88 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_88_107_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 88 107 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_88_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 88 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_89_0_100 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 89 89 0 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_89_100_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 89 89 100 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_90_0_104 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 89 90 0 104 = true := by
  decide +kernel

end Goldbach.DS4Sign
