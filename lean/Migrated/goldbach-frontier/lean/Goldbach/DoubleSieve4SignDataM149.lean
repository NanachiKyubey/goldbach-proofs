import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 89 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 89 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 89 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 89 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 89 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 89 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_107_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 89 107 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_89_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 89 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_90_90_0_104 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 90 90 0 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_90_90_104_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 90 90 104 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_90_91_0_108 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 90 91 0 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_90_91_108_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 88 90 91 108 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
