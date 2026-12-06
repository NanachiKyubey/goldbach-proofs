import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 89 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 89 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 89 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 89 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 89 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_107_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 89 107 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_89_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 89 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_90_90_0_104 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 90 90 0 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_90_90_104_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 90 90 104 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_90_91_0_107 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 90 91 0 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_90_91_107_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 90 91 107 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_90_92_0_110 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 90 92 0 110 = true := by
  decide +kernel

end Goldbach.DS4Sign
