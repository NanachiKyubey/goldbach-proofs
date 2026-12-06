import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_87_106_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 87 106 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_87_110_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 87 110 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_87_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 87 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_88_0_94 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 88 88 0 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_88_94_112 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 88 88 94 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_88_112_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 88 88 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_89_0_99 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 88 89 0 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_89_99_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 88 89 99 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_90_0_103 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 88 90 0 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_90_103_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 88 90 103 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_91_0_106 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 88 91 0 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_88_91_106_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 88 91 106 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
